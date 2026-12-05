#!/usr/bin/env python3
"""Poker chips for friends. Run:  python3 poker.py   (Python 3.8+, no installs)
Everyone on the same Wi-Fi opens the printed address on their phone."""
import copy, json, os, secrets, socket, sys, threading
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qs, urlparse

SAVE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "poker_save.json")
LOCK = threading.Lock()
STREETS = ["Pre-flop", "Flop", "Turn", "River"]


def new_game():
    return {"players": [], "host": None, "start": 1000, "sb": 5, "bb": 10,
            "phase": "lobby", "street": 0, "dealer": None, "sbp": None, "bbp": None,
            "turn": None, "bet": 0, "minr": 10, "pots": [], "hand": 0, "log": [], "v": 0}


G = new_game()
UNDO = []


def player(pid):
    return next((p for p in G["players"] if p["id"] == pid), None)


def log(msg):
    G["log"] = (G["log"] + [msg])[-30:]


def after(pid, test):
    """First player clockwise after pid who passes test."""
    ids = [p["id"] for p in G["players"]]
    i = ids.index(pid) if pid in ids else -1
    for k in range(1, len(ids) + 1):
        p = G["players"][(i + k) % len(ids)]
        if test(p):
            return p["id"]
    return None


def live():
    return [p for p in G["players"] if p["in"] and not p["folded"]]


def put(p, amount):
    amount = min(amount, p["stack"])
    p["stack"] -= amount
    p["street"] += amount
    p["total"] += amount
    return amount


def needs_action(p):
    if not p["in"] or p["folded"] or p["stack"] == 0:
        return False
    others = [q for q in live() if q is not p]
    if all(q["stack"] == 0 for q in others):  # nobody left to bet against
        return p["street"] < max([q["street"] for q in others], default=0)
    return p["acted"] is None or p["street"] < G["bet"]


def start_hand():
    eligible = [p for p in G["players"] if p["stack"] > 0 and not p["out"]]
    if len(eligible) < 2:
        raise ValueError("Need at least 2 players with chips")
    for p in G["players"]:
        p.update({"in": p in eligible, "folded": False, "street": 0, "total": 0,
                  "acted": None, "last": ""})
    inn = lambda p: p["in"]
    G["dealer"] = after(G["dealer"], inn)
    # heads-up: the dealer posts the small blind
    G["sbp"] = G["dealer"] if len(eligible) == 2 else after(G["dealer"], inn)
    G["bbp"] = after(G["sbp"], inn)
    for pid, amt, name in ((G["sbp"], G["sb"], "SB"), (G["bbp"], G["bb"], "BB")):
        p = player(pid)
        p["last"] = f"{name} {put(p, amt)}"
    G.update({"phase": "betting", "street": 0, "bet": G["bb"], "minr": G["bb"],
              "pots": [], "hand": G["hand"] + 1})
    log(f"— Hand {G['hand']}: {player(G['dealer'])['name']} deals —")
    advance(G["bbp"])


def advance(from_id):
    """Pass the turn on, or close the street."""
    if len(live()) == 1:
        w = live()[0]
        pot = sum(p["total"] for p in G["players"])
        w["stack"] += pot
        log(f"{w['name']} wins {pot} (everyone else folded)")
        return end_hand()
    nxt = after(from_id, needs_action)
    if nxt:
        G["turn"] = nxt
        return
    for p in G["players"]:
        p.update({"street": 0, "acted": None})
    G.update({"bet": 0, "minr": G["bb"], "turn": None})
    if G["street"] == 3 or sum(p["stack"] > 0 for p in live()) < 2:
        return showdown()
    G["phase"] = "deal"  # wait for the real cards to hit the table
    G["street"] += 1


def showdown():
    pots, prev = [], 0
    for level in sorted({p["total"] for p in live()}):
        amt = sum(min(p["total"], level) - min(p["total"], prev) for p in G["players"])
        who = [p["id"] for p in live() if p["total"] >= level]
        if pots and pots[-1]["who"] == who:
            pots[-1]["amt"] += amt
        elif amt:
            pots.append({"amt": amt, "who": who})
        prev = level
    pots[-1]["amt"] += sum(max(0, p["total"] - prev) for p in G["players"])
    for pot in [x for x in pots if len(x["who"]) == 1]:  # uncalled chips go back
        p = player(pot["who"][0])
        p["stack"] += pot["amt"]
        log(f"{pot['amt']} returned to {p['name']}")
        pots.remove(pot)
    for p in G["players"]:
        p["total"] = 0
    G.update({"phase": "showdown", "pots": pots, "turn": None})
    if not pots:
        end_hand()


def end_hand():
    for p in G["players"]:
        p.update({"street": 0, "total": 0, "acted": None})
    G.update({"phase": "lobby", "turn": None, "bet": 0, "pots": []})


def act(p, move, amount):
    if G["phase"] != "betting" or G["turn"] != p["id"]:
        raise ValueError("Not your turn")
    owe = G["bet"] - p["street"]
    if move == "fold":
        p["folded"], p["last"] = True, "Fold"
    elif move == "check":
        if owe > 0:
            raise ValueError("You can't check, there is a bet")
        p["last"] = "Check"
    elif move == "call":
        p["last"] = f"Call {put(p, max(owe, 0))}"
    elif move == "raise":  # amount = total bet for this street
        top = p["street"] + p["stack"]
        amount = min(amount, top)
        if amount <= G["bet"]:
            raise ValueError("Raise must be above the current bet")
        if p["acted"] is not None and G["bet"] - p["acted"] < G["minr"]:
            raise ValueError("Betting isn't reopened: call or fold")
        if amount < G["bet"] + G["minr"] and amount < top:
            raise ValueError(f"Minimum is {G['bet'] + G['minr']}")
        word = "Raise to" if G["bet"] else "Bet"
        G["minr"] = max(G["minr"], amount - G["bet"])
        G["bet"] = amount
        put(p, amount - p["street"])
        p["last"] = f"{word} {amount}"
    else:
        raise ValueError("Unknown move")
    if p["stack"] == 0 and not p["folded"]:
        p["last"] += " (all-in)"
    p["acted"] = G["bet"]
    log(f"{p['name']}: {p['last']}")
    advance(p["id"])


def award(winners):
    """winners: one list of player ids per pot."""
    if G["phase"] != "showdown" or len(winners) != len(G["pots"]):
        raise ValueError("Pick a winner for every pot")
    ids = [p["id"] for p in G["players"]]
    d = ids.index(G["dealer"]) if G["dealer"] in ids else 0
    for pot, win in zip(G["pots"], winners):
        win = [w for w in ids[d + 1:] + ids[:d + 1] if w in win and w in pot["who"]]
        if not win:
            raise ValueError("Pick a winner for every pot")
        share, extra = divmod(pot["amt"], len(win))
        for i, w in enumerate(win):
            got = share + (1 if i < extra else 0)
            player(w)["stack"] += got
            log(f"{player(w)['name']} wins {got}")
    end_hand()


def command(d):
    global G
    cmd, token = d.get("cmd"), d.get("token")
    me = next((p for p in G["players"] if p["token"] == token), None)
    if cmd == "join":
        name = str(d.get("name", "")).strip()[:14]
        if not name:
            raise ValueError("Enter a name")
        p = next((p for p in G["players"] if p["name"].lower() == name.lower()), None)
        if not p:
            if len(G["players"]) >= 10:
                raise ValueError("Table is full")
            p = {"id": secrets.token_hex(4), "token": secrets.token_hex(8), "name": name,
                 "stack": G["start"], "in": False, "folded": False, "street": 0,
                 "total": 0, "acted": None, "last": "", "out": False}
            G["players"].append(p)
            G["host"] = G["host"] or p["id"]
            UNDO.clear()
            log(f"{name} joined")
        return {"token": p["token"]}
    if not me:
        raise ValueError("Please join first")
    host = me["id"] == G["host"]
    if cmd in ("act", "start", "deal", "award") and d.get("v") != G["v"]:
        raise ValueError("Table changed, try again")
    if cmd == "sitout":
        me["out"] = not me["out"]
        return {}
    if cmd == "undo":
        if not host or not UNDO:
            raise ValueError("Nothing to undo")
        v = G["v"]
        G = UNDO.pop()
        G["v"] = v
        log("Host undid the last step")
        return {}
    before = copy.deepcopy(G)
    if cmd == "act":
        actor = me
        if host and d.get("for"):  # host acts for someone who is away
            actor = player(d["for"]) or me
        act(actor, d.get("move"), int(d.get("amount") or 0))
    elif not host:
        raise ValueError("Only the host can do that")
    elif cmd == "start":
        if G["phase"] != "lobby":
            raise ValueError("Hand already running")
        start_hand()
    elif cmd == "deal":
        if G["phase"] != "deal":
            raise ValueError("Nothing to deal")
        G["phase"] = "betting"
        advance(G["dealer"])
    elif cmd == "award":
        award(d.get("winners") or [])
    elif G["phase"] != "lobby":
        raise ValueError("Wait until the hand ends")
    elif cmd == "settings":
        sb, bb, start = int(d["sb"]), int(d["bb"]), int(d["start"])
        if not 0 < sb <= bb <= start:
            raise ValueError("Need 0 < small ≤ big ≤ starting chips")
        G.update({"sb": sb, "bb": bb, "start": start})
        if G["hand"] == 0:
            for p in G["players"]:
                p["stack"] = start
    elif cmd == "rebuy":
        p = player(d.get("id"))
        p["stack"] += G["start"]
        log(f"{p['name']} rebought {G['start']}")
    elif cmd == "up":
        i = G["players"].index(player(d.get("id")))
        G["players"].insert((i - 1) % len(G["players"]), G["players"].pop(i))
    elif cmd == "kick":
        if d.get("id") == G["host"]:
            raise ValueError("The host can't be removed")
        G["players"].remove(player(d.get("id")))
    elif cmd == "reset":
        for p in G["players"]:
            p.update({"stack": G["start"], "last": "", "in": False, "folded": False})
        G.update({"hand": 0, "dealer": None, "sbp": None, "bbp": None, "log": []})
    else:
        raise ValueError("Unknown command")
    UNDO.append(before)
    del UNDO[:-40]
    return {}


def view(token):
    s = {k: v for k, v in G.items() if k != "players"}
    s["players"] = [{k: v for k, v in p.items() if k != "token"} for p in G["players"]]
    s["me"] = next((p["id"] for p in G["players"] if p["token"] == token), None)
    s["pot"] = sum(p["total"] for p in G["players"]) + sum(x["amt"] for x in G["pots"])
    s["streetName"] = STREETS[G["street"]]
    return s


PAGE = r"""<!DOCTYPE html><html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1,maximum-scale=1,viewport-fit=cover">
<title>Poker Chips</title><style>
*{box-sizing:border-box;margin:0;padding:0}
body{font:16px system-ui,sans-serif;background:#0d3b2a;color:#f4f1e8;max-width:480px;margin:auto;padding:12px 12px 250px}
h1{font-size:22px;margin:8px 0 14px}
.top{text-align:center;padding:14px;border-radius:20px;background:#145c40;border:3px solid #7a5427}
.pot{font-size:40px;font-weight:800;color:#ffd866}
.sm{font-size:13px;opacity:.75}
.p{display:flex;align-items:center;gap:8px;background:#ffffff14;border:2px solid transparent;border-radius:14px;padding:10px 12px;margin-top:8px}
.p.turn{border-color:#ffd866;background:#ffd86626}
.p.fold{opacity:.4}
.p .n{flex:1;min-width:0;font-weight:600}
.chips{font-size:20px;font-weight:700;text-align:right}
.b{display:inline-block;font-size:11px;font-weight:800;border-radius:9px;padding:1px 6px;margin-left:4px;color:#111;background:#fff}
.b.s{background:#7fc8ff}.b.B{background:#ffb14e}
button,input{font:inherit;border:0;border-radius:12px;padding:13px;width:100%}
button{background:#e9e4d4;color:#14231c;font-weight:700}
button:disabled{opacity:.4}
button.go{background:#ffd866}button.red{background:#e2675a;color:#fff}
button.mini{width:auto;padding:6px 10px;font-size:13px}
input{background:#fff;color:#111;text-align:center}
.row{display:flex;gap:8px;margin-top:8px}.row>*{flex:1;min-width:0}
#bar{position:fixed;left:0;right:0;bottom:0;max-width:480px;margin:auto;background:#08281c;padding:12px 12px calc(12px + env(safe-area-inset-bottom));border-radius:18px 18px 0 0;max-height:60vh;overflow:auto}
label{display:flex;gap:10px;padding:8px 2px}label input{width:22px;height:22px}
#err{position:fixed;top:8px;left:12px;right:12px;background:#e2675a;border-radius:10px;padding:10px;text-align:center;display:none;z-index:2}
details{margin-top:14px}
</style></head><body><div id="err"></div><div id="main"></div><div id="bar"></div>
<script>
let S=null,token=localStorage.getItem('pk')||'',last='',amt=0,picks={},busy=false,wasTurn=false,online=true;
const $=i=>document.getElementById(i);
const esc=t=>String(t).replace(/[&<>"']/g,c=>'&#'+c.charCodeAt(0)+';');
function err(m){$('err').textContent=m;$('err').style.display='block';clearTimeout(err.t);err.t=setTimeout(()=>$('err').style.display='none',2500)}
async function send(cmd,extra={}){
 if(busy)return;busy=true;
 try{const r=await fetch('/cmd',{method:'POST',body:JSON.stringify({cmd,token,v:S&&S.v,...extra})});
  const j=await r.json();if(j.error)err(j.error);
  if(j.token){token=j.token;localStorage.setItem('pk',token)}
 }catch(e){err('No connection')}
 busy=false;await poll(true)}
async function poll(force){
 try{const t=await (await fetch('/state?token='+token)).text();
  if(!online){online=true;force=true}
  if(t!==last||force){const o=S;S=JSON.parse(t);last=t;
   if(!o||o.v!==S.v){amt=0}
   if(!o||o.hand!==S.hand||o.phase!==S.phase)picks={};
   draw()}
 }catch(e){online=false;err('Reconnecting…')}}
const name=id=>(S.players.find(p=>p.id===id)||{}).name||'';
function draw(){
 const me=S.players.find(p=>p.id===S.me),host=S.me&&S.me===S.host;
 if(!me){if(!$('nm')){$('main').innerHTML='<h1>🃏 Join the table</h1><input id="nm" maxlength="14" placeholder="Your name"><div class="row"><button class="go" id="jb">Join</button></div>';
   $('jb').onclick=()=>send('join',{name:$('nm').value})}$('bar').style.display='none';return}
 $('bar').style.display='';
 const lobby=S.phase==='lobby';
 const status={lobby:S.hand?'Hand over':'Waiting to start',betting:S.streetName,deal:'Deal the '+S.streetName.toLowerCase(),showdown:'Showdown'}[S.phase];
 let h=`<div class="top"><div class="sm">Hand ${S.hand} · Blinds ${S.sb}/${S.bb}</div><div class="pot">${S.pot}</div><div>${status}</div></div>`;
 for(const p of S.players){
  let b='';if(p.id===S.dealer)b+='<span class="b">D</span>';if(p.id===S.sbp)b+='<span class="b s">SB</span>';if(p.id===S.bbp)b+='<span class="b B">BB</span>';
  const sub=p.out?'Sitting out':(!lobby&&!p.in)?'Waiting for next hand':p.last;
  h+=`<div class="p ${p.id===S.turn?'turn':''} ${p.folded?'fold':''}"><div class="n">${esc(p.name)}${p.id===S.me?' (you)':''}${b}<div class="sm">${esc(sub||' ')}</div></div>`;
  if(p.street)h+=`<div class="sm">in: ${p.street}</div>`;
  h+=`<div class="chips">${p.stack}</div></div>`;
  if(host&&lobby)h+=`<div class="row"><button class="mini" data-c="up" data-id="${p.id}">↑ Seat</button><button class="mini" data-c="rebuy" data-id="${p.id}">+${S.start}</button><button class="mini" data-c="kick" data-id="${p.id}">Remove</button></div>`}
 h+=`<details id="lg"><summary>History</summary><div class="sm">${S.log.slice().reverse().map(esc).join('<br>')}</div></details>`;
 h+=`<div class="row"><button class="mini" id="so">${me.out?'I\'m back':'Sit out next hand'}</button>${host?'<button class="mini" id="un">Undo</button>':''}</div>`;
 if(host&&lobby)h+=`<details id="st"><summary>Settings</summary><div class="row sm"><span>Start chips</span><span>Small blind</span><span>Big blind</span></div><div class="row"><input id="s0" type="number" value="${S.start}"><input id="s1" type="number" value="${S.sb}"><input id="s2" type="number" value="${S.bb}"></div><div class="row"><button id="sv">Save</button><button class="red" id="rs">Reset chips</button></div></details>`;
 const open=['lg','st'].filter(i=>$(i)&&$(i).open);
 // don't wipe settings while the host is typing in them
 if(!(document.activeElement&&/^s[012]$/.test(document.activeElement.id))){$('main').innerHTML=h;open.forEach(i=>$(i)&&($(i).open=true))}
 document.querySelectorAll('[data-c]').forEach(e=>e.onclick=()=>{if(e.dataset.c!=='kick'||confirm('Remove player?'))send(e.dataset.c,{id:e.dataset.id})});
 $('so').onclick=()=>send('sitout');
 if($('un'))$('un').onclick=()=>send('undo');
 if($('sv')){$('sv').onclick=()=>{send('settings',{start:$('s0').value,sb:$('s1').value,bb:$('s2').value});document.activeElement.blur()};
  $('rs').onclick=()=>{if(confirm('Reset everyone to the starting chips?'))send('reset')}}
 bar(me,host);
 const mine=S.turn===S.me;if(mine&&!wasTurn&&navigator.vibrate)navigator.vibrate(200);wasTurn=mine}
function bar(me,host){
 const B=$('bar');
 if(S.phase==='lobby'){B.innerHTML=host?'<button class="go" id="x">Deal new hand</button>':`<div>Waiting for ${esc(name(S.host))} to start…</div>`;if(host)$('x').onclick=()=>send('start');return}
 if(S.phase==='deal'){const t='Deal the '+S.streetName.toLowerCase()+' on the table';
  B.innerHTML=`<div>🂠 ${t}</div>`+(host?'<div class="row"><button class="go" id="x">Cards are out</button></div>':'');if(host)$('x').onclick=()=>send('deal');return}
 if(S.phase==='showdown'){
  if(!host){B.innerHTML=`<div>Show your cards. ${esc(name(S.host))} picks the winner.</div>`;return}
  B.innerHTML='<div class="sm">Deal any remaining cards, then tick the winner(s). Tick several to split.</div>'+S.pots.map((q,i)=>`<div style="margin-top:8px"><b>${S.pots.length>1?(i?'Side pot '+i:'Main pot'):'Pot'}: ${q.amt}</b>${q.who.map(id=>`<label><input type="checkbox" data-i="${i}" value="${id}" ${(picks[i]||[]).includes(id)?'checked':''}>${esc(name(id))}</label>`).join('')}</div>`).join('')+'<button class="go" id="x">Pay out</button>';
  B.querySelectorAll('[data-i]').forEach(c=>c.onchange=()=>picks[c.dataset.i]=[...B.querySelectorAll(`[data-i="${c.dataset.i}"]:checked`)].map(e=>e.value));
  $('x').onclick=()=>send('award',{winners:S.pots.map((q,i)=>picks[i]||[])});return}
 let p=me,proxy='';
 if(S.turn!==S.me){
  if(!host){B.innerHTML=`<div>Waiting for <b>${esc(name(S.turn))}</b>…</div>`;return}
  if(!B.dataset.proxy||B.dataset.proxy!==S.turn){B.innerHTML=`<div>Waiting for <b>${esc(name(S.turn))}</b>…</div><div class="row"><button class="mini" id="px">Act for them</button></div>`;$('px').onclick=()=>{B.dataset.proxy=S.turn;draw()};return}
  p=S.players.find(q=>q.id===S.turn);proxy=p.id}
 const owe=Math.max(0,S.bet-p.street),top=p.street+p.stack,min=Math.min(top,S.bet+S.minr);
 const canR=top>S.bet&&(p.acted===null||S.bet-p.acted>=S.minr);
 if(!amt)amt=min;
 let h=`<div><b>${proxy?'Acting for '+esc(p.name):'Your turn'}</b> · ${owe?'to call '+owe:'no bet to you'}</div><div class="row"><button class="red" id="f">Fold</button>`;
 h+=owe?`<button id="c">${owe>=p.stack?'All-in '+p.stack:'Call '+owe}</button>`:'<button id="k">Check</button>';h+='</div>';
 if(canR){const pot=S.pot+owe,set=v=>Math.max(min,Math.min(top,Math.round(v)));
  h+=`<div class="row"><button class="mini" data-a="${min}">Min</button><button class="mini" data-a="${set(S.bet+pot/2)}">½ pot</button><button class="mini" data-a="${set(S.bet+pot)}">Pot</button><button class="mini" data-a="${top}">All-in</button></div><div class="row"><button class="mini" id="dn">−${S.bb}</button><input id="am" type="number" inputmode="numeric" value="${amt}"><button class="mini" id="up">+${S.bb}</button></div><div class="row"><button class="go" id="r"></button></div>`}
 B.innerHTML=h;
 const go=(move,amount)=>send('act',{move,amount,for:proxy});
 $('f').onclick=()=>{if(owe||confirm('You can check for free. Fold anyway?'))go('fold')};
 if($('c'))$('c').onclick=()=>go('call');if($('k'))$('k').onclick=()=>go('check');
 if(!canR)return;
 const label=()=>$('r').textContent=amt>=top?'All-in '+top:(S.bet?'Raise to ':'Bet ')+amt;
 const setA=v=>{amt=Math.max(min,Math.min(top,v));$('am').value=amt;label()};label();
 B.querySelectorAll('[data-a]').forEach(e=>e.onclick=()=>setA(+e.dataset.a));
 $('dn').onclick=()=>setA(amt-S.bb);$('up').onclick=()=>setA(amt+S.bb);
 $('am').oninput=()=>{amt=+$('am').value;label()};
 $('r').onclick=()=>go('raise',amt)}
(async function loop(){const a=document.activeElement;if(!busy&&!(a&&a.id==='am'))await poll();setTimeout(loop,1000)})();
</script></body></html>"""


class Handler(BaseHTTPRequestHandler):
    def reply(self, body, kind="application/json"):
        data = body.encode()
        self.send_response(200)
        self.send_header("Content-Type", kind + "; charset=utf-8")
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(data)

    def do_GET(self):
        url = urlparse(self.path)
        if url.path == "/state":
            with LOCK:
                out = json.dumps(view(parse_qs(url.query).get("token", [""])[0]))
            return self.reply(out)
        self.reply(PAGE, "text/html")

    def do_POST(self):
        global G
        try:
            body = json.loads(self.rfile.read(min(int(self.headers["Content-Length"]), 10000)))
            with LOCK:
                backup = copy.deepcopy(G)
                try:
                    out = command(body)
                except Exception:
                    G = backup
                    raise
                G["v"] += 1
                with open(SAVE, "w") as f:
                    json.dump(G, f)
        except ValueError as e:
            out = {"error": str(e)}
        except Exception:
            out = {"error": "Something went wrong"}
        self.reply(json.dumps(out))

    def log_message(self, *args):
        pass


def lan_ip():
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    try:
        s.connect(("10.255.255.255", 1))
        return s.getsockname()[0]
    except OSError:
        return "127.0.0.1"
    finally:
        s.close()


if __name__ == "__main__":
    port = int(sys.argv[1]) if len(sys.argv) > 1 else 8000
    if os.path.exists(SAVE):
        with open(SAVE) as f:
            G = json.load(f)
        print("Resumed saved game (delete poker_save.json to start fresh)")
    print(f"\n  Open on every phone:  http://{lan_ip()}:{port}\n  Ctrl+C to stop\n")
    ThreadingHTTPServer(("0.0.0.0", port), Handler).serve_forever()
