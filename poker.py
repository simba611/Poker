#!/usr/bin/env python3
"""Poker chips for friends. Run:  python3 poker.py   (Python 3.8+, no installs)
Everyone on the same Wi-Fi opens the printed address on their phone."""
import copy, json, os, secrets, socket, sys, threading, time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qs, urlparse

SAVE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "poker_rooms.json")
LOCK = threading.Lock()
STREETS = ["Pre-flop", "Flop", "Turn", "River"]
SEATS = 10
ROOMS = {}  # code -> {"g": game, "undo": [], "seen": time}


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
    p["n"] = p.get("n", 0) + 1  # lets phones spot a new action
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


def free_seat(wanted):
    taken = {p["seat"] for p in G["players"]}
    if wanted is None:
        wanted = next((i for i in range(SEATS) if i not in taken), None)
        if wanted is None:
            raise ValueError("Table is full")
    wanted = int(wanted)
    if not 0 <= wanted < SEATS or wanted in taken:
        raise ValueError("That seat is taken")
    return wanted


def seat_player(p):
    """Keep the list in seat order, which is the order of play."""
    if p not in G["players"]:
        G["players"].append(p)
    G["players"].sort(key=lambda q: q["seat"])


def command(d):
    global G
    cmd, token = d.get("cmd"), d.get("token")
    me = next((p for p in G["players"] if p["token"] == token), None)
    if cmd == "join":
        name = str(d.get("name", "")).strip()[:14]
        if not name:
            raise ValueError("Enter a name")
        p = next((p for p in G["players"] if p["name"].lower() == name.lower()), None)
        if not p:  # a matching name gets its old seat and chips back
            seat = free_seat(d.get("seat"))
            p = {"id": secrets.token_hex(4), "token": secrets.token_hex(8), "name": name,
                 "stack": G["start"], "in": False, "folded": False, "street": 0, "seat": seat,
                 "total": 0, "acted": None, "last": "", "out": False}
            seat_player(p)
            G["host"] = G["host"] or p["id"]
            UNDO.clear()
            log(f"{name} joined")
        return {"token": p["token"]}
    if not me:
        raise ValueError("Please join first")
    host = me["id"] == G["host"]
    if cmd in ("act", "start", "deal", "award") and d.get("v") != G["v"]:
        raise ValueError("Table changed, try again")
    if cmd == "move":
        if G["phase"] != "lobby":
            raise ValueError("Change seats between hands")
        me["seat"] = free_seat(d.get("seat"))
        seat_player(me)
        UNDO.clear()
        return {}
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
    elif cmd == "set":
        amount = int(d.get("amount"))
        if amount < 0:
            raise ValueError("Chips can't be negative")
        player(d.get("id"))["stack"] = amount
        log(f"Host set {player(d.get('id'))['name']} to {amount}")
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
<meta name="theme-color" content="#07090c"><title>Poker Night</title><script src="https://cdnjs.cloudflare.com/ajax/libs/three.js/r128/three.min.js"></script><script src="https://cdnjs.cloudflare.com/ajax/libs/qrcode-generator/1.4.4/qrcode.min.js"></script><style>
*{box-sizing:border-box;margin:0;padding:0;-webkit-tap-highlight-color:transparent}
html,body{height:100%;overflow:hidden;background:#07090c;color:#f6f1e4;font:15px system-ui,-apple-system,sans-serif}
body{touch-action:manipulation;user-select:none;-webkit-user-select:none}
#app{display:flex;flex-direction:column;height:100vh;height:100dvh;max-width:500px;margin:auto;padding-top:env(safe-area-inset-top)}
header{display:flex;align-items:center;gap:8px;padding:8px 12px}
header .t{flex:1;font-size:12px;letter-spacing:.08em;text-transform:uppercase;opacity:.7}
button,input{font:inherit;border:0;border-radius:14px;color:inherit}
button{background:linear-gradient(#3b434f,#222831);box-shadow:inset 0 1px #ffffff30,0 3px 0 #0e1116,0 6px 12px #0008;padding:13px 8px;font-weight:700}
button:active{transform:translateY(2px);box-shadow:inset 0 1px #ffffff30,0 1px 0 #0e1116}
button.go{background:linear-gradient(#ffe38a,#d69a1e);color:#2a1c00}
button.red{background:linear-gradient(#e4604f,#9d2a22)}
button.green{background:linear-gradient(#35b877,#14724a)}
button.mini{padding:7px 11px;font-size:13px;border-radius:10px}
#table{position:relative;flex:1;min-height:300px;overflow:hidden}
#gl{position:absolute;inset:0;width:100%;height:100%;touch-action:none}
#labels{position:absolute;inset:0;pointer-events:none;overflow:hidden}
.tagl{position:absolute;transform:translate(-50%,-50%);pointer-events:auto;width:68px;padding:3px 2px 4px;border-radius:12px;background:#0d1117d9;border:1.5px solid #ffffff2e;box-shadow:0 4px 12px #000a;line-height:1.15;color:#f6f1e4;font-weight:400}
.tagl:active{transform:translate(-50%,-50%) scale(.94)}
.tagl b,.tagl strong,.tagl small{display:block;white-space:nowrap;overflow:hidden}
.tagl b{font-size:11px}.tagl strong{font-size:14px;color:#ffd866}.tagl small{font-size:9px;opacity:.7}
.tagl.me{border-color:#7fc8ff}
.tagl.turn{border-color:#ffd866;box-shadow:0 0 18px 3px #ffd866cc}
.tagl.fold{opacity:.45}
.tagl.empty{width:52px;padding:8px 0;border:1.5px dashed #ffd86699;font-size:11px;font-weight:800;color:#ffe38a}
.badges{position:absolute;top:-9px;right:-6px;display:flex;gap:2px}
.badges em{font-style:normal;font-size:9px;font-weight:900;color:#111;background:#f2eee2;border-radius:10px;padding:2px 5px;box-shadow:0 2px 4px #000a}
.badges em.sb{background:#7fc8ff}.badges em.bb{background:#ffb14e}
.betl{position:absolute;transform:translate(-50%,-50%);font-size:11px;font-weight:800;background:#000b;border-radius:9px;padding:0 6px}
.bubble{position:absolute;z-index:5;transform:translate(-50%,-50%);background:#fff;color:#15181d;font-weight:800;border-radius:18px;padding:7px 12px;max-width:140px;width:max-content;text-align:center;overflow-wrap:anywhere;box-shadow:0 8px 20px #000a;animation:pop .45s cubic-bezier(.2,1.8,.4,1)}
.bubble.emo{background:none;box-shadow:none;font-size:52px;padding:0;filter:drop-shadow(0 6px 8px #000c);animation:pop .45s cubic-bezier(.2,1.8,.4,1),bob 1s .45s ease-in-out infinite alternate}
@keyframes pop{from{scale:0}}@keyframes bob{to{translate:0 -10px}}
#mid{position:absolute;left:0;right:0;top:6px;z-index:2;text-align:center;pointer-events:none}
#pot{font-size:26px;font-weight:900;color:#ffe38a;text-shadow:0 2px 8px #000;line-height:1}
#status{font-size:11px;letter-spacing:.1em;text-transform:uppercase;text-shadow:0 1px 4px #000}
#tools{position:absolute;right:8px;bottom:8px;z-index:4;display:flex;flex-direction:column;gap:8px}
#tools button{width:42px;height:42px;padding:0;border-radius:50%;font-size:19px}
#chat{position:absolute;left:8px;right:58px;bottom:8px;z-index:6;display:none;background:#11161df2;border:1px solid #ffffff26;border-radius:18px;padding:10px;box-shadow:0 10px 30px #000c}
#emos{display:grid;grid-template-columns:repeat(6,1fr);gap:4px}#emos button{font-size:24px;padding:5px 0;background:none;box-shadow:none}
#phr{display:flex;gap:6px;overflow-x:auto;margin-top:6px}#phr button{flex:none;font-size:12px;padding:7px 10px}
#chat .row input{flex:3;font-size:16px}
#toast{position:absolute;left:50%;top:52px;transform:translateX(-50%);z-index:5;display:none;background:#000d;border-radius:20px;padding:6px 14px;font-weight:800;white-space:nowrap}
#banner{position:absolute;left:50%;top:30%;z-index:7;transform:translate(-50%,-50%) scale(.5);opacity:0;pointer-events:none;white-space:nowrap;background:linear-gradient(#ffe38a,#d69a1e);color:#2a1c00;font-weight:900;font-size:20px;padding:10px 20px;border-radius:30px;box-shadow:0 0 40px #ffd866aa;transition:all .3s cubic-bezier(.2,1.6,.4,1)}
#banner.on{opacity:1;transform:translate(-50%,-50%) scale(1)}
#bar{padding:10px 12px calc(12px + env(safe-area-inset-bottom));background:linear-gradient(#151a22,#0a0d11);border-top:1px solid #ffffff1c;border-radius:20px 20px 0 0;max-height:48%;overflow:auto;text-align:center}
.row{display:flex;gap:8px;margin-top:8px}.row>*{flex:1;min-width:0}
input[type=range]{width:100%;margin-top:10px;accent-color:#ffd866;height:28px}
input[type=text],input[type=number]{background:#fff;color:#111;padding:12px;width:100%;text-align:center;user-select:text;-webkit-user-select:text}
label{display:flex;gap:10px;padding:7px 2px;text-align:left}label input{width:22px;height:22px}
.sheet{position:fixed;inset:0;z-index:6;background:#07090cf5;overflow:auto;padding:calc(14px + env(safe-area-inset-top)) 14px 30px;display:none;max-width:500px;margin:auto}
.sm{font-size:13px;opacity:.7}
#join{display:block;text-align:center;padding-top:10vh;z-index:5}
#join h1{font-size:34px;color:#ffe38a;margin-bottom:20px}
.seat.empty:active{transform:translate(-50%,-50%) scale(.94)}
.seat.empty{width:62px;height:42px;padding:0;border-style:dashed;background:#0006;box-shadow:none;font-size:12px;font-weight:700;line-height:39px;cursor:pointer}
.or{margin:22px 0 10px;opacity:.6}
#code{letter-spacing:.35em;font-size:22px;font-weight:800}
.big{font-size:44px;font-weight:900;letter-spacing:.18em;color:#ffe38a;margin:6px 0 14px}
#qr{background:#fff;border-radius:18px;padding:12px;width:min(270px,80vw);margin:0 auto 14px}#qr svg{display:block;width:100%;height:auto}
#share{text-align:center;z-index:7}
#err{position:fixed;top:50px;left:20px;right:20px;z-index:9;background:#c0392b;border-radius:12px;padding:10px;text-align:center;display:none}
</style></head><body><div id="err"></div>
<div id="app"><header><div class="t" id="title">Poker Night</div><button class="mini" id="snd"></button><button class="mini" id="ib">▦ Invite</button><button class="mini" id="mb">☰ Menu</button></header>
<div id="table"><canvas id="gl"></canvas><div id="labels"></div><div id="mid"><div id="status"></div><div id="pot"></div></div><div id="toast"></div><div id="banner"></div>
<div id="chat"><div id="emos"></div><div id="phr"></div><div class="row"><input type="text" id="msg" maxlength="40" placeholder="Say something short"><button class="go" id="sendmsg">Send</button></div></div>
<div id="tools"><button id="topv" title="Top view">🗺</button><button id="home3d" title="My view">🎯</button><button id="cb" title="React">💬</button></div></div>
<div id="bar"></div></div>
<div class="sheet" id="join"><h1>♠ Poker Night ♦</h1><input type="text" id="nm" maxlength="14" placeholder="Your name"><div class="row"><button class="go" id="new">Create a room</button></div><div class="or">or join a friend</div><input type="text" id="code" inputmode="numeric" maxlength="6" placeholder="000000"><div class="row"><button class="green" id="jb">Join room</button></div></div>
<div class="sheet" id="share"></div>
<div class="sheet" id="menu"></div>
<script>
let S=null,room='',token='',last='',amt=0,picks={},busy=false,proxy=null,muted=false;
const store=(k,v)=>{try{if(v===undefined)return localStorage.getItem(k)||'';localStorage.setItem(k,v)}catch(e){return ''}};
try{muted=localStorage.getItem('pkm')==='1'}catch(e){}
const $=i=>document.getElementById(i);
const esc=t=>String(t).replace(/[&<>"']/g,c=>'&#'+c.charCodeAt(0)+';');
const name=id=>(S.players.find(p=>p.id===id)||{}).name||'';
function err(m){$('err').textContent=m;$('err').style.display='block';clearTimeout(err.t);err.t=setTimeout(()=>$('err').style.display='none',2500)}

/* ---------- sound: synthesised, no files ---------- */
let ac=null,noise=null;
function unlock(){
 if(!ac){const C=window.AudioContext||window.webkitAudioContext;if(!C)return;ac=new C();
  noise=ac.createBuffer(1,ac.sampleRate,ac.sampleRate);const d=noise.getChannelData(0);for(let i=0;i<d.length;i++)d[i]=Math.random()*2-1}
 if(ac.state!=='running')ac.resume()}
['touchend','click'].forEach(e=>document.addEventListener(e,unlock,true));
function env(node,t,vol,dur){const g=ac.createGain();g.gain.setValueAtTime(.0001,t);g.gain.exponentialRampToValueAtTime(vol,t+.004);g.gain.exponentialRampToValueAtTime(.0001,t+dur);node.connect(g);g.connect(ac.destination)}
function tone(f,t,dur,vol,type='sine'){const o=ac.createOscillator();o.type=type;o.frequency.value=f;env(o,t,vol,dur);o.start(t);o.stop(t+dur+.02)}
function hiss(f,t,dur,vol,q=1){const s=ac.createBufferSource(),b=ac.createBiquadFilter();s.buffer=noise;b.type='bandpass';b.frequency.value=f;b.Q.value=q;s.connect(b);env(b,t,vol,dur);s.start(t,Math.random()*.5);s.stop(t+dur+.02)}
function play(kind){
 if(muted||!ac||ac.state!=='running')return;const t=ac.currentTime+.01;
 if(kind==='chips')for(let i=0;i<5;i++){const u=t+i*.055+Math.random()*.02,f=2600+Math.random()*1300;tone(f,u,.07,.12,'triangle');tone(f*1.53,u,.045,.07);hiss(5200,u,.03,.25,3)}
 if(kind==='check')for(const u of [t,t+.14]){tone(150,u,.09,.5);hiss(500,u,.05,.4)}
 if(kind==='fold')hiss(1400,t,.28,.25,.7);
 if(kind==='card')for(let i=0;i<3;i++)hiss(3200,t+i*.13,.09,.35,.8);
 if(kind==='turn'){tone(784,t,.3,.2);tone(1175,t+.13,.45,.2)}
 if(kind==='pop'){tone(520,t,.09,.2);tone(900,t+.06,.12,.16)}
 if(kind==='win'){[523,659,784,1047,1319].forEach((f,i)=>tone(f,t+i*.09,.5,.16,'triangle'));for(let i=0;i<14;i++)tone(2500+Math.random()*2000,t+.3+i*.05,.06,.07,'triangle')}}
function mutedLabel(){$('snd').textContent=muted?'🔇':'🔊'}
$('snd').onclick=()=>{muted=!muted;try{localStorage.setItem('pkm',muted?'1':'0')}catch(e){}mutedLabel();unlock();setTimeout(()=>play('chips'),60)};mutedLabel();

function banner(t){const b=$('banner');b.textContent=t;b.classList.add('on');clearTimeout(banner.t);banner.t=setTimeout(()=>b.classList.remove('on'),2600)}

/* ---------- 3D scene ---------- */
const SEATS=10,TAU=Math.PI*2,CR=.25,CH=.07;
const DEN=[[1000,'#d9a520','1K'],[500,'#6f35a8','500'],[100,'#1d2027','100'],[25,'#127a49','25'],[5,'#b8222d','5'],[1,'#d9d5c8','1']];
const SHIRTS=[0x3b82c4,0xc4563b,0x4a9e5c,0x8e5bb5,0xd29a2e,0x2f9c9c,0xb54773,0x6b7a8f,0x8a6a45,0x5560c0];
const ang=i=>i*TAU/SEATS;
let R=null,scene,cam,seats=[],potG,board=[],button,ring,spot,anims=[],labels=[],betLabels=[],piles={};
const view3={th:0,phi:.62,zoom:1,top:false,goal:0,touched:false,mine:null};
function tex(w,h,paint){const c=document.createElement('canvas');c.width=w;c.height=h;paint(c.getContext('2d'),w,h);const t=new THREE.CanvasTexture(c);t.anisotropy=8;t.encoding=THREE.sRGBEncoding;return t}
const mat=(o)=>new THREE.MeshStandardMaterial(o);
const col=h=>new THREE.Color(h).convertSRGBToLinear();
function mesh(geo,m,x=0,y=0,z=0,parent=scene){const o=new THREE.Mesh(geo,m);o.position.set(x,y,z);o.castShadow=o.receiveShadow=true;parent.add(o);return o}

let chipGeo,chipMats={};
function chipMat(d){
 if(chipMats[d[0]])return chipMats[d[0]];
 const [,color,text]=d,light=color==='#d9d5c8',spotC=light?'#2b5d9c':'#f2eee2';
 const side=tex(512,32,(x,w,h)=>{x.fillStyle=color;x.fillRect(0,0,w,h);x.fillStyle=spotC;for(let i=0;i<6;i++){x.fillRect(i*w/6+6,0,15,h);x.fillRect(i*w/6+27,0,15,h)}x.fillStyle='#0007';x.fillRect(0,0,w,3);x.fillRect(0,h-4,w,4)});
 const face=tex(256,256,(x)=>{x.translate(128,128);x.fillStyle=color;x.beginPath();x.arc(0,0,128,0,TAU);x.fill();
  x.fillStyle=spotC;for(let i=0;i<6;i++){x.rotate(TAU/6);for(const a of [-.2,.07]){x.beginPath();x.arc(0,0,127,a,a+.13);x.arc(0,0,94,a+.13,a,true);x.fill()}}
  x.strokeStyle='#e8c66a';x.lineWidth=4;x.setLineDash([10,8]);x.beginPath();x.arc(0,0,83,0,TAU);x.stroke();x.setLineDash([]);
  x.fillStyle='#f6f2e6';x.beginPath();x.arc(0,0,66,0,TAU);x.fill();x.lineWidth=5;x.strokeStyle=color;x.beginPath();x.arc(0,0,58,0,TAU);x.stroke();
  x.fillStyle=light?'#23466f':color;x.font=`900 ${text.length>2?52:62}px Georgia,serif`;x.textAlign='center';x.textBaseline='middle';x.fillText(text,0,4)});
 const s=mat({map:side,roughness:.38,metalness:.08}),f=mat({map:face,roughness:.42,metalness:.08});
 return chipMats[d[0]]=[s,f,f]}
/* split an amount the way a real stack looks: some small change, then bigger chips */
function breakdown(v){
 const out=[];let rem=v;
 for(const [d,next,extra] of [[1,5,5],[5,25,5],[25,100,4],[100,500,5],[500,1000,2]]){
  let n=Math.floor((rem%next)/d);if(rem-(n+extra)*d>=0)n+=extra;n=Math.min(n,Math.floor(rem/d));rem-=n*d;if(n)out.push([DEN.find(q=>q[0]===d),n])}
 if(rem>=1000)out.push([DEN[0],Math.floor(rem/1000)]);
 return out.reverse()}
function chip(d,parent){const m=mesh(chipGeo,chipMat(d),0,0,0,parent);m.rotation.y=Math.random()*TAU;return m}
function buildPile(group,value,perRow){
 while(group.children.length)group.remove(group.children[0]);
 const cols=[];for(const [d,n] of breakdown(value))for(let left=n;left>0&&cols.length<10;left-=15)cols.push([d,Math.min(left,15)]);
 const rows=Math.ceil(cols.length/perRow);
 cols.forEach(([d,n],i)=>{const r=Math.floor(i/perRow),inRow=Math.min(perRow,cols.length-r*perRow);
  const x=((i%perRow)-(inRow-1)/2)*CR*2.08,z=(r-(rows-1)/2)*CR*2.08;
  for(let k=0;k<n;k++){const c=chip(d,group);c.position.set(x+(Math.random()-.5)*.018,CH/2+k*CH*1.02,z+(Math.random()-.5)*.018)}})}
function setPile(key,group,value,perRow){if(piles[key]!==value){piles[key]=value;buildPile(group,value,perRow)}}

let backMat,cardSide;
const cardGeos={};
function card(parent,w=.62){const o=mesh(cardGeos[w]||(cardGeos[w]=new THREE.BoxGeometry(w,.016,w*1.42)),[cardSide,cardSide,backMat,cardSide,cardSide,cardSide],0,0,0,parent);return o}

function init3d(){
 if(!window.THREE){$('status').textContent='3D library did not load. Check your connection and reload.';return}
 try{R=new THREE.WebGLRenderer({canvas:$('gl'),antialias:true})}catch(e){R=null;$('status').textContent='This phone cannot show 3D';return}
 R.setPixelRatio(Math.min(devicePixelRatio||1,2));R.shadowMap.enabled=true;R.shadowMap.type=THREE.PCFSoftShadowMap;
 R.outputEncoding=THREE.sRGBEncoding;R.toneMapping=THREE.ACESFilmicToneMapping;R.toneMappingExposure=1.15;
 scene=new THREE.Scene();scene.background=col(0x07090d);scene.fog=new THREE.Fog(0x07090d,26,52);
 cam=new THREE.PerspectiveCamera(38,1,.1,100);
 scene.add(new THREE.HemisphereLight(0xcdd9ff,0x2a1a10,.55));
 const lamp=new THREE.SpotLight(0xffe6bd,1.25,40,.72,.65,1);lamp.position.set(1.5,13,1);lamp.castShadow=true;lamp.shadow.mapSize.set(1024,1024);lamp.shadow.bias=-.0006;scene.add(lamp);
 for(const [c,x,z] of [[0x5d7dff,-10,-6],[0xff8a4a,10,5]]){const l=new THREE.PointLight(c,.45,28);l.position.set(x,5,z);scene.add(l)}
 chipGeo=new THREE.CylinderGeometry(CR,CR,CH,36);

 const noise=(x,w,h,n,a)=>{for(let i=0;i<n;i++){x.fillStyle=Math.random()<.5?`rgba(255,255,255,${a})`:`rgba(0,0,0,${a*2})`;x.fillRect(Math.random()*w,Math.random()*h,1.6,1.6)}};
 const felt=tex(1024,1024,(x,w)=>{const g=x.createRadialGradient(512,512,40,512,512,520);g.addColorStop(0,'#1d8a58');g.addColorStop(.7,'#116440');g.addColorStop(1,'#0a432b');x.fillStyle=g;x.fillRect(0,0,w,w);noise(x,w,w,45000,.045);
  x.strokeStyle='#e8d08a66';x.lineWidth=5;x.beginPath();x.arc(512,512,318,0,TAU);x.stroke();x.lineWidth=2;x.beginPath();x.arc(512,512,306,0,TAU);x.stroke();
  x.fillStyle='#e8d08a40';x.font='700 44px Georgia,serif';x.textAlign='center';x.fillText('♠ ♥  POKER NIGHT  ♣ ♦',512,690)});
 const top=mesh(new THREE.CircleGeometry(4.75,96),mat({map:felt,roughness:.96}));top.rotation.x=-Math.PI/2;top.castShadow=false;
 const wood=tex(512,64,(x,w,h)=>{x.fillStyle='#4a2511';x.fillRect(0,0,w,h);for(let i=0;i<220;i++){x.strokeStyle=`rgba(${Math.random()<.5?'20,8,2':'170,100,50'},.35)`;x.lineWidth=Math.random()*2.5;x.beginPath();const y=Math.random()*h;x.moveTo(0,y);x.bezierCurveTo(w*.3,y+5,w*.6,y-5,w,y);x.stroke()}});
 wood.wrapS=THREE.RepeatWrapping;wood.repeat.set(4,1);
 mesh(new THREE.CylinderGeometry(5.35,5.05,.55,96,1,true),mat({map:wood,roughness:.35}),0,-.28,0);
 const torus=(r,t,m,y)=>{const o=mesh(new THREE.TorusGeometry(r,t,20,128),m,0,y,0);o.rotation.x=Math.PI/2;return o};
 torus(5.05,.31,mat({color:col(0x23120c),roughness:.45,metalness:.1}),.02).scale.z=.65;
 torus(4.74,.035,mat({color:col(0xd9ab4a),roughness:.25,metalness:.9}),.04);
 torus(5.34,.05,mat({color:col(0xd9ab4a),roughness:.3,metalness:.9}),-.06);
 mesh(new THREE.CylinderGeometry(1.1,1.9,3,48),mat({map:wood,roughness:.4}),0,-2.05,0);
 const rug=tex(512,512,(x,w)=>{x.fillStyle='#2a0d14';x.fillRect(0,0,w,w);noise(x,w,w,14000,.05);x.strokeStyle='#8a6a3a';for(const r of [244,228,170]){x.lineWidth=r===228?9:3;x.beginPath();x.arc(256,256,r,0,TAU);x.stroke()}});
 const floor=mesh(new THREE.CircleGeometry(11,64),mat({map:rug,roughness:1}),0,-3.55,0);floor.rotation.x=-Math.PI/2;

 cardSide=mat({color:col(0xf4f0e6),roughness:.6});
 backMat=mat({roughness:.45,map:tex(128,182,(x,w,h)=>{x.fillStyle='#f4f0e6';x.fillRect(0,0,w,h);x.fillStyle='#8f1622';x.fillRect(9,9,w-18,h-18);x.save();x.beginPath();x.rect(9,9,w-18,h-18);x.clip();x.strokeStyle='#d9a441aa';x.lineWidth=2;for(let i=-h;i<w+h;i+=16){x.beginPath();x.moveTo(i,0);x.lineTo(i+h,h);x.moveTo(i,0);x.lineTo(i-h,h);x.stroke()}x.restore();x.fillStyle='#f4f0e6';x.font='44px Georgia';x.textAlign='center';x.fillText('♠',64,106)})});

 const leather=mat({color:col(0x3a1418),roughness:.5}),dark=mat({color:col(0x15100d),roughness:.5,metalness:.3}),skin=mat({color:col(0xc79a7a),roughness:.7});
 for(let i=0;i<SEATS;i++){
  const g=new THREE.Group();g.rotation.y=-ang(i);scene.add(g);
  const chair=new THREE.Group();g.add(chair);
  mesh(new THREE.CylinderGeometry(.68,.62,.22,32),leather,0,-1.25,6.35,chair);
  const back=mesh(new THREE.BoxGeometry(1.15,1.35,.18),leather,0,-.5,6.98,chair);back.rotation.x=.08;
  mesh(new THREE.CylinderGeometry(.09,.09,2.1,12),dark,0,-2.4,6.35,chair);
  mesh(new THREE.CylinderGeometry(.55,.6,.1,24),dark,0,-3.48,6.35,chair);
  const body=new THREE.Group();g.add(body);const shirt=mat({color:col(SHIRTS[i]),roughness:.75});
  mesh(new THREE.CylinderGeometry(.32,.52,1.25,24),shirt,0,-.5,6.35,body);
  const sh=mesh(new THREE.SphereGeometry(.32,24,12,0,TAU,0,Math.PI/2),shirt,0,.12,6.35,body);sh.scale.y=.6;
  mesh(new THREE.SphereGeometry(.34,32,20),skin,0,.62,6.3,body);
  const stack=new THREE.Group(),bet=new THREE.Group(),hole=new THREE.Group();
  stack.position.set(0,0,3.65);bet.position.set(0,0,2.5);hole.position.set(0,0,4.38);g.add(stack,bet,hole);
  for(const s of [-1,1]){const c=card(hole,.46);c.position.set(s*.2,.02+(s+1)*.01,0);c.rotation.y=-s*.14}
  chair.traverse(o=>o.userData.seat=i);body.traverse(o=>o.userData.seat=i);
  seats.push({g,chair,body,stack,bet,hole});
  const l=document.createElement('button');l.className='tagl';l.onclick=()=>{if(l.classList.contains('empty'))sit(i)};$('labels').appendChild(l);labels.push(l);
  const b=document.createElement('div');b.className='betl';$('labels').appendChild(b);betLabels.push(b);
 }
 potG=new THREE.Group();scene.add(potG);
 for(let i=0;i<5;i++){const c=card(scene,.85);c.visible=false;board.push(c)}
 button=mesh(new THREE.CylinderGeometry(.28,.28,.12,40),[mat({color:col(0xf2eee2),roughness:.3}),mat({roughness:.3,map:tex(128,128,x=>{x.fillStyle='#f6f2e6';x.fillRect(0,0,128,128);x.fillStyle='#15100d';x.font='900 76px Georgia';x.textAlign='center';x.textBaseline='middle';x.fillText('D',64,70)})}),cardSide],0,.06,0);button.visible=false;
 ring=mesh(new THREE.RingGeometry(1.0,1.14,64),new THREE.MeshBasicMaterial({color:0xffd866,transparent:true,side:THREE.DoubleSide,depthWrite:false}),0,.012,0);ring.rotation.x=-Math.PI/2;ring.visible=ring.castShadow=ring.receiveShadow=false;
 spot=new THREE.PointLight(0xffd866,0,5);scene.add(spot);
 controls();new ResizeObserver(resize).observe($('table'));resize();requestAnimationFrame(loop)}
function resize(){if(!R)return;const r=$('table').getBoundingClientRect();R.setSize(r.width,r.height,false);cam.aspect=r.width/r.height;cam.updateProjectionMatrix()}
function world(seat,radius,y=0,side=0){const a=ang(seat);return new THREE.Vector3(-Math.sin(a)*radius-Math.cos(a)*side,y,Math.cos(a)*radius-Math.sin(a)*side)}
const potPos=()=>new THREE.Vector3(Math.sin(view3.th)*.75,0,-Math.cos(view3.th)*.75);

function placeCamera(){
 let d=view3.goal-view3.th;d=Math.atan2(Math.sin(d),Math.cos(d));view3.th+=d*.08;
 const phi=view3.top?.02:view3.phi,half=Math.tan(cam.fov*Math.PI/360);
 // far enough for the whole table to fit the narrower side of the screen
 const dist=Math.max((view3.top?6.4:6.3)/(half*cam.aspect),(view3.top?7:6)/half)*view3.zoom,th=view3.th;
 cam.position.set(-Math.sin(th)*Math.sin(phi)*dist,Math.cos(phi)*dist,Math.cos(th)*Math.sin(phi)*dist);
 cam.lookAt(-Math.sin(th)*.5,-.4,Math.cos(th)*.5)}
function project(v){const p=v.clone().project(cam),r=$('table');return {x:(p.x+1)/2*r.clientWidth,y:(1-p.y)/2*r.clientHeight,front:p.z<1}}
function pin(el,v,mx=44,my=24){const p=project(v),t=$('table');el.style.visibility=p.front?'':'hidden';
 el.style.left=Math.max(mx,Math.min(t.clientWidth-mx,p.x))+'px';el.style.top=Math.max(my,Math.min(t.clientHeight-my,p.y))+'px'}

function controls(){
 const el=$('gl'),pts=new Map();let moved=0,gap=0,lastTap=0;
 el.onpointerdown=e=>{el.setPointerCapture(e.pointerId);pts.set(e.pointerId,[e.clientX,e.clientY]);if(pts.size===1)moved=0;gap=0};
 el.onpointermove=e=>{const p=pts.get(e.pointerId);if(!p)return;const dx=e.clientX-p[0],dy=e.clientY-p[1];pts.set(e.pointerId,[e.clientX,e.clientY]);moved+=Math.abs(dx)+Math.abs(dy);view3.touched=true;
  if(pts.size===1){if(moved>6){view3.goal+=dx*.008;view3.th+=dx*.008;view3.phi=Math.max(.15,Math.min(1.15,view3.phi-dy*.005));view3.top=false}}
  else{const [a,b]=[...pts.values()],g=Math.hypot(a[0]-b[0],a[1]-b[1]);if(gap)view3.zoom=Math.max(.45,Math.min(1.35,view3.zoom*gap/g));gap=g;moved=99}};
 el.onpointercancel=e=>pts.delete(e.pointerId);
 el.onpointerup=e=>{pts.delete(e.pointerId);if(moved>8||!S)return;
  const now=performance.now();if(now-lastTap<300){resetView();return}lastTap=now;
  const r=el.getBoundingClientRect(),ray=new THREE.Raycaster();
  ray.setFromCamera(new THREE.Vector2((e.clientX-r.left)/r.width*2-1,1-(e.clientY-r.top)/r.height*2),cam);
  const hit=ray.intersectObjects(seats.flatMap(s=>[s.chair,s.body,s.stack,s.bet]).concat(potG),true).find(h=>{for(let o=h.object;o;o=o.parent)if(!o.visible)return false;return true});
  if(!hit)return;
  for(let o=hit.object;o;o=o.parent){
   if(o===potG)return toast('Pot: '+S.pot);
   const i=seats.findIndex(s=>s.stack===o||s.bet===o);
   if(i>=0){const p=S.players.find(q=>q.seat===i);if(p)toast(o===seats[i].stack?`${p.name} has ${p.stack}`:`${p.name} bet ${p.street}`);return}}
  const i=hit.object.userData.seat;if(i!==undefined&&!S.players.some(p=>p.seat===i))sit(i)}}
function resetView(){view3.phi=.62;view3.zoom=1;view3.top=false;view3.goal=view3.mine===null?0:ang(view3.mine)}

function render3d(){
 if(!R||!S)return;
 const me=S.players.find(p=>p.id===S.me),mine=me?me.seat:null,lobby=S.phase==='lobby';
 if(mine!==view3.mine){view3.mine=mine;if(mine!==null)view3.goal=ang(mine)}
 seats.forEach((s,i)=>{const p=S.players.find(q=>q.seat===i),l=labels[i];
  s.body.visible=!!p&&i!==mine;s.chair.visible=i!==mine;
  s.hole.visible=!!p&&p.in&&!p.folded&&!lobby;
  setPile('s'+i,s.stack,p?p.stack:0,4);setPile('b'+i,s.bet,p?p.street:0,3);
  betLabels[i].textContent=p&&p.street?p.street:'';betLabels[i].style.display=p&&p.street?'':'none';
  l.style.display=!p&&me&&!lobby?'none':'';
  if(!p){l.className='tagl empty';l.textContent=me?'Move':'+ Sit';return}
  l.className=`tagl ${p.id===S.me?'me':''} ${p.id===S.turn?'turn':''} ${p.folded?'fold':''}`;
  const badge=(p.id===S.dealer?'<em>D</em>':'')+(p.id===S.sbp?'<em class="sb">SB</em>':p.id===S.bbp?'<em class="bb">BB</em>':'');
  const sub=p.out?'sitting out':(!lobby&&!p.in)?'next hand':p.last;
  l.innerHTML=`<span class="badges">${badge}</span><b>${esc(p.name)}</b><strong>${p.stack}</strong><small>${esc(sub||' ')}</small>`});
 setPile('pot',potG,Math.max(0,S.pot-S.players.reduce((a,p)=>a+p.street,0)),5);
 const d=S.players.find(p=>p.id===S.dealer);button.visible=!!d;
 if(d){const v=world(d.seat,4.1,.06,.85);button.position.copy(v)}
 const t=S.players.find(p=>p.id===S.turn);ring.visible=!!t;spot.intensity=t?1.1:0;
 if(t){ring.position.copy(world(t.seat,3.65,.012));spot.position.copy(world(t.seat,3.65,1.4))}
 const dealt=lobby?0:S.phase==='showdown'?5:[0,3,4,5][Math.max(0,S.street-(S.phase==='deal'?1:0))];
 board.forEach((c,i)=>{if(i<dealt&&!c.visible){c.visible=true;c.userData.born=performance.now()+(i%3)*120}else if(i>=dealt)c.visible=false})}

function fly(obj,from,to,delay,dur=650,arc=1.5,keep=false){anims.push({obj,from,to,t:performance.now()+delay,dur,arc,keep});obj.position.copy(from);obj.visible=false;if(!obj.parent)scene.add(obj)}
function throwChips(from,to,value,delay=0){
 if(!R)return;const kinds=breakdown(value);if(!kinds.length)return;const n=Math.min(14,Math.max(4,kinds.length*3));
 for(let i=0;i<n;i++){const c=chip(kinds[i%kinds.length][0],scene),j=()=>(Math.random()-.5)*.5;
  fly(c,from.clone().add(new THREE.Vector3(j(),.3,j())),to.clone().add(new THREE.Vector3(j(),.1+i*.02,j())),delay+i*45)}}
function dealCards(){const d=S.players.find(p=>p.id===S.dealer);if(!R||!d)return;const from=world(d.seat,3,.4);
 S.players.filter(p=>p.in).forEach((p,i)=>{for(let k=0;k<2;k++)fly(card(scene,.46),from,world(p.seat,4.38,.05),i*80+k*400,420,.8)})}
function muck(seat){if(!R)return;for(let k=0;k<2;k++)fly(card(scene,.46),world(seat,4.38,.05),new THREE.Vector3(k*.2,.05,0),k*60,500,.7)}
const confGeo=()=>new THREE.PlaneGeometry(.14,.2);
let confG,confM;
function burst(seat){if(!R)return;const g=confG||(confG=confGeo()),ms=confM||(confM=[0xffd866,0xffffff,0xff7a59,0x69d2ff].map(c=>new THREE.MeshBasicMaterial({color:c,side:THREE.DoubleSide})));
 for(let i=0;i<90;i++){const o=new THREE.Mesh(g,ms[i%4]),from=world(seat,3.65,.5);const to=from.clone().add(new THREE.Vector3((Math.random()-.5)*4,-.45,(Math.random()-.5)*4));
  fly(o,from,to,Math.random()*250,1300+Math.random()*700,2+Math.random()*2.5)}}

function loop(now){
 requestAnimationFrame(loop);
 if(document.hidden)return;
 if(!view3.touched&&view3.mine===null)view3.goal+=.0022;
 placeCamera();
 const th=view3.th,right=new THREE.Vector3(Math.cos(th),0,Math.sin(th)),near=new THREE.Vector3(-Math.sin(th),0,Math.cos(th));
 board.forEach((c,i)=>{if(!c.visible)return;const k=Math.max(0,Math.min(1,(now-c.userData.born)/450)),e=1-Math.pow(1-k,3);
  c.position.copy(right).multiplyScalar((i-2)*.93*e).addScaledVector(near,.3);c.position.y=.02+(1-e)*1.6;c.rotation.set(0,-th,(1-e)*Math.PI)});
 potG.position.copy(potPos());potG.rotation.y=-th;
 anims=anims.filter(a=>{const k=(now-a.t)/a.dur;if(k<0)return true;if(k>=1){if(!a.keep)scene.remove(a.obj);return false}
  a.obj.visible=true;const e=k*k*(3-2*k);a.obj.position.lerpVectors(a.from,a.to,e);a.obj.position.y+=Math.sin(Math.PI*k)*a.arc;a.obj.rotation.x=a.obj.rotation.z=Math.sin(Math.PI*k)*1.4;return true});
 if(ring.visible){const s=1+Math.sin(now/220)*.05;ring.scale.set(s,s,1);ring.material.opacity=.65+Math.sin(now/220)*.35}
 R.render(scene,cam);
 if(!S)return;
 seats.forEach((s,i)=>{const mineSeat=i===view3.mine,empty=!S.players.some(p=>p.seat===i);
  pin(labels[i],mineSeat?world(i,5.3,0):world(i,empty?5.9:6.4,empty?0:1.5),empty?28:36,mineSeat?30:66);
  pin(betLabels[i],world(i,1.95,.05),20,10);
  if(bubbles[i])pin(bubbles[i],mineSeat?world(i,4.2,1.3):world(i,5.8,2.2),70,30)})}

/* ---------- emoji and short messages ---------- */
const bubbles={};let seenSays={};
function toast(t){const b=$('toast');b.textContent=t;b.style.display='block';clearTimeout(toast.t);toast.t=setTimeout(()=>b.style.display='none',1800)}
function showSays(first){
 for(const [id,m] of Object.entries(S.says||{})){
  if(seenSays[id]===m.n)continue;seenSays[id]=m.n;if(first)continue;
  const p=S.players.find(q=>q.id===id);if(!p)continue;
  if(bubbles[p.seat])bubbles[p.seat].remove();
  const b=document.createElement('div');b.className='bubble'+([...m.text].length<=3&&/\p{Extended_Pictographic}/u.test(m.text)?' emo':'');b.textContent=m.text;$('labels').appendChild(b);bubbles[p.seat]=b;play('pop');
  setTimeout(()=>{b.remove();if(bubbles[p.seat]===b)delete bubbles[p.seat]},4500)}}

/* compare two states and turn the difference into motion and sound */
function effects(o,s){
 if(!o||o.v===s.v||(s.log[s.log.length-1]||'').startsWith('Host undid'))return;
 const winners=[];
 if(s.hand>o.hand){play('card');dealCards();for(const p of s.players)if(p.street)throwChips(world(p.seat,3.65),world(p.seat,2.5),p.street,900);if(s.players.some(p=>p.street))setTimeout(()=>play('chips'),1100);return}
 const closed=o.phase==='betting'&&s.phase!=='betting';
 for(const p of s.players){const q=o.players.find(x=>x.id===p.id);if(!q)continue;
  const acted=(p.n||0)>(q.n||0),paid=o.phase!=='lobby'&&p.stack<q.stack?q.stack-p.stack:0;
  if(paid){throwChips(world(p.seat,3.65),world(p.seat,2.5),paid);play('chips')}
  else if(acted&&p.last.startsWith('Check'))play('check');
  else if(acted&&p.last.startsWith('Fold')){play('fold');muck(p.seat)}
  if(closed&&s.phase!=='lobby'&&q.street+paid)throwChips(world(p.seat,2.5),potPos(),q.street+paid,700);
  if(o.phase!=='lobby'&&p.stack>q.stack){throwChips(potPos(),world(p.seat,3.65),p.stack-q.stack,350);if(s.phase==='lobby')winners.push([p,p.stack-q.stack])}}
 if(o.phase==='deal'&&s.phase!=='deal')play('card');
 if(winners.length){setTimeout(()=>{play('win');winners.forEach(([p])=>burst(p.seat))},700);banner('🏆 '+winners.map(([p,v])=>p.name+' +'+v).join(' · '))}
 if(s.turn===s.me&&(o.turn!==s.me||o.phase!=='betting'))setTimeout(()=>{play('turn');if(navigator.vibrate)navigator.vibrate(200)},250)}

/* ---------- network ---------- */
async function send(cmd,extra={}){
 if(busy)return;busy=true;let j={};
 try{const r=await fetch('/cmd',{method:'POST',body:JSON.stringify({cmd,room,token,v:S&&S.v,...extra})});j=await r.json();
  if(j.error)err(j.error);
  if(j.room)enter(j.room);
  if(j.token){token=j.token;store('pk_'+room,token);last=''}
 }catch(e){err('No connection')}
 busy=false;await poll();return j}
function enter(code){room=code;token=store('pk_'+code);S=null;last='';seenSays={};piles={};view3.mine=null;view3.touched=false;history.replaceState(null,'','?room='+code)}
function home(){room='';token='';S=null;last='';history.replaceState(null,'','/');
 $('menu').style.display=$('share').style.display='none';$('join').style.display='block';$('code').value='';$('labels').style.display='none';$('chat').style.display='none';$('bar').innerHTML='';$('pot').textContent=$('status').textContent=''}
async function poll(){
 if(!room)return;const asked=room;
 try{const t=await (await fetch('/state?room='+asked+'&token='+token)).text();
  if(asked!==room||t===last)return;const n=JSON.parse(t);
  if(n.error){err('Room '+asked+' not found');home();return}
  const o=S;S=n;last=t;
  if(!o||o.v!==S.v){amt=0}
  if(!o||o.hand!==S.hand||o.phase!==S.phase)picks={};
  if(!o||o.turn!==S.turn)proxy=null;
  $('join').style.display='none';$('labels').style.display='';
  if(o&&o.v===S.v&&o.me===S.me){showSays();return}  // only a message changed
  draw();effects(o,S);showSays(!o)
 }catch(e){err('Reconnecting…')}}
function invite(){
 const url=location.origin+'/?room='+room,Q=$('share');
 Q.innerHTML=`<h2>Scan to join</h2><div class="big">${esc(room)}</div><div id="qr"></div><div class="sm" style="word-break:break-all;user-select:text;-webkit-user-select:text">${esc(url)}</div><div class="row"><button id="cp">Copy link</button><button class="go" id="qc">Done</button></div>`;
 if(window.qrcode){const q=qrcode(0,'M');q.addData(url);q.make();$('qr').innerHTML=q.createSvgTag({cellSize:6,margin:12,scalable:true})}
 else $('qr').style.display='none';
 Q.style.display='block';
 $('qc').onclick=()=>Q.style.display='none';
 $('cp').onclick=()=>navigator.clipboard?navigator.clipboard.writeText(url).then(()=>$('cp').textContent='Copied ✓',()=>err('Copy failed')):err('Press and hold the link to copy')}

/* ---------- screen ---------- */
function draw(){
 const me=S.players.find(p=>p.id===S.me);
 const lobby=S.phase==='lobby';
 $('title').textContent=`#${S.room} · ${S.sb}/${S.bb}`;
 $('pot').textContent=S.pot?S.pot:'';
 $('status').textContent={lobby:S.hand?'Hand over':'Waiting to start',betting:S.streetName,deal:'Deal the '+S.streetName.toLowerCase(),showdown:'Showdown'}[S.phase];
 render3d();
 if(me)bar(me,S.me===S.host);
 else{const full=S.players.length>=SEATS;
  // keep the name box intact while someone is typing in it
  if(!$('sn'))$('bar').innerHTML=`<div><b>${full?'Table is full. Rejoining? Enter your name.':'Enter your name, then tap an empty seat'}</b></div><div class="row"><input type="text" id="sn" maxlength="14" placeholder="Your name" value="${esc(store('pkn'))}"></div><div class="row"><button class="mini" id="rj">Rejoin with this name</button><button class="mini" id="lv">Leave room</button></div>`;
  $('rj').onclick=()=>{if(S.players.some(p=>p.name.toLowerCase()===$('sn').value.trim().toLowerCase()))sit();else err('No player with that name. Tap a seat.')};
  $('lv').onclick=home}
 if($('menu').style.display==='block'&&!$('menu').contains(document.activeElement))menu()}
function sit(seat){
 if(S.me)return send('move',{seat});
 const n=$('sn').value.trim();if(!n){err('Enter your name first');$('sn').focus();return}
 store('pkn',n);document.activeElement.blur();send('join',{name:n,seat})}
function bar(me,host){
 const B=$('bar');
 if(S.phase==='lobby'){B.innerHTML=host?'<button class="go" id="x" style="width:100%">Deal new hand</button>':`<div>Waiting for ${esc(name(S.host))} to start…</div>`;if(host)$('x').onclick=()=>send('start');return}
 if(S.phase==='deal'){B.innerHTML=`<div>🂠 Deal the <b>${S.streetName.toLowerCase()}</b> on the table</div>`+(host?'<div class="row"><button class="go" id="x">Cards are out</button></div>':'');if(host)$('x').onclick=()=>send('deal');return}
 if(S.phase==='showdown'){
  if(!host){B.innerHTML=`<div>Show your cards. ${esc(name(S.host))} picks the winner.</div>`;return}
  B.innerHTML='<div class="sm">Deal any remaining cards, then tick the winner(s). Tick several to split.</div>'+S.pots.map((q,i)=>`<div style="margin-top:6px"><b>${S.pots.length>1?(i?'Side pot '+i:'Main pot'):'Pot'}: ${q.amt}</b>${q.who.map(id=>`<label><input type="checkbox" data-i="${i}" value="${id}" ${(picks[i]||[]).includes(id)?'checked':''}>${esc(name(id))}</label>`).join('')}</div>`).join('')+'<button class="go" id="x" style="width:100%">Pay out</button>';
  B.querySelectorAll('[data-i]').forEach(c=>c.onchange=()=>picks[c.dataset.i]=[...B.querySelectorAll(`[data-i="${c.dataset.i}"]:checked`)].map(e=>e.value));
  $('x').onclick=()=>send('award',{winners:S.pots.map((q,i)=>picks[i]||[])});return}
 let p=me;
 if(S.turn!==S.me){
  if(host&&proxy===S.turn)p=S.players.find(q=>q.id===S.turn);
  else{B.innerHTML=`<div>Waiting for <b>${esc(name(S.turn))}</b>…</div>`+(host?'<div class="row"><button class="mini" id="px">Act for them</button></div>':'');if(host)$('px').onclick=()=>{proxy=S.turn;draw()};return}}
 const other=p.id===S.me?'':p.id;
 const owe=Math.max(0,S.bet-p.street),top=p.street+p.stack,min=Math.min(top,S.bet+S.minr);
 const canR=top>S.bet&&(p.acted===null||S.bet-p.acted>=S.minr);
 if(!amt)amt=min;
 let h=`<div><b>${other?'Acting for '+esc(p.name):'Your turn'}</b> · ${owe?'to call '+owe:'no bet to you'}</div>`;
 if(canR){const pot=S.pot+owe,set=v=>Math.max(min,Math.min(top,Math.round(v)));
  h+=`<input type="range" id="sl" min="${min}" max="${top}" step="1" value="${amt}"><div class="row"><button class="mini" id="dn">−${S.bb}</button><button class="mini" data-a="${set(S.bet+pot/2)}">½ pot</button><button class="mini" data-a="${set(S.bet+pot)}">Pot</button><button class="mini" data-a="${top}">All-in</button><button class="mini" id="up">+${S.bb}</button></div>`}
 h+=`<div class="row"><button class="red" id="f">Fold</button>${owe?`<button class="green" id="c">${owe>=p.stack?'All-in '+p.stack:'Call '+owe}</button>`:'<button class="green" id="k">Check</button>'}${canR?'<button class="go" id="r"></button>':''}</div>`;
 B.innerHTML=h;
 const go=(move,amount)=>send('act',{move,amount,for:other});
 $('f').onclick=()=>{if(owe||confirm('You can check for free. Fold anyway?'))go('fold')};
 if($('c'))$('c').onclick=()=>go('call');if($('k'))$('k').onclick=()=>go('check');
 if(!canR)return;
 const label=()=>$('r').textContent=amt>=top?'All-in '+top:(S.bet?'Raise to ':'Bet ')+amt;
 const setA=v=>{amt=Math.max(min,Math.min(top,v));$('sl').value=amt;label()};setA(amt);
 B.querySelectorAll('[data-a]').forEach(e=>e.onclick=()=>setA(+e.dataset.a));
 $('dn').onclick=()=>setA(amt-S.bb);$('up').onclick=()=>setA(amt+S.bb);
 $('sl').oninput=()=>{amt=+$('sl').value;label()};
 $('r').onclick=()=>go('raise',amt)}
function menu(){
 const me=S.players.find(p=>p.id===S.me);if(!me)return;const host=S.me===S.host,lobby=S.phase==='lobby',M=$('menu'),y=M.scrollTop;
 let h=`<div class="row"><button id="cl">✕ Close</button></div><div class="row"><button id="so">${me.out?'I\'m back':'Sit out next hand'}</button>${host?'<button id="un">Undo last step</button>':''}</div>`;
 if(host&&lobby){h+='<h3 style="margin-top:18px">Players</h3>'+S.players.map(p=>`<div style="margin-top:12px"><b>${esc(p.name)}</b> · ${p.stack}<div class="row"><button class="mini" data-c="rebuy" data-id="${p.id}">+${S.start}</button><button class="mini" data-c="set" data-id="${p.id}">Set chips</button><button class="mini" data-c="kick" data-id="${p.id}">Remove</button></div></div>`).join('')+
  `<h3 style="margin-top:18px">Settings</h3><div class="row sm"><span>Start chips</span><span>Small blind</span><span>Big blind</span></div><div class="row"><input id="s0" type="number" value="${S.start}"><input id="s1" type="number" value="${S.sb}"><input id="s2" type="number" value="${S.bb}"></div><div class="row"><button id="sv">Save</button><button class="red" id="rs">Reset chips</button></div>`}
 else if(host)h+='<p class="sm" style="margin-top:12px">Player and blind settings appear between hands.</p>';
 h+=`<h3 style="margin-top:18px">History</h3><div class="sm">${S.log.slice().reverse().map(esc).join('<br>')}</div>`;
 h+='<div class="row" style="margin-top:20px"><button id="ex">Exit to home screen</button></div>';
 M.innerHTML=h;M.scrollTop=y;
 $('ex').onclick=home;
 $('cl').onclick=()=>M.style.display='none';
 $('so').onclick=()=>send('sitout');
 if($('un'))$('un').onclick=()=>send('undo');
 M.querySelectorAll('[data-c]').forEach(e=>e.onclick=()=>{const c=e.dataset.c,id=e.dataset.id;
  if(c==='set'){const v=prompt('Chips for '+name(id),S.players.find(p=>p.id===id).stack);if(v!==null&&v.trim())send(c,{id,amount:v})}
  else if(c!=='kick'||confirm('Remove player?'))send(c,{id})});
 if($('sv')){$('sv').onclick=()=>{document.activeElement.blur();send('settings',{start:$('s0').value,sb:$('s1').value,bb:$('s2').value})};
  $('rs').onclick=()=>{if(confirm('Reset everyone to the starting chips?'))send('reset')}}}
$('ib').onclick=()=>{if(room)invite()};
{const say=t=>{if(!S||!S.me)return toast('Take a seat first');send('say',{text:t});$('chat').style.display='none'};
 for(const e of ['😂','😎','🤔','😱','😭','😡','👏','🔥','🤡','🙏','💰','🐔']){const b=document.createElement('button');b.textContent=e;b.onclick=()=>say(e);$('emos').appendChild(b)}
 for(const t of ['Nice hand!','All in?','Hurry up 😴','Bluffing!','Good game','Unlucky']){const b=document.createElement('button');b.textContent=t;b.onclick=()=>say(t);$('phr').appendChild(b)}
 $('sendmsg').onclick=()=>{const t=$('msg').value.trim();if(t){say(t);$('msg').value='';$('msg').blur()}};
 $('msg').onkeydown=e=>{if(e.key==='Enter')$('sendmsg').click()};
 $('cb').onclick=()=>$('chat').style.display=$('chat').style.display==='block'?'none':'block';
 $('topv').onclick=()=>{view3.top=!view3.top;view3.touched=true};
 $('home3d').onclick=resetView}
$('mb').onclick=()=>{if(!S)return;$('menu').style.display='block';menu()};
$('new').onclick=async()=>{unlock();const n=$('nm').value.trim();if(!n)return err('Enter your name first');store('pkn',n);room='';token='';const j=await send('create',{name:n});if(j&&j.room)invite()};
$('jb').onclick=async()=>{unlock();const c=$('code').value.trim();if(!/^\d{6}$/.test(c))return err('Enter the 6-digit code');const n=$('nm').value.trim();if(n)store('pkn',n);enter(c);await poll()};
$('nm').value=store('pkn');
{const c=new URLSearchParams(location.search).get('room');if(/^\d{6}$/.test(c||'')){enter(c);$('join').style.display='none'}}
init3d();
(async function net(){if(!busy)await poll();setTimeout(net,800)})();
</script></body></html>"""


def handle(body):
    """Run one command inside its room. The caller holds LOCK."""
    global G, UNDO
    if body.get("cmd") == "create":
        if not str(body.get("name", "")).strip():
            raise ValueError("Enter your name first")
        for code in [c for c, r in ROOMS.items() if time.time() - r["seen"] > 86400]:
            del ROOMS[code]
        if len(ROOMS) >= 200:
            raise ValueError("Too many rooms, try again later")
        code = str(secrets.randbelow(900000) + 100000)
        while code in ROOMS:
            code = str(secrets.randbelow(900000) + 100000)
        G, UNDO = new_game(), []
        out = command({"cmd": "join", "name": body["name"]})
        ROOMS[code] = {"g": G, "undo": UNDO, "seen": time.time()}
        return {**out, "room": code}
    room = ROOMS.get(str(body.get("room")))
    if not room:
        raise ValueError("Room not found")
    if body.get("cmd") == "say":
        who = next((p for p in room["g"]["players"] if p["token"] == body.get("token")), None)
        text = " ".join(str(body.get("text", "")).split())[:40]
        if not who:
            raise ValueError("Take a seat first")
        says, now = room.setdefault("says", {}), int(time.time() * 1000)
        if now - says.get(who["id"], {}).get("n", 0) < 1200:
            raise ValueError("Slow down a little")
        if text:
            says[who["id"]] = {"text": text, "n": now}
        return {}
    G, UNDO = copy.deepcopy(room["g"]), list(room["undo"])  # commit only on success
    out = command(body)
    G["v"] += 1
    room.update({"g": G, "undo": UNDO, "seen": time.time()})
    return out


def save():
    with open(SAVE, "w") as f:
        json.dump({c: {"g": r["g"], "seen": r["seen"]} for c, r in ROOMS.items()}, f)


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
        global G
        url = urlparse(self.path)
        if url.path == "/state":
            q = parse_qs(url.query)
            code = q.get("room", [""])[0]
            with LOCK:
                room = ROOMS.get(code)
                if room:
                    room["seen"] = time.time()
                    G = room["g"]
                    out = view(q.get("token", [""])[0])
                    out["room"] = code
                    cutoff = time.time() * 1000 - 8000
                    out["says"] = {k: m for k, m in room.get("says", {}).items() if m["n"] > cutoff}
                else:
                    out = {"error": "noroom"}
                out = json.dumps(out)
            return self.reply(out)
        self.reply(PAGE, "text/html")

    def do_POST(self):
        try:
            body = json.loads(self.rfile.read(min(int(self.headers["Content-Length"]), 10000)))
            with LOCK:
                out = handle(body)
                save()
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
            ROOMS.update({c: {**r, "undo": []} for c, r in json.load(f).items()})
        print(f"Resumed {len(ROOMS)} room(s) (delete poker_rooms.json to start fresh)")
    print(f"\n  Open on every phone:  http://{lan_ip()}:{port}\n  Ctrl+C to stop\n")
    ThreadingHTTPServer(("0.0.0.0", port), Handler).serve_forever()
