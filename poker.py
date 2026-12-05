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
<meta name="theme-color" content="#07090c"><title>Poker Night</title><script src="https://cdnjs.cloudflare.com/ajax/libs/qrcode-generator/1.4.4/qrcode.min.js"></script><style>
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
#table{position:relative;flex:1;min-height:300px}
canvas{position:absolute;inset:0;width:100%;height:100%;pointer-events:none}
#fx{z-index:3}
.seat{position:absolute;z-index:2;transform:translate(-50%,-50%);width:84px;text-align:center;border-radius:14px;padding:4px 3px 5px;background:linear-gradient(#262d38ee,#0f1319ee);border:1.5px solid #ffffff22;box-shadow:0 6px 14px #000a;transition:opacity .3s}
.seat .n{font-size:12px;font-weight:700;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.seat .s{font-size:16px;font-weight:800;color:#ffd866}
.seat .a{font-size:10px;opacity:.7;white-space:nowrap;overflow:hidden}
.seat.me{border-color:#7fc8ff99}
.seat.turn{border-color:#ffd866;animation:glow 1.2s ease-in-out infinite alternate}
@keyframes glow{from{box-shadow:0 0 6px #ffd866aa}to{box-shadow:0 0 24px 5px #ffd866}}
.seat.fold{opacity:.4}
.tag{position:absolute;top:-8px;right:-5px;font-size:10px;font-weight:900;border-radius:20px;min-width:20px;padding:3px 4px;color:#111;background:radial-gradient(circle at 35% 30%,#fff,#c9c4b5);box-shadow:0 2px 4px #000a}
.tag.sb{background:radial-gradient(circle at 35% 30%,#d4ecff,#4b9fe0)}
.tag.bb{background:radial-gradient(circle at 35% 30%,#ffe1b8,#ee8c22)}
.tag.l{right:auto;left:-5px}
.bet{position:absolute;z-index:2;transform:translate(-50%,0);font-size:12px;font-weight:800;background:#000a;border-radius:9px;padding:0 6px}
#mid{position:absolute;left:0;right:0;top:33%;z-index:1;text-align:center;pointer-events:none}
#pot{font-size:30px;font-weight:900;color:#ffe38a;text-shadow:0 2px 8px #000}
#cards{display:flex;justify-content:center;gap:4px;margin:2px}
#cards i{width:22px;height:31px;border-radius:4px;border:1px dashed #ffffff44;transition:all .35s}
#cards i.on{border:2px solid #f4efe2;background:repeating-linear-gradient(45deg,#a3202c 0 3px,#7d1520 3px 6px);box-shadow:0 3px 7px #000a;transform:translateY(-2px)}
#status{font-size:12px;letter-spacing:.1em;text-transform:uppercase;opacity:.85}
#banner{position:absolute;left:50%;top:50%;z-index:4;transform:translate(-50%,-50%) scale(.5);opacity:0;pointer-events:none;white-space:nowrap;background:linear-gradient(#ffe38a,#d69a1e);color:#2a1c00;font-weight:900;font-size:20px;padding:10px 20px;border-radius:30px;box-shadow:0 0 40px #ffd866aa;transition:all .3s cubic-bezier(.2,1.6,.4,1)}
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
<div id="table"><canvas id="bg"></canvas><div id="mid"><div id="status"></div><div id="pot"></div><div id="cards"></div></div><div id="seats"></div><canvas id="fx"></canvas><div id="banner"></div></div>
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
 if(kind==='win'){[523,659,784,1047,1319].forEach((f,i)=>tone(f,t+i*.09,.5,.16,'triangle'));for(let i=0;i<14;i++)tone(2500+Math.random()*2000,t+.3+i*.05,.06,.07,'triangle')}}
function mutedLabel(){$('snd').textContent=muted?'🔇':'🔊'}
$('snd').onclick=()=>{muted=!muted;try{localStorage.setItem('pkm',muted?'1':'0')}catch(e){}mutedLabel();unlock();setTimeout(()=>play('chips'),60)};mutedLabel();

/* ---------- chip rendering ---------- */
const DEN=[[1000,'#d8a622'],[500,'#7b3fb8'],[100,'#23262d'],[25,'#178a52'],[5,'#c8323a'],[1,'#dcd8cc']];
const sprites={};
function sprite(color){
 if(sprites[color])return sprites[color];
 const c=document.createElement('canvas');c.width=96;c.height=80;const x=c.getContext('2d'),cx=48,cy=34,rx=44,ry=27,h=11;
 const oval=(y,a,b)=>{x.beginPath();x.ellipse(cx,y,a,b,0,0,7)};
 // rim
 x.beginPath();x.ellipse(cx,cy+h,rx,ry,0,0,Math.PI);x.ellipse(cx,cy,rx,ry,0,Math.PI,0,true);x.closePath();
 x.fillStyle=color;x.fill();x.save();x.clip();
 x.fillStyle='#f4f0e6';for(const a of [.35,1.2,1.95,2.8])x.fillRect(cx+Math.cos(a)*rx-5,0,10,80);
 let g=x.createLinearGradient(4,0,92,0);g.addColorStop(0,'#000b');g.addColorStop(.3,'#0001');g.addColorStop(.42,'#fff5');g.addColorStop(.6,'#0002');g.addColorStop(1,'#000c');
 x.fillStyle=g;x.fillRect(0,0,96,80);x.restore();
 // face
 oval(cy,rx,ry);x.fillStyle=color;x.fill();
 x.save();x.translate(cx,cy);x.scale(1,ry/rx);x.fillStyle='#f4f0e6';
 for(let i=0;i<6;i++){x.rotate(Math.PI/3);x.beginPath();x.arc(0,0,rx-1,-.19,.19);x.arc(0,0,rx*.73,.19,-.19,true);x.fill()}
 x.strokeStyle='#ffffffaa';x.lineWidth=2.5;x.setLineDash([5,5]);x.beginPath();x.arc(0,0,rx*.58,0,7);x.stroke();x.restore();
 // overhead light
 g=x.createRadialGradient(cx-16,cy-14,2,cx,cy,rx+6);g.addColorStop(0,'#fff9');g.addColorStop(.4,'#fff1');g.addColorStop(1,'#0007');
 oval(cy,rx,ry);x.fillStyle=g;x.fill();x.strokeStyle='#ffffff55';x.lineWidth=1.2;x.stroke();
 return sprites[color]=c}
function drawChip(x,px,py,w,color){x.drawImage(sprite(color),px-w/2,py-w*34/96,w,w*80/96)}
function stacksFor(v){const out=[];for(const [d,c] of DEN){let n=Math.floor(v/d);v-=n*d;while(n>0&&out.length<12){out.push([c,Math.min(n,10)]);n-=10}}return out}
function drawPile(x,px,py,value,w){
 const st=stacksFor(value);if(!st.length)return;
 const per=Math.min(st.length,4),rows=Math.ceil(st.length/4);
 for(let r=0;r<rows;r++){const row=st.slice(r*4,r*4+4);
  row.forEach(([color,n],i)=>{const cx=px+(i-(Math.min(row.length,per)-1)/2)*w*1.02+(r%2)*w*.4,cy=py+(r-(rows-1)/2)*w*.55;
   x.fillStyle='#0006';x.beginPath();x.ellipse(cx+w*.14,cy+w*.17,w*.55,w*.3,0,0,7);x.fill();
   for(let k=0;k<n;k++)drawChip(x,cx+Math.sin(k*7+i)*.8,cy-k*w*.11,w,color)})}}

/* ---------- table + animation ---------- */
const bg=$('bg').getContext('2d'),fx=$('fx').getContext('2d');
let W=0,H=0,pos={},fly=[],sparks=[],shownPot=0;
function size(){const r=$('table').getBoundingClientRect(),d=Math.min(devicePixelRatio||1,3);W=r.width;H=r.height;
 for(const c of [bg,fx]){c.canvas.width=W*d;c.canvas.height=H*d;c.setTransform(d,0,0,d,0,0)}}
new ResizeObserver(()=>{size();if(S)draw()}).observe($('table'));
function rrect(x,a,b,w,h){const r=Math.min(w,h)/2;x.beginPath();x.moveTo(a+r,b);x.arcTo(a+w,b,a+w,b+h,r);x.arcTo(a+w,b+h,a,b+h,r);x.arcTo(a,b+h,a,b,r);x.arcTo(a,b,a+w,b,r);x.closePath()}
function felt(){
 const x=bg,m=30,w=W-2*m,h=H-52,y=26;x.clearRect(0,0,W,H);
 x.save();x.shadowColor='#000';x.shadowBlur=30;x.shadowOffsetY=14;rrect(x,m-18,y-14,w+36,h+28);x.fillStyle='#3a2012';x.fill();x.restore();
 let g=x.createLinearGradient(0,0,W,H);g.addColorStop(0,'#8a5630');g.addColorStop(.25,'#3d2010');g.addColorStop(.55,'#6e4022');g.addColorStop(1,'#2a1409');
 rrect(x,m-18,y-14,w+36,h+28);x.fillStyle=g;x.fill();x.strokeStyle='#ffd9a055';x.lineWidth=1.5;x.stroke();
 rrect(x,m-5,y-3,w+10,h+6);x.fillStyle='#17100a';x.fill();x.strokeStyle='#d8ad52';x.lineWidth=2;x.stroke();
 g=x.createRadialGradient(W/2,H*.4,10,W/2,H*.46,H*.62);g.addColorStop(0,'#2aa56c');g.addColorStop(.45,'#137049');g.addColorStop(1,'#062a1d');
 rrect(x,m,y,w,h);x.fillStyle=g;x.fill();
 x.save();x.clip();for(let i=0;i<2600;i++){x.fillStyle=i%2?'#ffffff0c':'#00000018';x.fillRect(m+(i*97.31)%w,y+(i*57.77+i*i*.013)%h,1.3,1.3)}x.restore();
 rrect(x,m+14,y+14,w-28,h-28);x.strokeStyle='#e9d18a30';x.lineWidth=1.5;x.stroke();
 x.fillStyle='#ffffff12';x.font='900 24px Georgia,serif';x.textAlign='center';x.fillText('♠ ♥ ♣ ♦',W/2,H*.68)}
const SEATS=10;let spots=[];
function seatPos(){
 const me=S.players.find(p=>p.id===S.me),mine=me?me.seat:0;pos={};spots=[];
 for(let i=0;i<SEATS;i++){const a=Math.PI/2+2*Math.PI*((i-mine+SEATS)%SEATS)/SEATS,c=Math.cos(a),s=Math.sin(a);
  // superellipse keeps ten seats apart on a tall narrow screen
  const sx=W/2+Math.sign(c)*Math.pow(Math.abs(c),.7)*(W/2-45),sy=H/2+Math.sign(s)*Math.pow(Math.abs(s),.85)*(H/2-30);
  spots.push({x:sx,y:sy,bx:sx+(W/2-sx)*(Math.abs(c)<.35?.36:.46),by:sy+(H/2-sy)*(Math.abs(c)<.35?.34:.12)})}
 for(const p of S.players)pos[p.id]=spots[p.seat]}
const potXY=()=>({x:W/2,y:H*.58});
function scene(){
 felt();if(!S)return;
 drawPile(bg,potXY().x,potXY().y,shownPot,W<360?19:23);
 for(const p of S.players)if(p.street)drawPile(bg,pos[p.id].bx,pos[p.id].by,p.street,17)}
function throwChips(a,b,value,delay=0){
 const cols=stacksFor(value).map(s=>s[0]);if(!cols.length)return;
 const n=Math.min(12,Math.max(4,cols.length*2));
 for(let i=0;i<n;i++)fly.push({a,b,color:cols[i%cols.length],t:performance.now()+delay+i*45,dx:(Math.random()-.5)*18,dy:(Math.random()-.5)*10});
 tick()}
function burst(at){for(let i=0;i<70;i++){const a=Math.random()*7,v=1+Math.random()*4;sparks.push({x:at.x,y:at.y,vx:Math.cos(a)*v,vy:Math.sin(a)*v-2,l:1,c:['#ffe38a','#fff','#ffb14e'][i%3]})}tick()}
let running=false;
function tick(){if(running)return;running=true;requestAnimationFrame(function frame(now){
 fx.clearRect(0,0,W,H);
 fly=fly.filter(f=>{const k=(now-f.t)/520;if(k<0)return true;if(k>=1)return false;const e=1-Math.pow(1-k,3);
  drawChip(fx,f.a.x+(f.b.x-f.a.x)*e+f.dx,f.a.y+(f.b.y-f.a.y)*e+f.dy-Math.sin(Math.PI*e)*46,22,f.color);return true});
 sparks=sparks.filter(s=>{s.x+=s.vx;s.y+=s.vy;s.vy+=.12;s.l-=.016;if(s.l<=0)return false;fx.globalAlpha=s.l;fx.fillStyle=s.c;fx.fillRect(s.x,s.y,3.5,3.5);fx.globalAlpha=1;return true});
 if(fly.length||sparks.length)requestAnimationFrame(frame);else running=false})}
function banner(t){const b=$('banner');b.textContent=t;b.classList.add('on');clearTimeout(banner.t);banner.t=setTimeout(()=>b.classList.remove('on'),2600)}

/* compare two states and turn the difference into motion and sound */
function effects(o,s){
 if(!o||o.v===s.v||(s.log[s.log.length-1]||'').startsWith('Host undid'))return;
 const old=id=>o.players.find(p=>p.id===id),winners=[];
 if(s.hand>o.hand){play('card');for(const p of s.players)if(p.total||p.street)throwChips(pos[p.id],{x:pos[p.id].bx,y:pos[p.id].by},p.street);if(s.players.some(p=>p.street))setTimeout(()=>play('chips'),350);return}
 for(const p of s.players){const q=old(p.id);if(!q)continue;
  const acted=(p.n||0)>(q.n||0);
  if(o.phase!=='lobby'&&p.stack<q.stack){throwChips(pos[p.id],{x:pos[p.id].bx,y:pos[p.id].by},q.stack-p.stack);play('chips')}
  else if(acted&&p.last.startsWith('Check'))play('check');
  else if(acted&&p.last.startsWith('Fold'))play('fold');
  if(o.phase!=='lobby'&&p.stack>q.stack){const won=s.phase==='lobby';throwChips(potXY(),pos[p.id],p.stack-q.stack,350);if(won)winners.push([p,p.stack-q.stack])}}
 const closed=o.phase==='betting'&&s.phase!=='betting';
 if(closed)for(const p of s.players){const q=old(p.id);if(!q)continue;const v=q.street+Math.max(0,q.stack-p.stack);if(v&&s.phase!=='lobby')throwChips({x:pos[p.id].bx,y:pos[p.id].by},potXY(),v,550)}
 if(o.phase==='deal'&&s.phase!=='deal')play('card');
 if(winners.length){setTimeout(()=>{play('win');winners.forEach(([p])=>burst(pos[p.id]))},500);banner('🏆 '+winners.map(([p,v])=>p.name+' +'+v).join(' · '))}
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
function enter(code){room=code;token=store('pk_'+code);S=null;last='';fly=[];sparks=[];history.replaceState(null,'','?room='+code)}
function home(){room='';token='';S=null;last='';history.replaceState(null,'','/');
 $('menu').style.display=$('share').style.display='none';$('join').style.display='block';$('code').value='';$('seats').innerHTML='';$('bar').innerHTML='';$('pot').textContent=$('status').textContent=''}
async function poll(){
 if(!room)return;const asked=room;
 try{const t=await (await fetch('/state?room='+asked+'&token='+token)).text();
  if(asked!==room||t===last)return;const n=JSON.parse(t);
  if(n.error){err('Room '+asked+' not found');home();return}
  const o=S;S=n;last=t;
  if(!o||o.v!==S.v){amt=0}
  if(!o||o.hand!==S.hand||o.phase!==S.phase)picks={};
  if(!o||o.turn!==S.turn)proxy=null;
  $('join').style.display='none';
  seatPos();draw();effects(o,S)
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
 seatPos();
 const lobby=S.phase==='lobby';
 shownPot=Math.max(0,S.pot-S.players.reduce((a,p)=>a+p.street,0));
 $('title').textContent=`#${S.room} · ${S.sb}/${S.bb}`;
 $('pot').textContent=S.pot?S.pot:'';
 $('status').textContent={lobby:S.hand?'Hand over':'Waiting to start',betting:S.streetName,deal:'Deal the '+S.streetName.toLowerCase(),showdown:'Showdown'}[S.phase];
 const dealt=lobby?0:S.phase==='showdown'?5:[0,3,4,5][Math.max(0,S.street-(S.phase==='deal'?1:0))];
 if(!$('cards').children.length)$('cards').innerHTML='<i></i>'.repeat(5);
 [...$('cards').children].forEach((c,i)=>c.classList.toggle('on',i<dealt));
 $('seats').innerHTML=S.players.map(p=>{const q=pos[p.id];
  const tags=(p.id===S.dealer?'<span class="tag l">D</span>':'')+(p.id===S.sbp?'<span class="tag sb">SB</span>':p.id===S.bbp?'<span class="tag bb">BB</span>':'');
  const sub=p.out?'sitting out':(!lobby&&!p.in)?'next hand':p.last;
  return `<div class="seat ${p.id===S.me?'me':''} ${p.id===S.turn?'turn':''} ${p.folded?'fold':''}" style="left:${q.x}px;top:${q.y}px">${tags}<div class="n">${esc(p.name)}</div><div class="s">${p.stack}</div><div class="a">${esc(sub||' ')}</div></div>`+(p.street?`<div class="bet" style="left:${q.bx}px;top:${q.by+8}px">${p.street}</div>`:'')}).join('')+spots.map((q,i)=>S.players.some(p=>p.seat===i)||(me&&!lobby)?'':`<button class="seat empty" data-seat="${i}" style="left:${q.x}px;top:${q.y}px">${me?'Move':'+ Sit'}</button>`).join('');
 $('seats').querySelectorAll('[data-seat]').forEach(e=>e.onclick=()=>sit(+e.dataset.seat));
 scene();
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
$('mb').onclick=()=>{if(!S)return;$('menu').style.display='block';menu()};
$('new').onclick=async()=>{unlock();const n=$('nm').value.trim();if(!n)return err('Enter your name first');store('pkn',n);room='';token='';const j=await send('create',{name:n});if(j&&j.room)invite()};
$('jb').onclick=async()=>{unlock();const c=$('code').value.trim();if(!/^\d{6}$/.test(c))return err('Enter the 6-digit code');const n=$('nm').value.trim();if(n)store('pkn',n);enter(c);await poll()};
$('nm').value=store('pkn');
{const c=new URLSearchParams(location.search).get('room');if(/^\d{6}$/.test(c||'')){enter(c);$('join').style.display='none'}}
(async function loop(){if(!busy)await poll();setTimeout(loop,800)})();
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
