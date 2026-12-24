// سرور بازی حکم: بدون هیچ وابستگی، فقط Node.js 18 به بالا
'use strict';
const http = require('http');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');

const PORT = process.env.PORT || 3000;
const BOT_TOKEN = process.env.BOT_TOKEN || '';
const PUBLIC_URL = (process.env.PUBLIC_URL || process.env.RENDER_EXTERNAL_URL || '').replace(/\/$/, '');
let BOT_USERNAME = process.env.BOT_USERNAME || '';
const SPEED = Number(process.env.SPEED || 1); // فقط برای آزمایش: زمان‌ها را کوتاه می‌کند

// ───── زمان‌بندی‌ها (میلی‌ثانیه) ─────
const T = {
  turn: 25000 / SPEED,        // مهلت هر حرکت
  quickWait: 20000 / SPEED,   // انتظار میز تصادفی تا پر شدن با ربات
  bot: 900 / SPEED,
  trickEnd: 1800 / SPEED,
  handEnd: 6500 / SPEED,
  pick: 2500 / SPEED,
  pickEach: 280 / SPEED,
  trump: 1600 / SPEED,
};
const MAX_MISS = 2; // بعد از این تعداد حرکت خودکار پشت‌سرهم، بازیکن «بیرون» می‌شود

// ───── قوانین حکم ─────
const SUITS = ['S', 'H', 'C', 'D'];
const team = (p) => p % 2;
const nextSeat = (p) => (p + 1) % 4;
const suit = (c) => c[0];
const rank = (c) => Number(c.slice(1));
const BOTS = ['آرش', 'مینا', 'کاوه', 'شیرین', 'رها', 'پیمان', 'ستاره', 'بهرام'];

function shuffle() {
  const d = [];
  for (const s of SUITS) for (let r = 2; r <= 14; r++) d.push(s + r);
  for (let i = d.length - 1; i > 0; i--) {
    const j = crypto.randomInt(i + 1);
    [d[i], d[j]] = [d[j], d[i]];
  }
  return d;
}
const isBot = (r, p) => { const x = r.players[p]; return !x || x.bot || x.out; };

function sortHand(hand, trump) {
  const order = ['S', 'H', 'C', 'D'];
  if (trump) order.sort((a, b) => (b === trump) - (a === trump));
  return [...hand].sort((a, b) => order.indexOf(suit(a)) - order.indexOf(suit(b)) || rank(b) - rank(a));
}
function legalCards(r, p) {
  const hand = r.hands[p];
  if (!r.trick.length) return hand;
  const same = hand.filter((c) => suit(c) === suit(r.trick[0].c));
  return same.length ? same : hand;
}
const beats = (a, b, trump) => (suit(a) === suit(b) ? rank(a) > rank(b) : suit(a) === trump);
const winnerOf = (r) => r.trick.reduce((w, t) => (beats(t.c, w.c, r.trump) ? t : w));

function startMatch(r, now) {
  const pool = [...BOTS].sort(() => Math.random() - 0.5);
  for (let i = 0; i < 4; i++) if (!r.players[i]) r.players[i] = { bot: true, name: pool.pop() };
  const deck = shuffle();
  let p = crypto.randomInt(4);
  r.draw = [];
  for (;;) {
    const c = deck.pop();
    r.draw.push({ p, c });
    if (rank(c) === 14) break;
    p = nextSeat(p);
  }
  Object.assign(r, { phase: 'pick', hakem: p, turn: null, trump: null, scores: [0, 0], tricks: [0, 0],
    trick: [], hands: [[], [], [], []], last: null, result: null, at: now });
}
function newHand(r, now) {
  const deck = shuffle();
  const hands = [[], [], [], []];
  hands[r.hakem] = deck.splice(0, 5);
  Object.assign(r, { phase: 'trump', hands, deck, trump: null, turn: r.hakem, trick: [], tricks: [0, 0],
    played: [], voids: ['', '', '', ''], draw: [], last: null, result: null, at: now });
}
function setTrump(r, s, now) {
  if (r.phase !== 'trump' || !SUITS.includes(s)) return false;
  const order = [0, 1, 2, 3].map((k) => (r.hakem + k) % 4);
  for (const p of order.slice(1)) r.hands[p].push(...r.deck.splice(0, 5));
  for (let k = 0; k < 2; k++) for (const p of order) r.hands[p].push(...r.deck.splice(0, 4));
  Object.assign(r, { trump: s, phase: 'play', turn: r.hakem, at: now });
  return true;
}
function playCard(r, p, c, now) {
  if (r.phase !== 'play' || r.turn !== p || r.trick.length === 4 || !legalCards(r, p).includes(c)) return false;
  if (r.trick.length && suit(c) !== suit(r.trick[0].c)) r.voids[p] += suit(r.trick[0].c);
  r.hands[p] = r.hands[p].filter((x) => x !== c);
  r.trick.push({ p, c });
  r.played.push(c);
  r.turn = r.trick.length === 4 ? winnerOf(r).p : nextSeat(p);
  r.at = now;
  return true;
}
function collect(r, now) {
  const w = winnerOf(r).p;
  r.tricks[team(w)]++;
  r.last = r.trick; r.trick = []; r.turn = w; r.at = now;
  if (r.tricks[team(w)] < 7) return;
  const win = team(w);
  let pts = 1, label = '';
  if (r.tricks[1 - win] === 0) {
    if (team(r.hakem) === win) { pts = 2; label = 'کُت'; } else { pts = 3; label = 'حاکم‌کُت'; }
  }
  r.scores[win] += pts;
  if (team(r.hakem) !== win) r.hakem = nextSeat(r.hakem);
  r.result = { win, pts, label };
  r.phase = r.scores[win] >= 7 ? 'over' : 'hand';
  r.turn = null;
}
function botTrump(r) {
  const hand = r.hands[r.hakem];
  const score = (s) => hand.filter((c) => suit(c) === s).reduce((a, c) => a + 10 + Math.max(0, rank(c) - 9), 0);
  return SUITS.reduce((best, s) => (score(s) > score(best) ? s : best));
}
function botCard(r, p) {
  const hand = r.hands[p], legal = legalCards(r, p), Tr = r.trump, mate = (p + 2) % 4;
  const unseen = (x) => !r.played.includes(x) && !hand.includes(x);
  const boss = (c) => { for (let k = rank(c) + 1; k <= 14; k++) if (unseen(suit(c) + k)) return false; return true; };
  const cost = (c) => rank(c) + (suit(c) === Tr ? 100 : 0) + (suit(c) !== Tr && boss(c) ? 20 : 0);
  const low = (list) => list.reduce((a, b) => (cost(b) < cost(a) ? b : a));
  if (!r.trick.length) {
    const opps = [nextSeat(p), (p + 3) % 4];
    const safe = legal.filter((c) => suit(c) !== Tr && boss(c) && !opps.some((o) => r.voids[o].includes(suit(c))));
    if (safe.length) return safe[0];
    const bigTrump = legal.find((c) => suit(c) === Tr && boss(c));
    if (bigTrump && team(p) === team(r.hakem) && hand.filter((c) => suit(c) === Tr).length >= 3) return bigTrump;
    return low(legal);
  }
  const w = winnerOf(r), pos = r.trick.length, lead = suit(r.trick[0].c);
  const winners = legal.filter((c) => beats(c, w.c, Tr));
  if (w.p === mate && (pos === 3 || boss(w.c) || rank(w.c) >= 13 || (suit(w.c) === Tr && lead !== Tr))) return low(legal);
  if (!winners.length) return low(legal);
  if (suit(winners[0]) !== lead) return w.p === mate ? low(legal) : low(winners);
  if (pos === 3) return low(winners);
  const top = winners.reduce((a, b) => (rank(b) > rank(a) ? b : a));
  return boss(top) || (pos === 2 && rank(top) >= 10) ? top : low(legal);
}

// ───── میزها و نشست‌ها ─────
const rooms = new Map();    // کد → میز
const sessions = new Map(); // توکن → نشست

function makeCode() {
  for (;;) {
    const c = String(10000 + crypto.randomInt(90000));
    if (!rooms.has(c)) return c;
  }
}
function newRoom(code, kind, now) {
  const r = { code, kind, host: null, players: [null, null, null, null], phase: 'lobby', hakem: null, trump: null,
    turn: null, hands: [[], [], [], []], deck: [], trick: [], tricks: [0, 0], scores: [0, 0], played: [],
    voids: ['', '', '', ''], draw: [], last: null, result: null, at: now, deadline: 0, startAt: 0,
    sessions: new Set(), emptySince: 0 };
  if (kind === 'public') r.startAt = now + T.quickWait;
  rooms.set(code, r);
  return r;
}
const seatOf = (r, uid) => r.players.findIndex((x) => x && !x.bot && x.uid === uid);
const humans = (r) => r.players.filter((x) => x && !x.bot);

function arm(r, now) { // مهلت حرکت نفر بعدی
  let p = -1;
  if (r.phase === 'trump') p = r.hakem;
  else if (r.phase === 'play' && r.trick.length < 4) p = r.turn;
  r.deadline = p >= 0 && !isBot(r, p) ? now + T.turn : 0;
}
function penalize(r, p) {
  const x = r.players[p];
  x.miss = (x.miss || 0) + 1;
  if (x.miss >= MAX_MISS) x.out = true;
}

function step(r, now) { // یک گام زمان‌دار؛ true یعنی چیزی عوض شد
  const passed = now - r.at;
  if (r.phase === 'lobby') {
    if (r.kind === 'public' && now >= r.startAt) { startMatch(r, now); return true; }
    return false;
  }
  if (r.phase === 'pick' && passed > T.pick + r.draw.length * T.pickEach) { newHand(r, now); return true; }
  if (r.phase === 'hand' && passed > T.handEnd) { newHand(r, now); return true; }
  if (r.phase === 'trump') {
    const p = r.hakem;
    if (isBot(r, p) && passed > T.trump) return setTrump(r, botTrump(r), now);
    if (!isBot(r, p) && r.deadline && now > r.deadline) { penalize(r, p); return setTrump(r, botTrump(r), now); }
  }
  if (r.phase === 'play') {
    if (r.trick.length === 4) { if (passed > T.trickEnd) { collect(r, now); return true; } return false; }
    const p = r.turn;
    if (isBot(r, p) && passed > T.bot) return playCard(r, p, botCard(r, p), now);
    if (!isBot(r, p) && r.deadline && now > r.deadline) { penalize(r, p); return playCard(r, p, botCard(r, p), now); }
  }
  return false;
}

function view(r, uid, now) {
  const me = seatOf(r, uid);
  const myTurn = me >= 0 && r.phase === 'play' && r.turn === me && r.trick.length < 4;
  return {
    code: r.code, kind: r.kind, me, host: r.host === uid, phase: r.phase,
    players: r.players.map((x) => x && { name: x.name, bot: !!x.bot, out: !!x.out }),
    hakem: r.hakem, trump: r.trump, turn: r.turn, deadline: r.deadline, startAt: r.startAt,
    hand: me >= 0 ? sortHand(r.hands[me], r.trump) : [],
    legal: myTurn ? legalCards(r, me) : [],
    counts: r.hands.map((h) => h.length),
    trick: r.trick, tricks: r.tricks, scores: r.scores,
    draw: r.phase === 'pick' ? r.draw : [], result: r.result,
    watchers: [...r.sessions].filter((s) => seatOf(r, s.uid) < 0).length,
  };
}

function send(s, payload) {
  if (!s.res) return;
  try { s.res.write('data: ' + JSON.stringify(payload) + '\n\n'); } catch (e) { s.res = null; }
}
function push(r) {
  const now = Date.now();
  for (const s of r.sessions) send(s, { t: 'state', now, room: view(r, s.uid, now) });
}
function pushMenu(s, err) {
  send(s, { t: 'state', now: Date.now(), room: null, online: sessions.size, err });
}

function detach(s) {
  const r = s.room && rooms.get(s.room);
  s.room = null;
  if (!r) return;
  r.sessions.delete(s);
  const i = seatOf(r, s.uid);
  const stillHere = [...r.sessions].some((o) => o.uid === s.uid);
  if (i >= 0 && !stillHere) {
    if (r.phase === 'lobby') {
      r.players[i] = null;
      if (r.host === s.uid) r.host = (humans(r)[0] || {}).uid || null;
    } else {
      r.players[i].out = true; // ربات جای او را می‌گیرد
      r.players[i].miss = MAX_MISS;
    }
  }
  if (!humans(r).length && !r.sessions.size) rooms.delete(r.code);
  else push(r);
}
function attach(s, r, now) {
  if (s.room === r.code) return;
  if (s.room) detach(s);
  s.room = r.code;
  r.sessions.add(s);
  r.emptySince = 0;
}
function sit(r, s, seat) {
  const x = r.players[seat];
  if (x) return false;
  const cur = seatOf(r, s.uid);
  if (cur >= 0) r.players[cur] = null;
  r.players[seat] = { uid: s.uid, name: s.name, miss: 0, out: false };
  if (!r.host) r.host = s.uid;
  return true;
}
function autoSit(r, s) {
  const order = [0, 1, 2, 3];
  for (const i of order) if (!r.players[i]) return sit(r, s, i);
  return false;
}

function act(s, d) {
  const now = Date.now();
  const op = d.op;
  let r = s.room && rooms.get(s.room);
  if (s.room && !r) s.room = null;

  if (op === 'solo') {
    detach(s);
    r = newRoom(makeCode(), 'solo', now);
    attach(s, r, now); sit(r, s, 0); startMatch(r, now);
  } else if (op === 'quick') {
    detach(s);
    r = [...rooms.values()].find((x) => x.kind === 'public' && x.phase === 'lobby' && x.players.some((p) => !p));
    if (!r) r = newRoom(makeCode(), 'public', now);
    attach(s, r, now); autoSit(r, s);
    if (humans(r).length === 4) r.startAt = now + 1500 / SPEED;
  } else if (op === 'create') {
    detach(s);
    r = newRoom(makeCode(), 'private', now);
    attach(s, r, now); sit(r, s, 0);
  } else if (op === 'join') {
    const code = String(d.code || '').replace(/[۰-۹]/g, (c) => c.charCodeAt(0) - 1776).replace(/[٠-٩]/g, (c) => c.charCodeAt(0) - 1632).trim();
    if (!/^[A-Za-z0-9]{1,12}$/.test(code)) return pushMenu(s, 'کد میز درست نیست');
    let t = rooms.get(code);
    if (!t && d.create) { t = newRoom(code, 'private', now); } // لینک‌های گروه تلگرام
    if (!t) return pushMenu(s, 'میزی با این کد پیدا نشد');
    if (s.room !== code) detach(s);
    r = t;
    attach(s, r, now);
    const i = seatOf(r, s.uid);
    if (i >= 0) { r.players[i].out = false; r.players[i].miss = 0; r.players[i].name = s.name; }
    else if (r.phase === 'lobby') {
      autoSit(r, s);
      if (r.kind === 'public' && humans(r).length === 4) r.startAt = now + 1500 / SPEED;
    }
  } else if (!r) {
    return pushMenu(s);
  } else if (op === 'seat' && r.phase === 'lobby' && r.kind === 'private') {
    sit(r, s, Number(d.seat));
  } else if (op === 'botseat' && r.phase === 'lobby' && r.kind === 'private' && r.host === s.uid) {
    const k = Number(d.seat), x = r.players[k];
    if (k >= 0 && k < 4 && (!x || x.bot)) { const used = r.players.filter(Boolean).map((q) => q.name); const free = BOTS.filter((n) => !used.includes(n)); r.players[k] = x ? null : { bot: true, name: free[crypto.randomInt(free.length)] }; }
  } else if (op === 'start') {
    const ok = (r.phase === 'lobby' && r.kind === 'private' && r.host === s.uid) ||
      (r.phase === 'over' && (r.kind !== 'private' || r.host === s.uid) && seatOf(r, s.uid) >= 0);
    if (ok) startMatch(r, now);
  } else if (op === 'trump') {
    const i = seatOf(r, s.uid);
    if (i >= 0 && i === r.hakem && setTrump(r, d.suit, now)) r.players[i].miss = 0;
  } else if (op === 'play') {
    const i = seatOf(r, s.uid);
    if (i >= 0 && playCard(r, i, d.card, now)) r.players[i].miss = 0;
  } else if (op === 'back') {
    const i = seatOf(r, s.uid);
    if (i >= 0) { r.players[i].out = false; r.players[i].miss = 0; }
  } else if (op === 'leave') {
    detach(s);
    return pushMenu(s);
  }
  if (r && rooms.has(r.code)) { arm(r, now); push(r); }
}

// حلقه‌ی زمان: ربات‌ها، مهلت حرکت‌ها و پاک‌سازی
setInterval(() => {
  const now = Date.now();
  for (const r of rooms.values()) {
    if (step(r, now)) { arm(r, now); push(r); }
    if (!r.sessions.size) { r.emptySince = r.emptySince || now; if (now - r.emptySince > 120000) rooms.delete(r.code); }
    else r.emptySince = 0;
  }
  for (const [k, s] of sessions) if (!s.res && now - s.last > 600000) { detach(s); sessions.delete(k); }
}, 250);
setInterval(() => { for (const s of sessions.values()) if (s.res) try { s.res.write(': ♥\n\n'); } catch (e) { s.res = null; } }, 20000);

// ───── ورود (تلگرام یا مهمان) ─────
function checkInitData(init) {
  if (!BOT_TOKEN) return null;
  const p = new URLSearchParams(init);
  const hash = p.get('hash'); p.delete('hash');
  const str = [...p.entries()].map(([k, v]) => k + '=' + v).sort().join('\n');
  const secret = crypto.createHmac('sha256', 'WebAppData').update(BOT_TOKEN).digest();
  const mine = crypto.createHmac('sha256', secret).update(str).digest('hex');
  if (!hash || mine.length !== hash.length || !crypto.timingSafeEqual(Buffer.from(mine), Buffer.from(hash))) return null;
  if (Date.now() / 1000 - Number(p.get('auth_date')) > 86400 * 2) return null;
  try { return JSON.parse(p.get('user')); } catch (e) { return null; }
}
function login(body) {
  let uid, name;
  if (body.init) {
    const u = BOT_TOKEN ? checkInitData(body.init) : (() => { try { return JSON.parse(new URLSearchParams(body.init).get('user')); } catch (e) { return null; } })();
    if (!u) return null;
    uid = 'tg:' + u.id; name = u.first_name || 'بازیکن';
  } else {
    const g = String(body.guest || '');
    if (!/^[a-f0-9]{16,40}$/.test(g)) return null;
    uid = 'guest:' + g; name = String(body.name || 'مهمان');
  }
  name = name.replace(/[<>&"']/g, '').slice(0, 18) || 'بازیکن';
  const token = crypto.randomBytes(18).toString('hex');
  const s = { token, uid, name, room: null, res: null, last: Date.now() };
  sessions.set(token, s);
  return s;
}

// ───── ربات تلگرام (اختیاری، با وب‌هوک) ─────
async function tgApi(method, body) {
  const r = await fetch(`https://api.telegram.org/bot${BOT_TOKEN}/${method}`, {
    method: 'POST', headers: { 'Content-Type': 'application/json' }, body: JSON.stringify(body) });
  return r.json();
}
const HOOK = BOT_TOKEN ? crypto.createHash('sha256').update(BOT_TOKEN).digest('hex').slice(0, 24) : '';
async function onUpdate(u) {
  const m = u.message;
  if (!m || !m.text || !/^\/(start|hokm)(@\w+)?(\s|$)/i.test(m.text)) return;
  if (!BOT_USERNAME) BOT_USERNAME = (await tgApi('getMe', {})).result.username;
  const priv = m.chat.type === 'private';
  const code = 'g' + crypto.randomBytes(4).toString('hex');
  await tgApi('sendMessage', {
    chat_id: m.chat.id,
    message_thread_id: m.is_topic_message ? m.message_thread_id : undefined,
    text: priv ? '🃏 به بازی حکم خوش آمدید!\nبازی با ربات، میز تصادفی یا ساخت میز با کد.'
      : '🃏 میز حکم آماده است.\nهر که وارد شود روی یک صندلی می‌نشیند؛ اولین نفر سازنده‌ی میز است و می‌تواند جای خالی را ربات کند.',
    reply_markup: { inline_keyboard: [[priv && PUBLIC_URL ? { text: '🃏 شروع بازی', web_app: { url: PUBLIC_URL } }
      : { text: 'ورود به میز', url: `https://t.me/${BOT_USERNAME}?startapp=${code}` }]] },
  });
}
async function setupBot() {
  if (!BOT_TOKEN || !PUBLIC_URL) { console.log('ربات تلگرام تنظیم نشده (BOT_TOKEN و PUBLIC_URL)'); return; }
  try {
    BOT_USERNAME = BOT_USERNAME || (await tgApi('getMe', {})).result.username;
    const r = await tgApi('setWebhook', { url: `${PUBLIC_URL}/tg/${HOOK}`, allowed_updates: ['message'] });
    console.log('وب‌هوک:', JSON.stringify(r), '@' + BOT_USERNAME);
  } catch (e) { console.log('خطای راه‌اندازی ربات', e.message); }
}

// ───── HTTP ─────
const INDEX = path.join(__dirname, 'index.html');
function body(req) {
  return new Promise((ok) => {
    let b = '';
    req.on('data', (d) => { b += d; if (b.length > 20000) req.destroy(); });
    req.on('end', () => { try { ok(JSON.parse(b || '{}')); } catch (e) { ok({}); } });
  });
}
const json = (res, code, o) => { res.writeHead(code, { 'Content-Type': 'application/json' }); res.end(JSON.stringify(o)); };

http.createServer(async (req, res) => {
  const url = new URL(req.url, 'http://x');
  if (req.method === 'GET' && (url.pathname === '/' || url.pathname === '/index.html')) {
    res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8', 'Cache-Control': 'no-cache' });
    return res.end(fs.readFileSync(INDEX));
  }
  if (url.pathname === '/health') return res.end('ok');
  if (req.method === 'POST' && url.pathname === '/api/login') {
    const s = login(await body(req));
    if (!s) return json(res, 401, { err: 'ورود نامعتبر' });
    return json(res, 200, { token: s.token, name: s.name, bot: BOT_USERNAME, now: Date.now() });
  }
  if (req.method === 'GET' && url.pathname === '/api/events') {
    const s = sessions.get(url.searchParams.get('t'));
    if (!s) { res.writeHead(401); return res.end(); }
    res.writeHead(200, { 'Content-Type': 'text/event-stream', 'Cache-Control': 'no-cache, no-transform', Connection: 'keep-alive', 'X-Accel-Buffering': 'no' });
    res.write('retry: 1500\n\n');
    if (s.res) try { s.res.end(); } catch (e) {}
    s.res = res; s.last = Date.now();
    req.on('close', () => { if (s.res === res) { s.res = null; s.last = Date.now(); } });
    const r = s.room && rooms.get(s.room);
    if (r) { r.sessions.add(s); send(s, { t: 'state', now: Date.now(), room: view(r, s.uid, Date.now()) }); }
    else pushMenu(s);
    return;
  }
  if (req.method === 'POST' && url.pathname === '/api/act') {
    const d = await body(req);
    const s = sessions.get(d.t);
    if (!s) return json(res, 401, { err: 'نشست منقضی شد' });
    s.last = Date.now();
    try { act(s, d); } catch (e) { console.error(e); }
    return json(res, 200, { ok: 1 });
  }
  if (req.method === 'POST' && HOOK && url.pathname === '/tg/' + HOOK) {
    const u = await body(req);
    res.end('ok');
    onUpdate(u).catch((e) => console.error(e));
    return;
  }
  res.writeHead(404); res.end('not found');
}).listen(PORT, () => { console.log('listening on', PORT); setupBot(); });
