/* Keeps the game's files on the player's device, so coming back costs almost no download and works without a connection. */
const FILES = ["a/commentary.821d27bc03.bin", "a/commentary.bin.9491126d1a.z", "a/commentary_nations.43fe9275fe.bin", "a/commentary_nations.bin.f1c43e35a0.z", "a/crowd.aa621cf61b.webp", "a/heads_hi.08770c3d24.bin", "a/heads_lo.50051579d2.bin", "a/motion.faa7357591.bin", "a/motion.bin.5c614f7746.z", "a/players.c7688cd292.bin", "a/players.bin.911540b3cb.z", "a/stadium.fe024dcf76.bin", "a/turf.038f3d3fd7.webp", "a/turf_lo.26525ed41f.webp", "a/three.3e690ac7d1.js", "a/game.8460f57ac2.js"], CACHE = 'fl90-files', PAGE = 'fl90-page', BASE = new URL('./', self.location).pathname;
self.addEventListener('install', (e) => { self.skipWaiting(); e.waitUntil(caches.open(PAGE).then((c) => c.add(new Request('./', { cache: 'reload' }))).catch(() => {})); });
/* A new version only throws away files that no longer exist. Everything unchanged stays. */
self.addEventListener('activate', (e) => e.waitUntil((async () => { const keep = new Set(FILES.map((f) => new URL(f, self.location).href)), c = await caches.open(CACHE); for (const r of await c.keys()) if (!keep.has(r.url)) await c.delete(r); for (const n of await caches.keys()) if (n.startsWith('fl90-') && n !== CACHE && n !== PAGE) await caches.delete(n); await self.clients.claim(); })()));
const later = (ms) => new Promise((r) => setTimeout(r, ms));
/* Fresh from the network when possible, from the device when it is slow or missing. */
async function fresh(req, key) { const c = await caches.open(PAGE), net = fetch(req).then((r) => { if (r.ok) c.put(key, r.clone()).catch(() => {}); return r; }); net.catch(() => {}); const old = await c.match(key); if (!old) return net; return Promise.race([net.then((r) => (r.ok ? r : old)), later(4000).then(() => old)]).catch(() => old); }
async function stored(req) { const c = await caches.open(CACHE), hit = await c.match(req, { ignoreSearch: true }); if (hit) return hit; const r = await fetch(req); if (r.status === 200) c.put(req, r.clone()).catch(() => {}); return r; }
/* What the page downloaded before this helper was awake is copied from the browser's own store. Nothing is ever downloaded twice for it. */
self.addEventListener('message', (e) => e.waitUntil((async () => { const c = await caches.open(CACHE), own = new Set(FILES.map((f) => new URL(f, self.location).href)); for (const u of e.data || []) if (own.has(u) && !(await c.match(u))) { try { const r = await fetch(u, { cache: 'only-if-cached', mode: 'same-origin' }); if (r.status === 200) await c.put(u, r); } catch (x) { /* it is fetched normally next time */ } } })()));
self.addEventListener('fetch', (e) => {
  const r = e.request, u = new URL(r.url); if (r.method !== 'GET' || u.origin !== self.location.origin || !u.pathname.startsWith(BASE) || r.headers.has('range')) return; const p = u.pathname.slice(BASE.length);
  if (r.mode === 'navigate') { if (p === '' || p === 'index.html') e.respondWith(fresh(r, './')); }
  else if (p.startsWith('a/')) e.respondWith(stored(r)); else if (p === 'assets/music/songs.js') e.respondWith(fresh(r, 'assets/music/songs.js'));
});
