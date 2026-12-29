import * as THREE from './three.3e690ac7d1.js';
/* ============================================================
   1. CORE: maths, seeded RNG, pitch dimensions, event bus
   ============================================================ */
const { PI, sin, cos, abs, min, max, sqrt, hypot, atan2, exp, floor, sign } = Math;
const TAU = PI * 2;
const clamp = (v, a, b) => (v < a ? a : v > b ? b : v);
const sat = (v) => (v < 0 ? 0 : v > 1 ? 1 : v);
const lerp = (a, b, t) => a + (b - a) * t;
const smooth = (a, b, v) => { const t = sat((v - a) / (b - a)); return t * t * (3 - 2 * t); };
const damp = (a, b, k, dt) => a + (b - a) * (1 - exp(-k * dt));
const wrapPi = (a) => { a = (a + PI) % TAU; if (a < 0) a += TAU; return a - PI; };
const dist2 = (ax, az, bx, bz) => hypot(ax - bx, az - bz);
function mulberry(seed) {
  let a = seed >>> 0;
  return () => { a = (a + 0x6d2b79f5) | 0; let t = Math.imul(a ^ (a >>> 15), 1 | a); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
}
const rnd = mulberry((Date.now() ^ 0x5bd1e995) >>> 0);
const rand = (a, b) => a + (b - a) * rnd();
const chance = (p) => rnd() < p;
const pick = (arr) => arr[floor(rnd() * arr.length)];
const gauss = () => { let s = 0; for (let i = 0; i < 6; i++) s += rnd(); return (s - 3) * 1.41; };

/* Coordinates: x runs goal to goal, z runs touchline to touchline (camera side is +z), y is up. Units are metres. */
const PITCHES = {
  11: { n: 11, L: 105, W: 68, gw: 7.32, gh: 2.44, gd: 2.1, gt: 1.0, box: 16.5, boxW: 40.32, six: 5.5, sixW: 18.32, pen: 11, circ: 9.15, k: 1 },
  7: { n: 7, L: 70, W: 47, gw: 5.8, gh: 2.2, gd: 1.8, gt: 0.9, box: 12, boxW: 28, six: 4.2, sixW: 13, pen: 9, circ: 6.5, k: 0.667 },
};
let P = PITCHES[11];

const Bus = {
  map: new Map(),
  on(n, f) { if (!this.map.has(n)) this.map.set(n, []); this.map.get(n).push(f); },
  emit(n, d) { const l = this.map.get(n); if (l) for (const f of l) f(d || {}); },
};
/* ============================================================
   2. NOISE: seeded 2D/3D simplex + FBM (JS) and the GLSL twin
   ============================================================ */
class Simplex {
  constructor(seed = 1) {
    const r = mulberry(seed), p = new Uint8Array(256);
    for (let i = 0; i < 256; i++) p[i] = i;
    for (let i = 255; i > 0; i--) { const j = floor(r() * (i + 1)); const t = p[i]; p[i] = p[j]; p[j] = t; }
    this.perm = new Uint8Array(512); this.pm12 = new Uint8Array(512);
    for (let i = 0; i < 512; i++) { this.perm[i] = p[i & 255]; this.pm12[i] = this.perm[i] % 12; }
  }
  n2(x, y) {
    const F = 0.3660254037844386, G = 0.21132486540518713, g = Simplex.G3, pm = this.perm, p12 = this.pm12;
    const s = (x + y) * F, i = floor(x + s), j = floor(y + s), t = (i + j) * G;
    const x0 = x - i + t, y0 = y - j + t, i1 = x0 > y0 ? 1 : 0, j1 = 1 - i1;
    const x1 = x0 - i1 + G, y1 = y0 - j1 + G, x2 = x0 - 1 + 2 * G, y2 = y0 - 1 + 2 * G;
    const ii = i & 255, jj = j & 255;
    let n = 0, q, gi;
    q = 0.5 - x0 * x0 - y0 * y0; if (q > 0) { gi = p12[ii + pm[jj]] * 3; q *= q; n += q * q * (g[gi] * x0 + g[gi + 1] * y0); }
    q = 0.5 - x1 * x1 - y1 * y1; if (q > 0) { gi = p12[ii + i1 + pm[jj + j1]] * 3; q *= q; n += q * q * (g[gi] * x1 + g[gi + 1] * y1); }
    q = 0.5 - x2 * x2 - y2 * y2; if (q > 0) { gi = p12[ii + 1 + pm[jj + 1]] * 3; q *= q; n += q * q * (g[gi] * x2 + g[gi + 1] * y2); }
    return 70 * n;
  }
  n3(x, y, z) {
    const g = Simplex.G3, pm = this.perm, p12 = this.pm12;
    const s = (x + y + z) / 3, i = floor(x + s), j = floor(y + s), k = floor(z + s), t = (i + j + k) / 6;
    const x0 = x - i + t, y0 = y - j + t, z0 = z - k + t;
    let i1, j1, k1, i2, j2, k2;
    if (x0 >= y0) { if (y0 >= z0) { i1 = 1; j1 = 0; k1 = 0; i2 = 1; j2 = 1; k2 = 0; } else if (x0 >= z0) { i1 = 1; j1 = 0; k1 = 0; i2 = 1; j2 = 0; k2 = 1; } else { i1 = 0; j1 = 0; k1 = 1; i2 = 1; j2 = 0; k2 = 1; } }
    else if (y0 < z0) { i1 = 0; j1 = 0; k1 = 1; i2 = 0; j2 = 1; k2 = 1; } else if (x0 < z0) { i1 = 0; j1 = 1; k1 = 0; i2 = 0; j2 = 1; k2 = 1; } else { i1 = 0; j1 = 1; k1 = 0; i2 = 1; j2 = 1; k2 = 0; }
    const ii = i & 255, jj = j & 255, kk = k & 255;
    let n = 0;
    const add = (dx, dy, dz, gi) => { let q = 0.6 - dx * dx - dy * dy - dz * dz; if (q > 0) { q *= q; gi *= 3; n += q * q * (g[gi] * dx + g[gi + 1] * dy + g[gi + 2] * dz); } };
    add(x0, y0, z0, p12[ii + pm[jj + pm[kk]]]);
    add(x0 - i1 + 1 / 6, y0 - j1 + 1 / 6, z0 - k1 + 1 / 6, p12[ii + i1 + pm[jj + j1 + pm[kk + k1]]]);
    add(x0 - i2 + 1 / 3, y0 - j2 + 1 / 3, z0 - k2 + 1 / 3, p12[ii + i2 + pm[jj + j2 + pm[kk + k2]]]);
    add(x0 - 0.5, y0 - 0.5, z0 - 0.5, p12[ii + 1 + pm[jj + 1 + pm[kk + 1]]]);
    return 32 * n;
  }
  fbm2(x, y, oct = 4, lac = 2.03, gain = 0.5) { let a = 0.5, s = 0, w = 0; for (let i = 0; i < oct; i++) { s += a * this.n2(x, y); w += a; a *= gain; x = x * lac + 17.3; y = y * lac + 9.1; } return s / w; }
  fbm3(x, y, z, oct = 4) { let a = 0.5, s = 0, w = 0; for (let i = 0; i < oct; i++) { s += a * this.n3(x, y, z); w += a; a *= 0.5; x = x * 2.03 + 11.7; y = y * 2.03 + 5.3; z = z * 2.03 + 7.9; } return s / w; }
}
Simplex.G3 = new Float32Array([1, 1, 0, -1, 1, 0, 1, -1, 0, -1, -1, 0, 1, 0, 1, -1, 0, 1, 1, 0, -1, -1, 0, -1, 0, 1, 1, 0, -1, 1, 0, 1, -1, 0, -1, -1]);

const GLSL_NOISE = /* glsl */`
vec3 nzMod(vec3 x){ return x - floor(x * (1.0/289.0)) * 289.0; }
vec4 nzMod(vec4 x){ return x - floor(x * (1.0/289.0)) * 289.0; }
vec4 nzPerm(vec4 x){ return nzMod(((x * 34.0) + 1.0) * x); }
float snoise(vec3 v){
  const vec2 C = vec2(1.0/6.0, 1.0/3.0);
  vec3 i = floor(v + dot(v, C.yyy)), x0 = v - i + dot(i, C.xxx);
  vec3 g = step(x0.yzx, x0.xyz), l = 1.0 - g, i1 = min(g.xyz, l.zxy), i2 = max(g.xyz, l.zxy);
  vec3 x1 = x0 - i1 + C.xxx, x2 = x0 - i2 + C.yyy, x3 = x0 - 0.5;
  i = nzMod(i);
  vec4 p = nzPerm(nzPerm(nzPerm(i.z + vec4(0.0, i1.z, i2.z, 1.0)) + i.y + vec4(0.0, i1.y, i2.y, 1.0)) + i.x + vec4(0.0, i1.x, i2.x, 1.0));
  vec3 ns = 0.142857142857 * vec3(2.0, 0.5, 1.0) - vec3(0.0, 1.0, 0.0);
  vec4 j = p - 49.0 * floor(p * ns.z * ns.z), x_ = floor(j * ns.z), y_ = floor(j - 7.0 * x_);
  vec4 x = x_ * 0.285714285714 - 0.928571428571, y = y_ * 0.285714285714 - 0.928571428571, h = 1.0 - abs(x) - abs(y);
  vec4 b0 = vec4(x.xy, y.xy), b1 = vec4(x.zw, y.zw), s0 = floor(b0) * 2.0 + 1.0, s1 = floor(b1) * 2.0 + 1.0, sh = -step(h, vec4(0.0));
  vec4 a0 = b0.xzyw + s0.xzyw * sh.xxyy, a1 = b1.xzyw + s1.xzyw * sh.zzww;
  vec3 p0 = vec3(a0.xy, h.x), p1 = vec3(a0.zw, h.y), p2 = vec3(a1.xy, h.z), p3 = vec3(a1.zw, h.w);
  vec4 nr = 1.79284291400159 - 0.85373472095314 * vec4(dot(p0,p0), dot(p1,p1), dot(p2,p2), dot(p3,p3));
  p0 *= nr.x; p1 *= nr.y; p2 *= nr.z; p3 *= nr.w;
  vec4 m = max(0.6 - vec4(dot(x0,x0), dot(x1,x1), dot(x2,x2), dot(x3,x3)), 0.0); m = m * m;
  return 42.0 * dot(m * m, vec4(dot(p0,x0), dot(p1,x1), dot(p2,x2), dot(p3,x3)));
}
float fbm3(vec3 p){ float a = 0.5, s = 0.0; for (int i = 0; i < NOISE_OCT; i++) { s += a * snoise(p); p = p * 2.03 + 11.7; a *= 0.5; } return s; }
`;
/* ============================================================
   3. PROCEDURAL TEXTURES (DataTexture + CanvasTexture, no external files)
   ============================================================ */
const NZ = new Simplex(1404), NZ2 = new Simplex(77);
function dataTex(data, w, h, o = {}) {
  const t = new THREE.DataTexture(data, w, h, o.format || THREE.RGBAFormat, o.type || THREE.UnsignedByteType);
  t.wrapS = t.wrapT = o.clamp ? THREE.ClampToEdgeWrapping : THREE.RepeatWrapping; t.magFilter = o.nearest ? THREE.NearestFilter : THREE.LinearFilter;
  t.minFilter = o.nearest ? THREE.NearestFilter : o.mips === false ? THREE.LinearFilter : THREE.LinearMipmapLinearFilter; t.generateMipmaps = o.mips !== false && !o.nearest;
  t.anisotropy = o.aniso || 1; if (o.srgb) t.colorSpace = THREE.SRGBColorSpace; t.needsUpdate = true; return t;
}
function canvasTex(w, h, draw, o = {}) {
  const c = document.createElement('canvas'); c.width = w; c.height = h; draw(c.getContext('2d'), w, h); const t = new THREE.CanvasTexture(c);
  t.wrapS = t.wrapT = o.repeat ? THREE.RepeatWrapping : THREE.ClampToEdgeWrapping; if (o.srgb !== false) t.colorSpace = THREE.SRGBColorSpace; t.anisotropy = o.aniso || 1; if (o.mips === false) { t.generateMipmaps = false; t.minFilter = THREE.LinearFilter; } return t;
}
/* Coarse FBM grid with bilinear lookup: gives large textures organic variation without millions of noise calls. */
function noiseGrid(nz, n, scale, oct) { const g = new Float32Array(n * n); for (let y = 0; y < n; y++) for (let x = 0; x < n; x++) g[y * n + x] = nz.fbm2(x * scale, y * scale, oct); return (u, v) => { u = clamp(u, 0, 0.9999) * (n - 1); v = clamp(v, 0, 0.9999) * (n - 1); const i = floor(u), j = floor(v), f = u - i, h = v - j, a = j * n + i; return (g[a] * (1 - f) + g[a + 1] * f) * (1 - h) + (g[a + n] * (1 - f) + g[a + n + 1] * f) * h; }; }

/* Turf detail. The colour tile is a photographed lawn with its average colour divided out, so the shader still decides how green the grass is.
   Its brightness plus a little FBM becomes a height field, and a Sobel filter turns that into normals: R,G = tangent normal, B = blade height, A = roughness. */
async function loadTurf(S, aniso) {
  const name = S > 512 ? 'turf.webp' : 'turf_lo.webp', im = new Image(); im.decoding = 'async'; im.src = await fileImage(name); await im.decode(); URL.revokeObjectURL(im.src); const c = document.createElement('canvas'); c.width = c.height = S; const g = c.getContext('2d', { willReadFrequently: true }); g.drawImage(im, 0, 0, S, S); const px = g.getImageData(0, 0, S, S).data, H = new Float32Array(S * S), out = new Uint8Array(S * S * 4), m = S - 1, base = noiseGrid(NZ, 64, 0.09, 4);
  for (let y = 0; y < S; y++) for (let x = 0; x < S; x++) { const i = y * S + x, o = i * 4, u = x / S, v = y / S, w = smooth(0, 0.2, min(u, 1 - u)) * smooth(0, 0.2, min(v, 1 - v)); H[i] = (px[o] * 0.3 + px[o + 1] * 0.6 + px[o + 2] * 0.1) / 255 + 0.05 * base(u, v) * w; }
  const at = (x, y) => H[((y & m) * S) + (x & m)], str = 3.4 * S / 1024;
  for (let y = 0; y < S; y++) for (let x = 0; x < S; x++) {
    const gx = at(x + 1, y - 1) + 2 * at(x + 1, y) + at(x + 1, y + 1) - at(x - 1, y - 1) - 2 * at(x - 1, y) - at(x - 1, y + 1), gy = at(x - 1, y + 1) + 2 * at(x, y + 1) + at(x + 1, y + 1) - at(x - 1, y - 1) - 2 * at(x, y - 1) - at(x + 1, y - 1);
    const nx = -gx * str, ny = -gy * str, l = 1 / hypot(nx, ny, 1), i = y * S + x, o = i * 4; out[o] = (nx * l * 0.5 + 0.5) * 255; out[o + 1] = (ny * l * 0.5 + 0.5) * 255; out[o + 2] = clamp(H[i], 0, 1) * 255; out[o + 3] = clamp(1.02 - H[i] * 0.62, 0, 1) * 255;
  }
  const col = new THREE.DataTexture(new Uint8Array(px.buffer.slice(0)), S, S, THREE.RGBAFormat); col.colorSpace = THREE.SRGBColorSpace; col.wrapS = col.wrapT = THREE.RepeatWrapping; col.magFilter = THREE.LinearFilter; col.minFilter = THREE.LinearMipmapLinearFilter; col.generateMipmaps = true; col.anisotropy = aniso; col.needsUpdate = true; return { det: dataTex(out, S, S, { aniso }), col };
}
/* Distance (metres) to the centre of the nearest chalk line. A distance field stays razor sharp at any zoom. */
function lineDist(x, z) {
  const ax = abs(x), az = abs(z), hl = P.L / 2 - 0.06, hw = P.W / 2 - 0.06, seg = (px, pz, x0, z0, x1, z1) => { const dx = x1 - x0, dz = z1 - z0, t = sat(((px - x0) * dx + (pz - z0) * dz) / (dx * dx + dz * dz)); return hypot(px - x0 - dx * t, pz - z0 - dz * t); };
  let d = min(seg(ax, az, 0, hw, hl, hw), seg(ax, az, hl, 0, hl, hw), seg(ax, az, 0, 0, 0, hw)); const r = hypot(x, z); d = min(d, abs(r - P.circ + 0.06), max(0, r - 0.08));
  const bw = P.boxW / 2 - 0.06, bx = P.L / 2 - P.box + 0.06, sw = P.sixW / 2 - 0.06, sx = P.L / 2 - P.six + 0.06, px = P.L / 2 - P.pen;
  d = min(d, seg(ax, az, bx, bw, hl, bw), seg(ax, az, bx, 0, bx, bw), seg(ax, az, sx, sw, hl, sw), seg(ax, az, sx, 0, sx, sw)); const rp = hypot(ax - px, z); d = min(d, max(0, rp - 0.06)); if (ax < bx) d = min(d, abs(rp - P.circ + 0.06));
  if (ax < hl && az < hw) d = min(d, abs(hypot(ax - hl, az - hw) - 0.94)); return d;
}
/* Pitch macro map. R = chalk distance field, G = mud and wear, B = mowing stripes, A = tone and wetness. */
function makePitchMacro(w, aniso) {
  const sx = P.L + 18, sz = P.W + 18, h = Math.round(w * sz / sx / 4) * 4, out = new Uint8Array(w * h * 4), tone = noiseGrid(NZ, 96, 0.075, 5), mud = noiseGrid(NZ2, 160, 0.16, 4), bands = P.n === 7 ? 14 : 18, half = w / 2, hh = h / 2;
  const D = new Float32Array(half * hh); for (let j = 0; j < hh; j++) for (let i = 0; i < half; i++) D[j * half + i] = lineDist((i + 0.5) / w * sx, (j + 0.5) / h * sz);  // one quadrant, mirrored
  for (let j = 0; j < h; j++) for (let i = 0; i < w; i++) {
    const x = ((i + 0.5) / w - 0.5) * sx, z = ((j + 0.5) / h - 0.5) * sz, qi = i < half ? half - 1 - i : i - half, qj = j < hh ? hh - 1 - j : j - hh, u = i / w, v = j / h, o = (j * w + i) * 4, ax = abs(x), n1 = mud(u, v), t = tone(u, v);
    const g = (cx, cz, rx, rz) => exp(-(((ax - cx) / rx) ** 2 + ((z - cz) / rz) ** 2)); let m = 0.62 * g(P.L / 2 - 0.8, 0, 1.5, P.gw * 0.4) + 0.2 * g(P.L / 2 - P.six, 0, 2.4, 2.6) + 0.42 * g(P.L / 2 - P.pen, 0, 0.6, 0.5) + 0.26 * exp(-(x * x + z * z) / 1.6) + 0.3 * exp(-(((abs(z) - P.W / 2 - 1.1) / 0.5) ** 2)) * (ax < P.L / 2 ? 1 : 0) + 0.12 * sat(1 - abs(z) / (P.W * 0.3)) * sat(1.3 - ax / (P.L / 2));
    m = sat((m * 1.15 + n1 * 0.4 - 0.3) * 1.3) * (0.7 + 0.3 * n1);
    const s = ((x + P.L / 2) / P.L * bands), f = s - floor(s), st = (floor(s) & 1 ? 1 : -1) * smooth(0, 0.035, min(f, 1 - f)) * (abs(x) < P.L / 2 && abs(z) < P.W / 2 + 3 ? 1 : 0), cs = ((z + P.W / 2) / P.W * 10), cf = cs - floor(cs), cr = (floor(cs) & 1 ? 1 : -1) * smooth(0, 0.05, min(cf, 1 - cf)) * 0.16;
    out[o] = min(255, D[qj * half + qi] / 0.5 * 255); out[o + 1] = m * 255; out[o + 2] = clamp(0.5 + 0.42 * st + cr * 0.42, 0, 1) * 255; out[o + 3] = clamp(0.5 + t * 0.62, 0, 1) * 255;
  }
  const tx = dataTex(out, w, h, { clamp: true, aniso }); tx.userData = { sx, sz }; return tx;
}
/* Floating-point equirectangular night sky with four floodlight hotspots, roof strip lights and lit stands. */
function makeSkyHDR(w = 256) {
  const h = w / 2, d = new Uint16Array(w * h * 4), hf = THREE.DataUtils.toHalfFloat, L = []; for (const sx of [-1, 1]) for (const sz of [-1, 1]) { const v = new THREE.Vector3(sx * 84, 45, sz * 68).normalize(); L.push(v); }
  const v = new THREE.Vector3(); for (let j = 0; j < h; j++) for (let i = 0; i < w; i++) {
    const ph = (i + 0.5) / w * TAU - PI, th = (0.5 - (j + 0.5) / h) * PI; v.set(cos(th) * cos(ph), sin(th), cos(th) * sin(ph)); const e = v.y, n = NZ.fbm3(v.x * 2.2, v.y * 4, v.z * 2.2, 4); let r, g, b;
    if (e > 0) { const k = exp(-e * 5); r = 0.014 + 0.11 * k; g = 0.02 + 0.105 * k; b = 0.05 + 0.15 * k; const c = sat(n * 0.9 + 0.15) * exp(-e * 1.7) * 0.09; r += c * 1.1; g += c; b += c * 1.1; const el = Math.asin(e), az = atan2(v.z, v.x);
      if (el < 0.32) { const s = 0.5 + 0.5 * sin(az * 140) * sin(el * 170), q = (0.17 + 0.13 * s) * smooth(0.33, 0.2, el); r += q * 1.05; g += q; b += q * 1.05; } if (el > 0.345 && el < 0.385) { const s = smooth(0.55, 0.9, 0.5 + 0.5 * sin(az * 34)); r += 9 * s; g += 9.4 * s; b += 10.5 * s; }
      for (const l of L) { const a = Math.acos(clamp(v.dot(l), -1, 1)), c1 = exp(-((a / 0.052) ** 2)) * 150 + exp(-a / 0.085) * 1.5; r += c1; g += c1 * 1.02; b += c1 * 1.1; } }
    else { const k = exp(e * 3); r = 0.05 + 0.05 * k; g = 0.13 + 0.07 * k; b = 0.035 + 0.05 * k; }
    const o = (j * w + i) * 4; d[o] = hf(min(r, 6e4)); d[o + 1] = hf(min(g, 6e4)); d[o + 2] = hf(min(b, 6e4)); d[o + 3] = hf(1);
  }
  const t = new THREE.DataTexture(d, w, h, THREE.RGBAFormat, THREE.HalfFloatType); t.mapping = THREE.EquirectangularReflectionMapping; t.magFilter = t.minFilter = THREE.LinearFilter; t.flipY = false; t.needsUpdate = true; return t;
}

/* ---- Canvas art: crests, shirts, crowd, LED boards, nets ---- */
/* Crests: an outline, a two-colour field, a symbol on a contrasting disc, and the club code on a ribbon. */
const OUTL = [
  (g) => { g.moveTo(-42, -45); g.quadraticCurveTo(0, -58, 42, -45); g.lineTo(42, 4); g.quadraticCurveTo(40, 38, 0, 54); g.quadraticCurveTo(-40, 38, -42, 4); },
  (g) => { g.arc(0, 0, 50, 0, TAU); }, (g) => { g.moveTo(0, -54); g.lineTo(44, -34); g.lineTo(39, 24); g.lineTo(0, 54); g.lineTo(-39, 24); g.lineTo(-44, -34); },
  (g) => { g.moveTo(-42, -40); g.quadraticCurveTo(-20, -36, 0, -54); g.quadraticCurveTo(20, -36, 42, -40); g.quadraticCurveTo(46, 26, 0, 54); g.quadraticCurveTo(-46, 26, -42, -40); },
  (g) => { g.moveTo(-40, -50); g.lineTo(40, -50); g.lineTo(44, -38); g.lineTo(44, 10); g.quadraticCurveTo(42, 40, 0, 54); g.quadraticCurveTo(-42, 40, -44, 10); g.lineTo(-44, -38); },
  (g) => { for (let k = 0; k < 6; k++) { const a = k * PI / 3 - PI / 2; g.lineTo(cos(a) * 52, sin(a) * 52); } },
];
const FIELD = [(g) => g.fillRect(-60, 6, 120, 60), (g) => { for (let k = -2; k < 3; k++) g.fillRect(k * 22 - 5.5, -60, 11, 120); }, (g) => { g.beginPath(); g.moveTo(-64, 40); g.lineTo(-64, 66); g.lineTo(64, -40); g.lineTo(64, -66); g.fill(); }, (g) => g.fillRect(0, -60, 60, 120), (g) => { g.beginPath(); g.moveTo(-60, -60); g.lineTo(0, -4); g.lineTo(60, -60); g.fill(); }, (g) => { g.fillRect(-60, -8, 120, 16); g.fillRect(-8, -60, 16, 120); }, (g) => { for (let k = -2; k < 3; k++) g.fillRect(-60, k * 24 - 6, 120, 12); }, (g) => { g.fillRect(-60, -60, 60, 60); g.fillRect(0, 0, 60, 60); }];
const petals = (g, n, r, w, l) => { for (let k = 0; k < n; k++) { g.save(); g.rotate(k * TAU / n); g.beginPath(); g.ellipse(0, -r, w, l, 0, 0, TAU); g.fill(); g.restore(); } }, poly = (g, p) => { g.beginPath(); p.forEach(([x, y]) => g.lineTo(x, y)); g.closePath(); g.fill(); }, dot = (g, x, y, r) => { g.beginPath(); g.arc(x, y, r, 0, TAU); g.fill(); }, line = (g, p, w) => { g.lineWidth = w; g.beginPath(); p.forEach(([x, y], k) => (k ? g.lineTo(x, y) : g.moveTo(x, y))); g.stroke(); };
const SYMB = {                                               // each fits a circle of radius 20
  star: (g) => poly(g, Array.from({ length: 10 }, (_, k) => { const a = k * PI / 5 - PI / 2, r = k % 2 ? 8 : 20; return [cos(a) * r, sin(a) * r]; })),
  anchor: (g) => { line(g, [[0, -12], [0, 17]], 4.5); line(g, [[-8, -6], [8, -6]], 4); g.lineWidth = 3.5; g.beginPath(); g.arc(0, -15.5, 3.8, 0, TAU); g.stroke(); g.lineWidth = 4.5; g.beginPath(); g.arc(0, 3, 14.5, 0.12 * PI, 0.88 * PI); g.stroke(); poly(g, [[-19, 9], [-9, 8], [-15, 0]]); poly(g, [[19, 9], [9, 8], [15, 0]]); },
  crown: (g) => { poly(g, [[-18, 10], [-20, -10], [-9, 0], [0, -17], [9, 0], [20, -10], [18, 10]]); g.fillRect(-18, 12, 36, 5); dot(g, -20, -12, 3); dot(g, 0, -18, 3); dot(g, 20, -12, 3); },
  ball: (g, c) => { dot(g, 0, 0, 19); g.fillStyle = c; poly(g, Array.from({ length: 5 }, (_, k) => { const a = k * TAU / 5 - PI / 2; return [cos(a) * 7.5, sin(a) * 7.5]; })); g.strokeStyle = c; for (let k = 0; k < 5; k++) { const a = k * TAU / 5 - PI / 2; line(g, [[cos(a) * 7, sin(a) * 7], [cos(a) * 19, sin(a) * 19]], 3); } },
  hammer: (g) => { for (const q of [-1, 1]) { g.save(); g.rotate(q * PI / 4); g.fillRect(-2.6, -10, 5.2, 29); g.fillRect(-9.5, -18, 19, 10); g.restore(); } },
  ship: (g) => { poly(g, [[-19, 7], [19, 7], [12, 17], [-12, 17]]); g.fillRect(-1.6, -19, 3.2, 26); poly(g, [[3, -17], [17, 3], [3, 3]]); poly(g, [[-3, -11], [-15, 3], [-3, 3]]); },
  flower: (g, c) => { petals(g, 5, 11, 7, 9.5); g.fillStyle = c; dot(g, 0, 0, 5); }, sun: (g) => { dot(g, 0, 0, 9); for (let k = 0; k < 12; k++) { g.save(); g.rotate(k * TAU / 12); poly(g, [[-2.6, -11.5], [2.6, -11.5], [0, -20]]); g.restore(); } },
  castle: (g, c) => { g.fillRect(-17, -6, 34, 24); for (const x of [-17, -5, 7]) g.fillRect(x, -16, 10, 12); g.fillStyle = c; g.beginPath(); g.arc(0, 9, 5.5, PI, 0); g.lineTo(5.5, 18); g.lineTo(-5.5, 18); g.fill(); },
  bird: (g) => { g.beginPath(); g.moveTo(-21, -12); g.quadraticCurveTo(-8, -12, -1, -1); g.quadraticCurveTo(5, -15, 21, -17); g.quadraticCurveTo(16, 0, 5, 6); g.lineTo(9, 18); g.lineTo(0, 11); g.lineTo(-9, 18); g.lineTo(-4, 6); g.quadraticCurveTo(-15, 2, -21, -12); g.fill(); },
  key: (g, c) => { dot(g, 0, -10, 9); g.fillRect(-2.6, -6, 5.2, 25); g.fillRect(0, 8, 10, 4.5); g.fillRect(0, 14.5, 8, 4.5); g.fillStyle = c; dot(g, 0, -10, 4); }, tree: (g) => { poly(g, [[0, -20], [10, -7], [-10, -7]]); poly(g, [[0, -13], [14, 3], [-14, 3]]); poly(g, [[0, -4], [18, 13], [-18, 13]]); g.fillRect(-2.6, 12, 5.2, 7); },
  moon: (g, c) => { dot(g, -2, 0, 18); g.fillStyle = c; dot(g, 7, -4, 15); }, wave: (g) => { for (const y of [-10, 2, 14]) { g.lineWidth = 5; g.beginPath(); g.moveTo(-20, y); g.bezierCurveTo(-13, y - 10, -7, y + 8, 0, y); g.bezierCurveTo(7, y - 8, 13, y + 10, 20, y); g.stroke(); } },
  cross: (g) => { g.fillRect(-5, -19, 10, 38); g.fillRect(-19, -5, 38, 10); }, fish: (g, c) => { g.beginPath(); g.ellipse(-3, 0, 14, 8.5, 0, 0, TAU); g.fill(); poly(g, [[8, 0], [20, -10], [20, 10]]); g.fillStyle = c; dot(g, -10, -2, 2.2); },
  wheel: (g) => { g.lineWidth = 4.5; g.beginPath(); g.arc(0, 0, 16.5, 0, TAU); g.stroke(); dot(g, 0, 0, 5); for (let k = 0; k < 4; k++) { const a = k * PI / 4; line(g, [[cos(a) * 16, sin(a) * 16], [-cos(a) * 16, -sin(a) * 16]], 3); } }, bolt: (g) => poly(g, [[4, -20], [-12, 4], [-1, 4], [-5, 20], [12, -5], [1, -5]]),
  mountain: (g, c) => { poly(g, [[-20, 16], [-5, -16], [4, 1], [9, -7], [20, 16]]); g.fillStyle = c; poly(g, [[-5, -16], [-9.5, -6], [-5, -9], [0, -6]]); }, bell: (g) => { g.beginPath(); g.moveTo(-15, 10); g.quadraticCurveTo(-9, 5, -9, -5); g.quadraticCurveTo(-8, -17, 0, -17); g.quadraticCurveTo(8, -17, 9, -5); g.quadraticCurveTo(9, 5, 15, 10); g.fill(); dot(g, 0, 14, 4); },
  gem: (g, c) => { poly(g, [[-11, -14], [11, -14], [19, -4], [0, 18], [-19, -4]]); g.strokeStyle = c; line(g, [[-19, -4], [19, -4]], 2); line(g, [[-11, -14], [-6, -4], [0, 18], [6, -4], [11, -14]], 2); }, flame: (g, c) => { g.beginPath(); g.moveTo(1, -21); g.bezierCurveTo(4, -9, 17, -4, 13, 9); g.bezierCurveTo(10, 20, -10, 20, -13, 9); g.bezierCurveTo(-15, 0, -8, -4, -7, -11); g.bezierCurveTo(-3, -8, 1, -12, 1, -21); g.fill(); g.fillStyle = c; g.beginPath(); g.ellipse(0, 10, 5, 7, 0, 0, TAU); g.fill(); },
};
function drawCrest(g, x, y, s, club) {
  if (club.nat) { drawFlag(g, x, y, s, club.tag); return; } const k = club.home, [o, f, sy] = club.crest, a = k.a, b = hexDist(a, k.b) < 90 ? '#14161c' : k.b, lt = hexLum(a) > 0.55, rim = lt && hexLum(b) > 0.55 ? '#1a2238' : '#f6f2e4', path = () => { g.beginPath(); OUTL[o](g); g.closePath(); }; g.save(); g.translate(x, y); g.scale(s / 108, s / 108); g.lineJoin = g.lineCap = 'round';
  path(); g.fillStyle = rim; g.fill(); g.save(); g.scale(0.9, 0.9); path(); g.fillStyle = a; g.fill(); g.clip(); g.fillStyle = b; FIELD[f](g); g.fillStyle = 'rgba(0,0,0,.16)'; g.fillRect(0, -60, 60, 120); g.restore();
  const disc = lt ? '#f7f5ee' : hexLum(a) < 0.12 ? '#f4f4f0' : a, ink = disc === a ? '#ffffff' : hexLum(b) < 0.5 ? b : hexLum(a) < 0.5 ? a : '#1a2238'; g.fillStyle = rim; dot(g, 0, -9, 27.5); g.fillStyle = disc; dot(g, 0, -9, 25); g.save(); g.translate(0, -9); g.fillStyle = g.strokeStyle = ink; (SYMB[sy] || SYMB.star)(g, disc); g.restore();
  g.fillStyle = rim; g.beginPath(); g.moveTo(-41, 21); g.quadraticCurveTo(0, 30, 41, 21); g.lineTo(37, 42); g.quadraticCurveTo(0, 51, -37, 42); g.closePath(); g.fill(); g.fillStyle = rim === '#1a2238' ? '#ffffff' : '#141a2c'; g.font = '900 20px "Arial Narrow",Arial,sans-serif'; g.textAlign = 'center'; g.textBaseline = 'middle'; g.fillText(club.code, 0, 37); g.restore();
}
const crestCache = new Map();
const crestURL = (club, s = 128) => { const k = club.code + s; if (!crestCache.has(k)) { const c = document.createElement('canvas'); c.width = c.height = s; drawCrest(c.getContext('2d'), s / 2, s / 2, s * 0.92, club); crestCache.set(k, c.toDataURL()); } return crestCache.get(k); };

/* Shirt atlas: one cell per player with name and number, plus one chest cell per team (crest + sponsor). */
const SA = { cols: 6, rows: 5, front: [22, 23, 24] };
function drawFront(g, T, n, c) {                            // crest and sponsor on the chest
  const x = (n % SA.cols) * c, y = floor(n / SA.cols) * c; g.clearRect(x, y, c, c); g.textAlign = 'center'; g.textBaseline = 'middle'; g.lineJoin = 'round'; drawCrest(g, x + c * 0.74, y + c * 0.2, c * 0.27, T.club); const nu = T.kit.nu; g.fillStyle = nu; let f = c * 0.17; g.font = `italic 900 ${f}px "Arial Narrow",Arial,sans-serif`; const w = g.measureText(T.club.sp).width; if (w > c * 0.74) { f *= c * 0.74 / w; g.font = `italic 900 ${f}px "Arial Narrow",Arial,sans-serif`; } g.fillText(T.club.sp, x + c / 2, y + c * 0.56); g.beginPath(); g.moveTo(x + c * 0.16, y + c * 0.17); g.quadraticCurveTo(x + c * 0.27, y + c * 0.27, x + c * 0.38, y + c * 0.12); g.lineWidth = c * 0.025; g.strokeStyle = nu; g.stroke();
}
function drawShirt(g, p, cell) {
  const c = cell, x = (p.cell % SA.cols) * c, y = floor(p.cell / SA.cols) * c; g.clearRect(x, y, c, c); g.textAlign = 'center'; g.textBaseline = 'middle'; g.lineJoin = 'round'; const nu = p.gk ? '#14161a' : p.T.kit.nu, dk = hexLum(nu) > 0.5 ? 'rgba(0,0,0,.55)' : 'rgba(255,255,255,.55)'; g.fillStyle = nu; g.strokeStyle = dk; let f = c * 0.15; g.font = `800 ${f}px "Arial Narrow","Helvetica Neue",Arial,sans-serif`; const nm = (p.info.sn ? `${p.name} ${p.info.first}` : p.name).toUpperCase(), tw = g.measureText(nm).width; if (tw > c * 0.8) { f *= c * 0.8 / tw; g.font = `800 ${f}px "Arial Narrow","Helvetica Neue",Arial,sans-serif`; } g.fillText(nm, x + c / 2, y + c * 0.13); g.font = `900 ${c * 0.74}px "Arial Narrow","Helvetica Neue",Impact,Arial,sans-serif`; g.lineWidth = c * 0.028; g.strokeText(p.num, x + c / 2, y + c * 0.61); g.fillText(p.num, x + c / 2, y + c * 0.61);
}
function makeShirtAtlas(cell, aniso) {
  return canvasTex(SA.cols * cell, SA.rows * cell, (g) => {
    const at = (i) => [(i % SA.cols) * cell, floor(i / SA.cols) * cell], c = cell; g.textAlign = 'center'; g.textBaseline = 'middle'; g.lineJoin = 'round';
    for (const p of M.players) drawShirt(g, p, c);
    for (const T of M.teams) drawFront(g, T, SA.front[T.id], c);
    { const [x, y] = at(SA.front[2]); g.fillStyle = '#fff'; g.font = `900 ${c * 0.12}px Arial`; g.fillText('REF', x + c * 0.74, y + c * 0.2); }
  }, { aniso });
}
const ADS = [['NORTHLINE AIR', '#0a2f6b', '#ffffff'], ['VOLTAIC', '#111111', '#e8ff2a'], ['KOMOREBI MOBILE', '#d51f5a', '#ffffff'], ['FJORDNET 6G', '#00836b', '#eafff8'], ['HARBOR+ BANK', '#ffffff', '#12306f'], ['IRONBREW TEA', '#b34700', '#fff3d6'], ['ORIENTE HOTELS', '#1a1430', '#f1c768'], ['TROPIX', '#0b8f3a', '#ffe23d'], ['PLAY FAIR', '#101820', '#7fe3ff'], ['FLOODLIGHT 90', '#0b1020', '#ffffff']];
function makeLED(aniso) {
  return canvasTex(2048, 192, (g) => {                       // row 0 adverts, row 1 home goal, row 2 away goal
    g.fillStyle = '#05070c'; g.fillRect(0, 0, 2048, 192); let x = 0; g.textBaseline = 'middle'; g.textAlign = 'center'; const W = 2048 / 10;
    ADS.forEach(([t, bg, fg]) => { g.fillStyle = bg; g.fillRect(x, 0, W, 64); g.fillStyle = fg; g.globalAlpha = 0.16; g.beginPath(); g.moveTo(x + W * 0.7, 0); g.lineTo(x + W * 0.86, 0); g.lineTo(x + W * 0.66, 64); g.lineTo(x + W * 0.5, 64); g.fill(); g.globalAlpha = 1; let f = 34; g.font = `italic 900 ${f}px "Arial Narrow",Arial`; const w = g.measureText(t).width; if (w > W * 0.86) f *= W * 0.86 / w; g.font = `italic 900 ${f}px "Arial Narrow",Arial`; g.fillText(t, x + W / 2, 34); x += W; });
    M.teams.forEach((T, i) => { const y = 64 * (i + 1); g.fillStyle = T.kit.a; g.fillRect(0, y, 2048, 64); g.fillStyle = hexLum(T.kit.a) > 0.6 ? '#101216' : '#ffffff'; g.font = 'italic 900 54px "Arial Narrow",Arial'; for (let q = 0; q < 8; q++) g.fillText(q % 2 ? T.club.name.toUpperCase().split(' ')[0] : 'GOAL!', 128 + q * 256, y + 35, 236); });
  }, { repeat: true, aniso });
}
const makeNetTex = (aniso) => canvasTex(128, 128, (g) => { g.clearRect(0, 0, 128, 128); g.strokeStyle = '#fff'; g.lineWidth = 9; g.lineCap = 'square'; g.strokeRect(0, 0, 128, 128); g.fillStyle = '#fff'; for (const [x, y] of [[0, 0], [128, 0], [0, 128], [128, 128]]) { g.beginPath(); g.arc(x, y, 9, 0, TAU); g.fill(); } }, { repeat: true, aniso });
const makeGlow = () => canvasTex(64, 64, (g) => { const r = g.createRadialGradient(32, 32, 0, 32, 32, 32); r.addColorStop(0, 'rgba(255,255,255,1)'); r.addColorStop(0.18, 'rgba(225,238,255,.62)'); r.addColorStop(0.5, 'rgba(170,205,255,.14)'); r.addColorStop(1, 'rgba(150,190,255,0)'); g.fillStyle = r; g.fillRect(0, 0, 64, 64); }, {});
/* ============================================================
   3b. FLAGS, drawn in code
   ============================================================ */
const FLAG = (() => {
  const box = (g, x, y, w, h, c) => { g.fillStyle = c; g.fillRect(x, y, w, h); }, disc = (g, x, y, r, c) => { g.fillStyle = c; g.beginPath(); g.arc(x, y, r, 0, TAU); g.fill(); }, poly = (g, p, c) => { g.fillStyle = c; g.beginPath(); p.forEach(([x, y], i) => (i ? g.lineTo(x, y) : g.moveTo(x, y))); g.closePath(); g.fill(); };
  const H = (c, k) => (g, w, h) => { const s = (k || c.map(() => 1)).reduce((a, b) => a + b, 0); let y = 0; c.forEach((q, i) => { const d = h * (k ? k[i] : 1) / s; box(g, 0, y, w, d + 0.6, q); y += d; }); }, V = (c, k) => (g, w, h) => { const s = (k || c.map(() => 1)).reduce((a, b) => a + b, 0); let x = 0; c.forEach((q, i) => { const d = w * (k ? k[i] : 1) / s; box(g, x, 0, d + 0.6, h, q); x += d; }); };
  const star = (g, x, y, r, c, n = 5, inn = 0.382, rot = -PI / 2) => { const p = []; for (let i = 0; i < n * 2; i++) { const a = rot + i * PI / n, q = i % 2 ? r * inn : r; p.push([x + cos(a) * q, y + sin(a) * q]); } poly(g, p, c); };
  const nord = (bg, c1, k1, c2, k2) => (g, w, h) => { box(g, 0, 0, w, h, bg); const x = w * 0.36, y = h / 2; for (const [c, k] of [[c1, k1], [c2, k2]]) if (c) { const t = h * k; box(g, x - t / 2, 0, t, h, c); box(g, 0, y - t / 2, w, t, c); } }, moon = (g, x, y, r, c, bg, off = 0.25, k = 0.8) => { disc(g, x, y, r, c); disc(g, x + r * off, y, r * k, bg); };
  const shield = (g, x, y, s, c, edge) => { g.fillStyle = c; g.strokeStyle = edge; g.lineWidth = s * 0.12; g.beginPath(); g.moveTo(x - s * 0.42, y - s * 0.5); g.lineTo(x + s * 0.42, y - s * 0.5); g.lineTo(x + s * 0.42, y + s * 0.1); g.quadraticCurveTo(x + s * 0.36, y + s * 0.45, x, y + s * 0.6); g.quadraticCurveTo(x - s * 0.36, y + s * 0.45, x - s * 0.42, y + s * 0.1); g.closePath(); g.fill(); g.stroke(); };
  const sun = (g, x, y, r, c, n = 16) => { for (let i = 0; i < n; i++) { const a = i * TAU / n; poly(g, [[x + cos(a - 0.09) * r, y + sin(a - 0.09) * r], [x + cos(a) * r * 1.9, y + sin(a) * r * 1.9], [x + cos(a + 0.09) * r, y + sin(a + 0.09) * r]], c); } disc(g, x, y, r, c); };
  const eagle = (g, x, y, s, c) => { poly(g, [[x, y - s * 0.62], [x + s * 0.12, y - s * 0.42], [x + s * 0.5, y - s * 0.4], [x + s * 0.42, y + s * 0.3], [x + s * 0.16, y + s * 0.12], [x + s * 0.2, y + s * 0.6], [x - s * 0.2, y + s * 0.6], [x - s * 0.16, y + s * 0.12], [x - s * 0.42, y + s * 0.3], [x - s * 0.5, y - s * 0.4], [x - s * 0.12, y - s * 0.42]], c); };
  const jack = (g, w, h) => { box(g, 0, 0, w, h, '#012169'); g.save(); g.beginPath(); g.rect(0, 0, w, h); g.clip(); for (const [c, k] of [['#ffffff', 0.2], ['#c8102e', 0.075]]) { g.strokeStyle = c; g.lineWidth = h * k; g.beginPath(); g.moveTo(0, 0); g.lineTo(w, h); g.moveTo(w, 0); g.lineTo(0, h); g.stroke(); } for (const [c, k] of [['#ffffff', 0.33], ['#c8102e', 0.2]]) { box(g, w / 2 - h * k / 2, 0, h * k, h, c); box(g, 0, h / 2 - h * k / 2, w, h * k, c); } g.restore(); };
  const script = (g, t, x, y, px, c) => { g.fillStyle = c; g.font = `700 ${px}px "Geeza Pro","Noto Naskh Arabic","Segoe UI","Tahoma",sans-serif`; g.textAlign = 'center'; g.textBaseline = 'middle'; g.fillText(t, x, y); };
  const leaf = [[0, -1], [0.17, -0.68], [0.36, -0.78], [0.27, -0.3], [0.5, -0.54], [0.56, -0.4], [0.86, -0.46], [0.75, -0.14], [0.88, -0.06], [0.42, 0.32], [0.48, 0.5], [0.05, 0.43], [0.08, 0.95], [-0.08, 0.95], [-0.05, 0.43], [-0.48, 0.5], [-0.42, 0.32], [-0.88, -0.06], [-0.75, -0.14], [-0.86, -0.46], [-0.56, -0.4], [-0.5, -0.54], [-0.27, -0.3], [-0.36, -0.78], [-0.17, -0.68]];
  const F = {
    ARG: (g, w, h) => { H(['#74acdf', '#ffffff', '#74acdf'])(g, w, h); sun(g, w / 2, h / 2, h * 0.075, '#e9a91c'); }, FRA: V(['#0055a4', '#ffffff', '#ef4135']), GER: H(['#111111', '#dd0000', '#ffce00']), NED: H(['#ae1c28', '#ffffff', '#21468b']), ITA: V(['#009246', '#ffffff', '#ce2b37']), BEL: V(['#111111', '#fae042', '#ed2939']), AUT: H(['#ed2939', '#ffffff', '#ed2939']), POL: H(['#ffffff', '#dc143c']), CIV: V(['#f77f00', '#ffffff', '#009e60']), NGA: V(['#008751', '#ffffff', '#008751']), IRL: V(['#169b62', '#ffffff', '#ff883e']), UKR: H(['#0057b7', '#ffd700']), COL: H(['#fcd116', '#003893', '#ce1126'], [2, 1, 1]),
    ESP: (g, w, h) => { H(['#aa151b', '#f1bf00', '#aa151b'], [1, 2, 1])(g, w, h); shield(g, w * 0.32, h * 0.5, h * 0.28, '#c8202e', '#8a5a12'); box(g, w * 0.315, h * 0.38, h * 0.02, h * 0.24, '#f1d06a'); }, ENG: (g, w, h) => { box(g, 0, 0, w, h, '#ffffff'); box(g, w / 2 - h * 0.1, 0, h * 0.2, h, '#ce1124'); box(g, 0, h * 0.4, w, h * 0.2, '#ce1124'); },
    BRA: (g, w, h) => { box(g, 0, 0, w, h, '#009739'); poly(g, [[w * 0.09, h / 2], [w / 2, h * 0.11], [w * 0.91, h / 2], [w / 2, h * 0.89]], '#fedd00'); disc(g, w / 2, h / 2, h * 0.245, '#012169'); g.save(); g.beginPath(); g.arc(w / 2, h / 2, h * 0.245, 0, TAU); g.clip(); g.strokeStyle = '#ffffff'; g.lineWidth = h * 0.045; g.beginPath(); g.arc(w * 0.42, h * 0.98, h * 0.56, 0, TAU); g.stroke(); g.restore(); for (const [x, y] of [[-0.1, 0.09], [0.02, 0.14], [0.11, 0.06], [-0.03, 0.05], [0.07, 0.17], [0.03, -0.11]]) disc(g, w / 2 + x * h, h / 2 + y * h, h * 0.012, '#ffffff'); },
    POR: (g, w, h) => { V(['#046a38', '#da291c'], [2, 3])(g, w, h); g.strokeStyle = '#ffe900'; g.lineWidth = h * 0.045; g.beginPath(); g.arc(w * 0.4, h / 2, h * 0.2, 0, TAU); g.stroke(); shield(g, w * 0.4, h * 0.49, h * 0.27, '#ffffff', '#da291c'); box(g, w * 0.4 - h * 0.02, h * 0.42, h * 0.04, h * 0.14, '#1a3f8f'); },
    CRO: (g, w, h) => { H(['#e8112d', '#ffffff', '#171796'])(g, w, h); const s = h * 0.09, x = w / 2 - s * 2.5, y = h * 0.27; for (let i = 0; i < 25; i++) box(g, x + (i % 5) * s, y + floor(i / 5) * s, s + 0.4, s + 0.4, i % 2 ? '#ffffff' : '#e8112d'); g.strokeStyle = '#8f1020'; g.lineWidth = h * 0.014; g.strokeRect(x, y, s * 5, s * 5); }, MAR: (g, w, h) => { box(g, 0, 0, w, h, '#c1272d'); g.strokeStyle = '#006233'; g.lineWidth = h * 0.05; g.lineJoin = 'miter'; g.beginPath(); for (let i = 0; i < 6; i++) { const a = -PI / 2 + i * 4 * PI / 5; g[i ? 'lineTo' : 'moveTo'](w / 2 + cos(a) * h * 0.27, h * 0.52 + sin(a) * h * 0.27); } g.closePath(); g.stroke(); },
    URU: (g, w, h) => { for (let i = 0; i < 9; i++) box(g, 0, i * h / 9, w, h / 9 + 0.5, i % 2 ? '#0038a8' : '#ffffff'); box(g, 0, 0, w * 0.37, h * 5 / 9, '#ffffff'); sun(g, w * 0.185, h * 0.28, h * 0.095, '#e9a91c', 12); }, SUI: (g, w, h) => { box(g, 0, 0, w, h, '#da291c'); box(g, w / 2 - h * 0.09, h * 0.2, h * 0.18, h * 0.6, '#ffffff'); box(g, w / 2 - h * 0.3, h * 0.41, h * 0.6, h * 0.18, '#ffffff'); }, JPN: (g, w, h) => { box(g, 0, 0, w, h, '#ffffff'); disc(g, w / 2, h / 2, h * 0.3, '#bc002d'); },
    SEN: (g, w, h) => { V(['#00853f', '#fdef42', '#e31b23'])(g, w, h); star(g, w / 2, h / 2, h * 0.17, '#00853f'); }, CMR: (g, w, h) => { V(['#007a5e', '#ce1126', '#fcd116'])(g, w, h); star(g, w / 2, h / 2, h * 0.17, '#fcd116'); }, GHA: (g, w, h) => { H(['#ce1126', '#fcd116', '#006b3f'])(g, w, h); star(g, w / 2, h * 0.51, h * 0.18, '#111111'); }, DEN: nord('#c8102e', '#ffffff', 0.15), SWE: nord('#006aa7', '#fecc00', 0.19), NOR: nord('#ba0c2f', '#ffffff', 0.25, '#00205b', 0.125),
    TUR: (g, w, h) => { box(g, 0, 0, w, h, '#e30a17'); moon(g, w * 0.38, h / 2, h * 0.27, '#ffffff', '#e30a17', 0.24, 0.8); star(g, w * 0.59, h / 2, h * 0.13, '#ffffff', 5, 0.382, PI); }, TUN: (g, w, h) => { box(g, 0, 0, w, h, '#e70013'); disc(g, w / 2, h / 2, h * 0.28, '#ffffff'); moon(g, w / 2, h / 2, h * 0.2, '#e70013', '#ffffff', 0.3, 0.8); star(g, w * 0.535, h / 2, h * 0.1, '#e70013', 5, 0.382, PI); }, ALG: (g, w, h) => { V(['#006233', '#ffffff'])(g, w, h); g.fillStyle = '#d21034'; g.beginPath(); g.arc(w / 2, h / 2, h * 0.25, 0.7, TAU - 0.7); g.arc(w / 2 + h * 0.07, h / 2, h * 0.19, TAU - 0.86, 0.86, true); g.closePath(); g.fill(); star(g, w * 0.56, h / 2, h * 0.11, '#d21034', 5, 0.382, PI); },
    ECU: (g, w, h) => { H(['#ffdd00', '#034ea2', '#ed1c24'], [2, 1, 1])(g, w, h); g.fillStyle = '#6fb7e0'; g.strokeStyle = '#8a5a12'; g.lineWidth = h * 0.03; g.beginPath(); g.ellipse(w / 2, h * 0.52, h * 0.11, h * 0.16, 0, 0, TAU); g.fill(); g.stroke(); poly(g, [[w / 2 - h * 0.09, h * 0.62], [w / 2, h * 0.46], [w / 2 + h * 0.09, h * 0.62]], '#2f7a3a'); eagle(g, w / 2, h * 0.32, h * 0.13, '#3a2a18'); },
    USA: (g, w, h) => { for (let i = 0; i < 13; i++) box(g, 0, i * h / 13, w, h / 13 + 0.5, i % 2 ? '#ffffff' : '#b31942'); const cw = w * 0.42, ch = h * 7 / 13; box(g, 0, 0, cw, ch, '#0a3161'); for (let r = 0; r < 9; r++) for (let c = 0; c < (r % 2 ? 5 : 6); c++) star(g, cw * (c * 2 + (r % 2 ? 2 : 1)) / 12, ch * (r + 1) / 10, h * 0.026, '#ffffff'); }, MEX: (g, w, h) => { V(['#006847', '#ffffff', '#ce1126'])(g, w, h); g.strokeStyle = '#3f7a3a'; g.lineWidth = h * 0.035; g.beginPath(); g.arc(w / 2, h * 0.5, h * 0.15, 0.25, PI - 0.25); g.stroke(); eagle(g, w / 2, h * 0.47, h * 0.2, '#7a4a20'); disc(g, w / 2 + h * 0.06, h * 0.38, h * 0.022, '#d9a21b'); },
    KOR: (g, w, h) => { box(g, 0, 0, w, h, '#ffffff'); g.save(); g.translate(w / 2, h / 2); g.rotate(Math.atan2(2, 3)); const r = h * 0.25; g.fillStyle = '#cd2e3a'; g.beginPath(); g.arc(0, 0, r, PI, TAU); g.fill(); g.fillStyle = '#0047a0'; g.beginPath(); g.arc(0, 0, r, 0, PI); g.fill(); disc(g, -r / 2, 0, r / 2, '#cd2e3a'); disc(g, r / 2, 0, r / 2, '#0047a0'); g.restore(); const T = [[-1, -1, 7], [1, 1, 0], [1, -1, 2], [-1, 1, 5]]; for (const [sx, sy, bits] of T) { g.save(); g.translate(w / 2 + sx * w * 0.31, h / 2 + sy * h * 0.31); g.rotate((sx === sy ? -1 : 1) * Math.atan2(3, 2)); for (let i = 0; i < 3; i++) { const y = (i - 1) * h * 0.062, full = bits >> i & 1; g.fillStyle = '#111111'; if (full) g.fillRect(-h * 0.11, y - h * 0.02, h * 0.22, h * 0.04); else { g.fillRect(-h * 0.11, y - h * 0.02, h * 0.1, h * 0.04); g.fillRect(h * 0.01, y - h * 0.02, h * 0.1, h * 0.04); } } g.restore(); } },
    EGY: (g, w, h) => { H(['#ce1126', '#ffffff', '#111111'])(g, w, h); eagle(g, w / 2, h / 2, h * 0.24, '#c09300'); }, IRN: (g, w, h) => { H(['#239f40', '#ffffff', '#da0000'])(g, w, h); g.strokeStyle = '#da0000'; g.lineWidth = h * 0.028; for (const s of [-1, 1]) { g.beginPath(); g.arc(w / 2 + s * h * 0.02, h * 0.49, h * 0.09, s > 0 ? -1.1 : PI - 1.4 + 0.4, s > 0 ? 1.4 : PI + 1.1); g.stroke(); } box(g, w / 2 - h * 0.012, h * 0.4, h * 0.024, h * 0.19, '#da0000'); for (let i = 0; i < 15; i++) { box(g, i * w / 15 + w * 0.015, h * 0.338, w * 0.035, h * 0.018, '#ffffff'); box(g, i * w / 15 + w * 0.015, h * 0.645, w * 0.035, h * 0.018, '#ffffff'); } },
    CAN: (g, w, h) => { V(['#d80621', '#ffffff', '#d80621'], [1, 2, 1])(g, w, h); poly(g, leaf.map(([x, y]) => [w / 2 + x * h * 0.36, h / 2 + y * h * 0.37]), '#d80621'); }, AUS: (g, w, h) => { box(g, 0, 0, w, h, '#00008b'); jack(g, w / 2, h / 2); star(g, w * 0.25, h * 0.76, h * 0.13, '#ffffff', 7, 0.45); for (const [x, y, r] of [[0.75, 0.2, 0.07], [0.63, 0.46, 0.07], [0.87, 0.4, 0.07], [0.75, 0.82, 0.075]]) star(g, w * x, h * y, h * r, '#ffffff', 7, 0.45); star(g, w * 0.81, h * 0.56, h * 0.038, '#ffffff'); }, NZL: (g, w, h) => { box(g, 0, 0, w, h, '#012169'); jack(g, w / 2, h / 2); for (const [x, y, r] of [[0.75, 0.2, 0.075], [0.64, 0.45, 0.07], [0.86, 0.4, 0.065], [0.75, 0.8, 0.085]]) { star(g, w * x, h * y, h * r * 1.35, '#ffffff'); star(g, w * x, h * y, h * r, '#c8102e'); } },
    SCO: (g, w, h) => { box(g, 0, 0, w, h, '#005eb8'); g.strokeStyle = '#ffffff'; g.lineWidth = h * 0.2; g.beginPath(); g.moveTo(0, 0); g.lineTo(w, h); g.moveTo(w, 0); g.lineTo(0, h); g.stroke(); }, PAR: (g, w, h) => { H(['#d52b1e', '#ffffff', '#0038a8'])(g, w, h); g.strokeStyle = '#1a7a3a'; g.lineWidth = h * 0.03; g.beginPath(); g.arc(w / 2, h / 2, h * 0.11, 0, TAU); g.stroke(); star(g, w / 2, h / 2, h * 0.055, '#e0b21a'); },
    COD: (g, w, h) => { box(g, 0, 0, w, h, '#007fff'); for (const [c, k] of [['#f7d618', 0.32], ['#ce1021', 0.2]]) { g.strokeStyle = c; g.lineWidth = h * k; g.beginPath(); g.moveTo(-w * 0.1, h * 1.12); g.lineTo(w * 1.1, -h * 0.12); g.stroke(); } star(g, w * 0.17, h * 0.27, h * 0.19, '#f7d618'); }, RSA: (g, w, h) => { box(g, 0, 0, w, h / 2, '#e03c31'); box(g, 0, h / 2, w, h / 2, '#001489'); const Y = (c, k) => { g.strokeStyle = c; g.lineWidth = h * k; g.lineJoin = 'miter'; g.beginPath(); g.moveTo(-w * 0.03, -h * 0.05); g.lineTo(w * 0.36, h / 2); g.lineTo(-w * 0.03, h * 1.05); g.moveTo(w * 0.34, h / 2); g.lineTo(w * 1.02, h / 2); g.stroke(); }; Y('#ffffff', 0.34); poly(g, [[0, h * 0.13], [w * 0.29, h / 2], [0, h * 0.87]], '#ffb81c'); Y('#007749', 0.2); poly(g, [[0, h * 0.22], [w * 0.2, h / 2], [0, h * 0.78]], '#111111'); },
    PAN: (g, w, h) => { box(g, 0, 0, w, h, '#ffffff'); box(g, w / 2, 0, w / 2, h / 2, '#da121a'); box(g, 0, h / 2, w / 2, h / 2, '#072357'); star(g, w / 4, h / 4, h * 0.15, '#072357'); star(g, w * 0.75, h * 0.75, h * 0.15, '#da121a'); }, UZB: (g, w, h) => { H(['#0099b5', '#ce1126', '#ffffff', '#ce1126', '#1eb53a'], [10, 0.7, 10, 0.7, 10])(g, w, h); moon(g, w * 0.14, h * 0.16, h * 0.115, '#ffffff', '#0099b5', 0.35, 0.86); for (let r = 0; r < 3; r++) for (let c = r === 0 ? 2 : r === 1 ? 1 : 0; c < 5; c++) star(g, w * (0.2 + c * 0.062), h * (0.075 + r * 0.085), h * 0.03, '#ffffff'); },
    KSA: (g, w, h) => { box(g, 0, 0, w, h, '#006c35'); script(g, '\u0644\u0627 \u0625\u0644\u0647 \u0625\u0644\u0627 \u0627\u0644\u0644\u0647 \u0645\u062d\u0645\u062f \u0631\u0633\u0648\u0644 \u0627\u0644\u0644\u0647', w / 2, h * 0.42, h * 0.155, '#ffffff'); box(g, w * 0.27, h * 0.685, w * 0.46, h * 0.035, '#ffffff'); box(g, w * 0.68, h * 0.65, w * 0.018, h * 0.105, '#ffffff'); }, IRQ: (g, w, h) => { H(['#ce1126', '#ffffff', '#111111'])(g, w, h); script(g, '\u0627\u0644\u0644\u0647 \u0623\u0643\u0628\u0631', w / 2, h * 0.5, h * 0.2, '#007a3d'); },
    QAT: (g, w, h) => { box(g, 0, 0, w, h, '#8a1538'); const p = [[0, 0]]; for (let i = 0; i < 9; i++) p.push([w * 0.3, i * h / 9], [w * 0.4, (i + 0.5) * h / 9]); p.push([w * 0.3, h], [0, h]); poly(g, p, '#ffffff'); }, CPV: (g, w, h) => { box(g, 0, 0, w, h, '#003893'); box(g, 0, h * 0.5, w, h * 0.25, '#ffffff'); box(g, 0, h * 0.583, w, h * 0.083, '#cf2027'); for (let i = 0; i < 10; i++) { const a = -PI / 2 + i * TAU / 10; star(g, w * 0.375 + cos(a) * h * 0.24, h * 0.625 + sin(a) * h * 0.24, h * 0.05, '#f7d116'); } }, JOR: (g, w, h) => { H(['#111111', '#ffffff', '#007a3d'])(g, w, h); poly(g, [[0, 0], [w * 0.5, h / 2], [0, h]], '#ce1126'); star(g, w * 0.17, h / 2, h * 0.085, '#ffffff', 7, 0.5); },
    HAI: (g, w, h) => { H(['#00209f', '#d21034'])(g, w, h); box(g, w * 0.37, h * 0.3, w * 0.26, h * 0.4, '#ffffff'); box(g, w / 2 - h * 0.012, h * 0.42, h * 0.024, h * 0.18, '#7a5a20'); for (let i = 0; i < 5; i++) { const a = -PI / 2 + (i - 2) * 0.55; g.strokeStyle = '#1a7a3a'; g.lineWidth = h * 0.025; g.beginPath(); g.moveTo(w / 2, h * 0.43); g.lineTo(w / 2 + cos(a) * h * 0.1, h * 0.43 + sin(a) * h * 0.07); g.stroke(); } box(g, w * 0.42, h * 0.6, w * 0.16, h * 0.04, '#3f8f4a'); }, CUW: (g, w, h) => { box(g, 0, 0, w, h, '#002b7f'); box(g, 0, h * 0.625, w, h * 0.125, '#f9e814'); star(g, w * 0.14, h * 0.2, h * 0.09, '#ffffff'); star(g, w * 0.25, h * 0.37, h * 0.12, '#ffffff'); },
    SRB: (g, w, h) => { H(['#c6363c', '#0c4076', '#ffffff'])(g, w, h); shield(g, w * 0.36, h * 0.47, h * 0.36, '#c6363c', '#e6c36a'); eagle(g, w * 0.36, h * 0.47, h * 0.22, '#ffffff'); }, CHI: (g, w, h) => { H(['#ffffff', '#d52b1e'])(g, w, h); box(g, 0, 0, w / 3, h / 2, '#0039a6'); star(g, w / 6, h / 4, h * 0.14, '#ffffff'); }, JAM: (g, w, h) => { box(g, 0, 0, w, h, '#009b3a'); poly(g, [[0, 0], [w / 2, h / 2], [0, h]], '#111111'); poly(g, [[w, 0], [w / 2, h / 2], [w, h]], '#111111'); g.strokeStyle = '#fed100'; g.lineWidth = h * 0.18; g.beginPath(); g.moveTo(0, 0); g.lineTo(w, h); g.moveTo(w, 0); g.lineTo(0, h); g.stroke(); },
    IND: (g, w, h) => { H(['#ff9933', '#ffffff', '#138808'])(g, w, h); g.strokeStyle = '#0a1f8f'; g.lineWidth = h * 0.018; g.beginPath(); g.arc(w / 2, h / 2, h * 0.14, 0, TAU); g.stroke(); g.lineWidth = h * 0.008; for (let i = 0; i < 24; i++) { const a = i * TAU / 24; g.beginPath(); g.moveTo(w / 2, h / 2); g.lineTo(w / 2 + cos(a) * h * 0.14, h / 2 + sin(a) * h * 0.14); g.stroke(); } disc(g, w / 2, h / 2, h * 0.028, '#0a1f8f'); },
  };
  return F;
})();
/* A small framed flag centred on x, y: the badge of a national team on shirts, scoreboards and tables. */
function drawFlag(g, x, y, s, tag) {
  const w = s, h = s * 0.68, r = s * 0.055; g.save(); g.translate(x - w / 2, y - h / 2); g.beginPath(); g.moveTo(r, 0); g.arcTo(w, 0, w, h, r); g.arcTo(w, h, 0, h, r); g.arcTo(0, h, 0, 0, r); g.arcTo(0, 0, w, 0, r); g.closePath(); g.save(); g.clip(); (FLAG[tag] || ((k, a, b) => { k.fillStyle = '#4a566e'; k.fillRect(0, 0, a, b); }))(g, w, h); const q = g.createLinearGradient(0, 0, w, h); q.addColorStop(0, 'rgba(255,255,255,.16)'); q.addColorStop(0.45, 'rgba(255,255,255,0)'); q.addColorStop(1, 'rgba(0,0,0,.18)'); g.fillStyle = q; g.fillRect(0, 0, w, h); g.restore(); g.lineWidth = max(0.7, s * 0.02); g.strokeStyle = 'rgba(8,12,22,.55)'; g.stroke(); g.restore();
}
/* ============================================================
   4. STADIUM: stands, crowd, LED boards, goals, floodlights, sky
   ============================================================ */
const BOARD = { x: 5.6, z: 4.6 };
const ST = { hx: PITCHES[11].L / 2 + 10.5, hz: PITCHES[11].W / 2 + 9, R: 13 };
const TOWERS = [[1, 1], [-1, 1], [-1, -1], [1, -1]].map(([a, b]) => new THREE.Vector3(a * 75, 43, b * 55));
const lin = (hex) => { const c = new THREE.Color(hex); return [c.r, c.g, c.b]; };

/* Static geometry with lighting baked into vertex colours: the whole bowl is a single unlit draw call. */
class GeoB {
  constructor() { this.p = []; this.c = []; this.i = []; }
  quad(a, b, c, d, col, k = 1, k2 = k) { const n = this.p.length / 3; this.p.push(...a, ...b, ...c, ...d); for (const q of [k, k, k2, k2]) this.c.push(col[0] * q, col[1] * q, col[2] * q); this.i.push(n, n + 1, n + 2, n, n + 2, n + 3); }
  box(x, y, z, w, h, d, col, k = 1) { const X = w / 2, Z = d / 2, v = (a, b, c) => [x + a * X, y + b * h, z + c * Z]; this.quad(v(-1, 0, 1), v(1, 0, 1), v(1, 1, 1), v(-1, 1, 1), col, k * 0.75, k); this.quad(v(1, 0, -1), v(-1, 0, -1), v(-1, 1, -1), v(1, 1, -1), col, k * 0.75, k); this.quad(v(1, 0, 1), v(1, 0, -1), v(1, 1, -1), v(1, 1, 1), col, k * 0.6, k * 0.8); this.quad(v(-1, 0, -1), v(-1, 0, 1), v(-1, 1, 1), v(-1, 1, -1), col, k * 0.6, k * 0.8); this.quad(v(-1, 1, 1), v(1, 1, 1), v(1, 1, -1), v(-1, 1, -1), col, k * 1.15); }
  mesh(mat) { const g = new THREE.BufferGeometry(); g.setAttribute('position', new THREE.Float32BufferAttribute(this.p, 3)); g.setAttribute('color', new THREE.Float32BufferAttribute(this.c, 3)); g.setIndex(this.i); g.computeBoundingSphere(); const m = new THREE.Mesh(g, mat); m.matrixAutoUpdate = false; return m; }
}
/* Stations around the rounded-rectangle bowl. Each has an arc centre and an outward normal; offsetting is centre + normal * (R + d). */
function bowlPath() {
  const { hx, hz, R } = ST, st = [], arc = 6; const cs = [[1, 1, 0], [-1, 1, 1], [-1, -1, 2], [1, -1, 3]];
  cs.forEach(([sx, sz, q]) => { for (let i = 0; i <= arc; i++) { const a = (q + i / arc) * PI / 2; st.push({ cx: sx * (hx - R), cz: sz * (hz - R), nx: cos(a), nz: sin(a), corner: q }); } });
  /* The middle of the far side is left open for the players' tunnel. */
  const seg = []; for (let i = 0; i < st.length; i++) { const a = st[i], b = st[(i + 1) % st.length]; if (a.corner === b.corner && i !== st.length - 1) seg.push([a, b, 4 + a.corner]); else { const L = hypot(b.cx - a.cx, b.cz - a.cz), n = Math.round(L / 9); for (let k = 0; k < n; k++) { const m = (t) => ({ cx: lerp(a.cx, b.cx, t), cz: lerp(a.cz, b.cz, t), nx: a.nx, nz: a.nz }); if (a.corner === 2 && k === (n - 1) / 2) { const g = TUN.w / L; seg.push([m(k / n), m(0.5 - g), 2], [m(0.5 - g), m(0.5 + g), 2, true], [m(0.5 + g), m((k + 1) / n), 2]); } else seg.push([m(k / n), m((k + 1) / n), a.corner]); } } }
  return seg;                                               // chunk ids: 0..3 straight sides (+z, -x, -z, +x), 4..7 corners
}
const bp = (s, d, y) => [s.cx + s.nx * (ST.R + d), y, s.cz + s.nz * (ST.R + d)];
const TIERS = [{ d: 0, y: 1.25, rows: 15, dep: 0.86, rise: 0.47 }, { d: 11.4, y: 12.6, rows: 14, dep: 0.86, rise: 0.6, side: true }];

/* The players' tunnel: a covered walkway from the boards to the stand, then a lit corridor under the seats. Light is baked in, brightest under the ceiling strips. */
function buildTunnel(B, homeCol) {
  const w = TUN.w - 0.12, zs = TUN.z1, club = lin(homeCol).map((v) => v * 0.5 + 0.01), pale = [0.34, 0.36, 0.4], floor0 = [0.05, 0.055, 0.065], lit = [3.2, 3.3, 3.5];
  const roof = (z0, z1, h, col, a, b) => { let px = -w, py = h - 0.32; for (let i = 1; i <= 6; i++) { const u = i / 6 * 2 - 1, x = u * w, y = h - 0.32 * u * u; B.quad([px, py, z0], [x, y, z0], [x, y, z1], [px, py, z1], col, a, b); px = x; py = y; } }, wall = (z0, z1, h, col, a, b) => { for (const s of [-1, 1]) B.quad([s * w, 0, z0], [s * w, 0, z1], [s * w, h, z1], [s * w, h, z0], col, a, b); };
  const z0 = TUN.z0() - 0.5, n = max(3, Math.round((z0 - zs) / 0.85)); for (let k = 0; k < n; k++) { const a = lerp(z0, zs, k / n), b = lerp(z0, zs, (k + 1) / n), c = k % 2 ? club : pale; roof(a, b, 2.7, c, 0.62, 0.62); wall(a, b, 2.38, c, 0.34, 0.6); }
  for (const s of [-1, 1]) B.box(s * w, 0, z0, 0.14, 2.42, 0.14, [0.5, 0.52, 0.56], 1); roof(z0 + 0.06, z0 - 0.06, 2.74, [0.6, 0.62, 0.66], 1.2, 1);          // front hoop
  const top = 2.75, back = TUN.z2 - 4; for (let k = 0; k < 7; k++) { const a = lerp(zs, back, k / 7), b = lerp(zs, back, (k + 1) / 7), f = 1 - k / 7 * 0.72; wall(a, b, top, k % 2 ? [0.2, 0.215, 0.24] : [0.24, 0.255, 0.285], 0.5 * f, 1.05 * f); B.quad([-w, top, a], [w, top, a], [w, top, b], [-w, top, b], [0.12, 0.13, 0.15], f, f * 0.8); B.quad([-w, 0.9, a], [-w, 0.9, b], [-w, 1.25, b], [-w, 1.25, a], club, f * 1.3); B.quad([w, 0.9, a], [w, 0.9, b], [w, 1.25, b], [w, 1.25, a], club, f * 1.3); B.quad([-0.45, top - 0.02, a - 0.35], [0.45, top - 0.02, a - 0.35], [0.45, top - 0.02, b + 0.35], [-0.45, top - 0.02, b + 0.35], lit, f); }
  B.quad([-w, 0, back], [w, 0, back], [w, top, back], [-w, top, back], [0.02, 0.022, 0.03], 1); B.quad([-w, 0.012, z0 + 0.4], [w, 0.012, z0 + 0.4], [w, 0.012, back], [-w, 0.012, back], floor0, 1.2, 0.5);
  const y4 = TIERS[0].y + 4 * TIERS[0].rise, d4 = 4 * TIERS[0].dep; B.quad([-w - 0.2, top + 0.02, zs + 0.02], [w + 0.2, top + 0.02, zs + 0.02], [w + 0.2, top + 0.5, zs + 0.02], [-w - 0.2, top + 0.5, zs + 0.02], club, 1, 1.5); B.quad([-w - 0.2, top + 0.5, zs + 0.02], [w + 0.2, top + 0.5, zs + 0.02], [w + 0.2, y4 + 0.2, zs - d4], [-w - 0.2, y4 + 0.2, zs - d4], [0.06, 0.066, 0.08], 1.2, 0.8);          // fascia and slab over the mouth
  for (const s of [-1, 1]) B.quad([s * (w + 0.2), 0, zs + 0.02], [s * (w + 0.2), 0, zs - d4], [s * (w + 0.2), y4 + 0.2, zs - d4], [s * (w + 0.2), top + 0.5, zs + 0.02], [0.09, 0.1, 0.12], 0.8, 1);
}
function buildStadium(Q, homeCol) {
  const G = new THREE.Group(), B = new GeoB(), segs = bowlPath(), con = [0.085, 0.09, 0.105], seat = lin(homeCol).map((v) => v * 0.17 + 0.012), dark = [0.018, 0.021, 0.03], steel = [0.2, 0.215, 0.25], r = mulberry(88), seats = Array.from({ length: 8 }, () => []);
  for (const [a, b, id, tun] of segs) for (const t of TIERS) {
    if (t.side && id > 3) continue;
    for (let k = tun && !t.side ? 4 : 0; k < t.rows; k++) {
      const d = t.d + k * t.dep, y = t.y + k * t.rise, L = (t.side ? 0.6 - 0.3 * k / t.rows : 0.5 + 0.55 * exp(-k / 5)) * (0.92 + 0.16 * r());
      B.quad(bp(a, d, y), bp(b, d, y), bp(b, d + t.dep, y), bp(a, d + t.dep, y), con, L * 1.1, L * 0.5); B.quad(bp(a, d + t.dep, y), bp(b, d + t.dep, y), bp(b, d + t.dep, y + t.rise), bp(a, d + t.dep, y + t.rise), con, L * 0.55, L);
      B.quad(bp(a, d + 0.5, y + 0.03), bp(b, d + 0.5, y + 0.03), bp(b, d + 0.6, y + 0.43), bp(a, d + 0.6, y + 0.43), seat, L * 0.7, L * 1.25);
      const p0 = bp(a, d + 0.36, y), p1 = bp(b, d + 0.36, y), len = hypot(p1[0] - p0[0], p1[2] - p0[2]), n = floor(len / 0.6); for (let s = 0; s < n; s++) { const f = (s + 0.5) / n, x = lerp(p0[0], p1[0], f), z = lerp(p0[2], p1[2], f), along = abs(a.nx) > 0.7 ? z : x; if (id < 4 && ((along + 200) % 15.5) < 1.25) continue; if (r() < 0.93) seats[id].push([x, y, z, L]); }
    }
  }
  for (const [a, b, id, tun] of segs) {
    if (!tun) B.quad(bp(a, 0, 0), bp(b, 0, 0), bp(b, 0, 1.25), bp(a, 0, 1.25), [0.03, 0.035, 0.05], 1.1, 1.5); const top = TIERS[0].y + 15 * 0.47;                                                                          // front wall
    if (id < 4) {
      B.quad(bp(a, 13, top), bp(b, 13, top), bp(b, 13, 12.2), bp(a, 13, 12.2), dark, 1.6, 0.5); B.quad(bp(a, 11.4, 11.3), bp(b, 11.4, 11.3), bp(b, 13, 11.6), bp(a, 13, 11.6), dark, 1);
      const A = bp(a, 12.9, 0), C = bp(b, 12.9, 0), L = hypot(C[0] - A[0], C[2] - A[2]), n = floor(L / 3); for (let k = 0; k < n; k++) { const m = (f, y) => [lerp(A[0], C[0], f), y, lerp(A[2], C[2], f)], w = r() < 0.7 ? 0.12 + r() * 0.42 : 0.03; B.quad(m((k + 0.12) / n, 8.7), m((k + 0.88) / n, 8.7), m((k + 0.88) / n, 10.6), m((k + 0.12) / n, 10.6), [1.0, 0.72, 0.42], w * 0.7, w); }   // hospitality boxes
      const u = TIERS[1], ut = u.y + u.rows * u.rise, ud = u.d + u.rows * u.dep; B.quad(bp(a, ud, ut), bp(b, ud, ut), bp(b, ud, 31), bp(a, ud, 31), dark, 1.5, 0.6);
      B.quad(bp(a, 10.5, 27.5), bp(b, 10.5, 27.5), bp(b, ud + 1, 31.2), bp(a, ud + 1, 31.2), steel, 0.75, 0.2); B.quad(bp(a, 10.5, 27.5), bp(b, 10.5, 27.5), bp(b, 10.4, 29), bp(a, 10.4, 29), [0.42, 0.45, 0.5], 1.1, 0.7); B.quad(bp(a, 10.4, 29), bp(b, 10.4, 29), bp(b, ud + 1, 33), bp(a, ud + 1, 33), dark, 1.6, 1);
      B.quad(bp(a, 11.2, 27.45), bp(a, 11.45, 27.4), bp(a, ud, 30.4), bp(a, ud, 30.9), steel, 1.2, 0.5); const E = bp(a, 11.1, 27.42), F = bp(b, 11.1, 27.42), E2 = bp(a, 11.9, 27.5), F2 = bp(b, 11.9, 27.5), mix = (p, q, f) => [lerp(p[0], q[0], f), p[1], lerp(p[2], q[2], f)]; for (let k = 0; k < 2; k++) B.quad(mix(E, F, 0.1 + k * 0.5), mix(E, F, 0.38 + k * 0.5), mix(E2, F2, 0.38 + k * 0.5), mix(E2, F2, 0.1 + k * 0.5), [6, 6.4, 7.2], 1);   // roof lights
    } else { B.quad(bp(a, 12.9, top - 0.4), bp(b, 12.9, top - 0.4), bp(b, 12.9, top + 1.6), bp(a, 12.9, top + 1.6), [0.06, 0.066, 0.08], 1, 1.2); B.quad(bp(a, 12.9, 0), bp(b, 12.9, 0), bp(b, 13.2, top + 1), bp(a, 13.2, top + 1), dark, 0.6); }
  }
  for (const [sx, sz, ax] of [[1, 1, 0], [-1, 1, 0], [1, -1, 0], [-1, -1, 0], [1, 1, 1], [1, -1, 1], [-1, 1, 1], [-1, -1, 1]]) {      // gable ends of the upper tiers
    const u = TIERS[1], at = (d, y) => (ax ? [sx * (ST.hx + d), y, sz * (ST.hz - ST.R)] : [sx * (ST.hx - ST.R), y, sz * (ST.hz + d)]); for (let k = 0; k < u.rows; k++) B.quad(at(u.d + k * u.dep, 11.3), at(u.d + (k + 1) * u.dep, 11.3), at(u.d + (k + 1) * u.dep, u.y + k * u.rise), at(u.d + k * u.dep, u.y + k * u.rise), [0.05, 0.055, 0.07], 0.8, 1.3); B.quad(at(22.4, 0), at(23.8, 0), at(23.8, 31), at(22.4, 31), steel, 0.3, 0.5); B.quad(at(10.4, 27.5), at(24.4, 31.2), at(24.4, 33), at(10.4, 29), steel, 0.7, 0.5);
  }
  const gx = P.L / 2 + 22, gz = P.W / 2 + 22, ox = 90, oz = 74, gc = [0.03, 0.033, 0.039];                                       // running area around the turf
  for (const [x0, z0, x1, z1] of [[-ox, -oz, ox, -gz], [-ox, gz, ox, oz], [-ox, -gz, -gx, gz], [gx, -gz, ox, gz]]) B.quad([x0, -0.03, z0], [x1, -0.03, z0], [x1, -0.03, z1], [x0, -0.03, z1], gc, 1);
  const bx = P.L / 2 + BOARD.x, bz = P.W / 2 + BOARD.z; const gw = bx - TUN.w; for (const [x, z, w, d] of [[-(TUN.w + gw / 2), -bz - 0.14, gw, 0.12], [TUN.w + gw / 2, -bz - 0.14, gw, 0.12], [0, bz + 0.14, bx * 2, 0.12], [-bx - 0.14, 0, 0.12, bz * 2], [bx + 0.14, 0, 0.12, bz * 2]]) B.box(x, 0, z, w, 0.98, d, [0.022, 0.024, 0.03], 1);
  buildTunnel(B, homeCol);
  for (const s of [-1, 1]) {                                 // dugouts
    const z = -ST.hz + 1.9, x = s * 13; B.box(x, 0, z - 0.75, 9, 2.15, 0.1, [0.1, 0.115, 0.14], 1); B.quad([x - 4.5, 2.15, z - 0.75], [x + 4.5, 2.15, z - 0.75], [x + 4.5, 1.95, z + 0.95], [x - 4.5, 1.95, z + 0.95], [0.3, 0.36, 0.42], 0.9, 1.3); B.box(x - 4.5, 0, z, 0.08, 2.05, 1.6, [0.2, 0.24, 0.28], 1); B.box(x + 4.5, 0, z, 0.08, 2.05, 1.6, [0.2, 0.24, 0.28], 1);
    for (let k = 0; k < 10; k++) { B.box(x - 3.9 + k * 0.86, 0.25, z - 0.3, 0.55, 0.22, 0.5, s < 0 ? seat : [0.12, 0.13, 0.17], 1.6); if (k % 4 !== 3) seats[2].push([x - 3.9 + k * 0.86, 0.32, z - 0.22, 1.1, 1]); }
  }
  for (const T of TOWERS) {                                  // lattice masts and lamp frames
    const c = [0.16, 0.175, 0.2]; for (const [dx, dz] of [[-1, -1], [1, -1], [1, 1], [-1, 1]]) B.quad([T.x + dx * 1.7 - 0.14, 0, T.z + dz * 1.7], [T.x + dx * 1.7 + 0.14, 0, T.z + dz * 1.7], [T.x + dx * 0.8 + 0.1, T.y - 3, T.z + dz * 0.8], [T.x + dx * 0.8 - 0.1, T.y - 3, T.z + dz * 0.8], c, 0.7, 1.6);
    for (let k = 0; k < 13; k++) { const y0 = k * 3.05, y1 = y0 + 3.05, w0 = lerp(1.7, 0.8, k / 13), w1 = lerp(1.7, 0.8, (k + 1) / 13), s = k % 2 ? 1 : -1; B.quad([T.x - s * w0, y0, T.z + w0], [T.x - s * w0, y0 + 0.2, T.z + w0], [T.x + s * w1, y1, T.z + w1], [T.x + s * w1, y1 - 0.2, T.z + w1], c, 0.8, 1.1); B.quad([T.x - w0, y0, T.z + s * w0], [T.x - w0, y0 + 0.2, T.z + s * w0], [T.x - w1, y1, T.z - s * w1], [T.x - w1, y1 - 0.2, T.z - s * w1], c, 0.8, 1.1); }
  }
  G.add(B.mesh(new THREE.MeshBasicMaterial({ vertexColors: true, side: THREE.DoubleSide })));

  /* Lamp heads: a glowing grid per tower, plus a soft flare sprite so lights still bloom with post effects off. */
  const lampT = canvasTex(256, 160, (g) => { g.fillStyle = '#07090d'; g.fillRect(0, 0, 256, 160); for (let y = 0; y < 5; y++) for (let x = 0; x < 8; x++) { const cx = 16 + x * 32, cy = 16 + y * 32, q = g.createRadialGradient(cx, cy, 1, cx, cy, 15); q.addColorStop(0, '#fff'); q.addColorStop(0.55, '#f2f6ff'); q.addColorStop(0.8, '#8fa6cc'); q.addColorStop(1, '#07090d'); g.fillStyle = q; g.fillRect(cx - 15, cy - 15, 30, 30); } }), lm = new THREE.InstancedMesh(new THREE.PlaneGeometry(10.5, 6.6), new THREE.MeshBasicMaterial({ map: lampT, color: new THREE.Color(9, 9.4, 10.4), side: THREE.DoubleSide }), 4), o = new THREE.Object3D();
  TOWERS.forEach((T, i) => { o.position.copy(T); o.lookAt(0, 0, 0); o.updateMatrix(); lm.setMatrixAt(i, o.matrix); }); G.add(lm);
  const fg = new THREE.BufferGeometry(), fp = []; TOWERS.forEach((T) => { const d = T.clone().multiplyScalar(-1).normalize(); fp.push(T.x + d.x * 1.5, T.y + d.y * 1.5, T.z + d.z * 1.5); }); fg.setAttribute('position', new THREE.Float32BufferAttribute(fp, 3)); const glow = makeGlow(), flare = new THREE.Points(fg, new THREE.PointsMaterial({ map: glow, size: 42, transparent: true, blending: THREE.AdditiveBlending, depthWrite: false, color: new THREE.Color(0.62, 0.72, 0.95), fog: false })); flare.frustumCulled = false; G.add(flare);

  /* LED perimeter boards and the ribbon between tiers share one scrolling texture. */
  const led = makeLED(Q.aniso), LV = 2 / 3, lp = [], lu = [], li = []; const strip = (a, b, y0, y1, len, s0 = 0) => { const n = lp.length / 3; lp.push(...a, ...b, b[0], y1, b[2], a[0], y1, a[2]); lp[n * 3 + 1] = y0; lp[n * 3 + 4] = y0; const u0 = s0 / 46, u = u0 + len / 46; lu.push(u0, LV, u, LV, u, 1, u0, 1); li.push(n, n + 1, n + 2, n, n + 2, n + 3); };
  strip([-bx, 0, -bz], [-TUN.w, 0, -bz], 0.04, 0.95, bx - TUN.w); strip([TUN.w, 0, -bz], [bx, 0, -bz], 0.04, 0.95, bx - TUN.w, bx + TUN.w); strip([bx, 0, bz], [-bx, 0, bz], 0.04, 0.95, bx * 2); strip([-bx, 0, bz], [-bx, 0, -bz], 0.04, 0.95, bz * 2); strip([bx, 0, -bz], [bx, 0, bz], 0.04, 0.95, bz * 2);
  let rs = 0; for (const [a, b, id] of segs) if (id < 4) { const len = hypot(b.cx - a.cx, b.cz - a.cz); strip(bp(a, 11.36, 0), bp(b, 11.36, 0), 11.35, 12.5, len, rs); rs += len; }
  const lg = new THREE.BufferGeometry(); lg.setAttribute('position', new THREE.Float32BufferAttribute(lp, 3)); lg.setAttribute('uv', new THREE.Float32BufferAttribute(lu, 2)); lg.setIndex(li); const ledM = new THREE.MeshBasicMaterial({ map: led, color: new THREE.Color(1.15, 1.15, 1.15), side: THREE.DoubleSide }); G.add(new THREE.Mesh(lg, ledM));

  const crowd = buildCrowd(G, seats, Q), goals = buildGoals(G, Q), sky = buildSky(G), beams = buildBeams(Q), flags = buildFlags(G), flash = buildFlashes(G, seats);
  return { group: G, led, ledM, crowd, goals, sky, beams, flags, flash, flare, lampM: lm.material };
}

/* ---- Crowd: thousands of camera-facing instances, animated entirely on the GPU ---- */
/* Fans are sprites rendered from the same 3D people as the players: 8 fans x 4 poses x 2 frames.
   R = light, G = clothing, B = skin (G and B together = white scarf stripe), A = coverage. */
async function loadCrowd(S) {
  const im = new Image(); im.decoding = 'async'; im.src = await fileImage('crowd.webp'); await im.decode(); URL.revokeObjectURL(im.src); const w = Math.round(im.naturalWidth / 2 * S), h = Math.round(im.naturalHeight / 2 * S), c = document.createElement('canvas'); c.width = w * 2; c.height = h * 2; const g = c.getContext('2d', { willReadFrequently: true }); g.imageSmoothingQuality = 'high'; g.drawImage(im, 0, 0, w * 2, h * 2); const s = g.getImageData(0, 0, w * 2, h * 2).data, d = new Uint8Array(w * h * 4);
  for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) { const o = ((h - 1 - y) * w + x) * 4, a = (y * 2 * w + x) * 4, b = ((y + h) * 2 * w + x) * 4; d[o] = s[a]; d[o + 1] = s[a + w * 4]; d[o + 2] = s[b]; d[o + 3] = s[b + w * 4]; } return dataTex(d, w, h, { clamp: true, aniso: 2 });
}
function buildCrowd(G, seats, Q) {
  const [A, B] = M.teams.map((t) => t.kit), pal = ['#14181f', '#22262d', '#b9b6ae', '#50555e', '#4d3a2c', '#1b2a40', '#80725c', '#2e1a20', '#2c3a30'], SKR = [['#6b4129', '#5a3522'], ['#c08d74', '#b8866c'], ['#9d6b4c', '#8d5d41'], ['#5a3522', '#4a2c1e'], ['#a8745a', '#c08d74'], ['#c79a7a', '#bb8b68'], ['#5a3522', '#4a2c1e'], ['#c08d74', '#c6957c']].reverse().map((l) => l.map(lin)), r = mulberry(4242), geo = new THREE.PlaneGeometry(1, 1); geo.translate(0, 0.5, 0);
  const U = { map: { value: Q.crowdTex }, uT: { value: 0 }, uEx: { value: 0 }, uGoal: { value: new THREE.Vector2(0, 0) }, uFog: { value: new THREE.Color() }, uFogD: { value: 0 } };
  const mat = new THREE.ShaderMaterial({
    uniforms: U, side: THREE.DoubleSide,
    vertexShader: /* glsl */`
      attribute vec3 iCol; attribute vec3 iSkin; attribute vec4 iR; uniform float uT, uEx; uniform vec2 uGoal; varying vec2 vUv; varying vec3 vC, vS; varying float vL, vFd;
      void main(){
        vec3 b = instanceMatrix[3].xyz; float L = instanceMatrix[1].y, th = iR.x, side = iR.w;
        float mine = side < 1.5 ? (abs(side - uGoal.y) < 0.5 ? 1.0 : -0.6) : 0.45, ex = uEx + uGoal.x * mine, up = smoothstep(th * 0.95 + 0.06, th * 0.95 + 0.2, ex);
        float pose = up > 0.5 ? (iR.z > 0.34 ? 2.0 : 3.0) : (iR.z > 0.66 || (ex > 0.3 && iR.z > 0.4) ? 1.0 : 0.0), rt0 = pose < 0.5 ? 0.09 + th * 0.12 : pose < 1.5 ? 2.0 + th * 0.9 : pose < 2.5 ? 1.3 + th * 0.8 : 0.8 + th * 0.5, fr = step(0.5, fract(uT * rt0 + th * 9.0)), flip = fract(iR.x * 37.0) > 0.5 ? -1.0 : 1.0;
        float hop = up * abs(sin(uT * (5.0 + th * 3.0) + th * 50.0)) * (0.14 + 0.16 * uGoal.x), sway = sin(uT * 1.7 + b.x * 0.22 + b.z * 0.22) * 0.05 * (0.3 + ex);
        vec3 c = cameraPosition - b; vec2 rt = normalize(vec2(c.z, -c.x)); float w = 1.05, h = 2.1 * (0.93 + 0.12 * fract(iR.z * 17.0));
        vec3 p = b + vec3(rt.x, 0.0, rt.y) * (position.x * w + sway * position.y) + vec3(0.0, position.y * h + hop, 0.0);
        vUv = vec2((pose * 2.0 + fr + mix(0.015, 0.985, flip > 0.0 ? uv.x : 1.0 - uv.x)) / 8.0, (floor(iR.y * 8.0) + mix(0.006, 0.994, uv.y)) / 8.0); vC = iCol; vS = iSkin; vL = L * (0.86 + 0.28 * th);
        vec4 mv = viewMatrix * vec4(p, 1.0); vFd = -mv.z; gl_Position = projectionMatrix * mv;
      }`,
    fragmentShader: /* glsl */`
      uniform sampler2D map; uniform vec3 uFog; uniform float uFogD; varying vec2 vUv; varying vec3 vC, vS; varying float vL, vFd;
      void main(){ vec4 t = texture2D(map, vUv); if (t.a < 0.42) discard; float l = t.r * t.r * 1.6, ws = t.g * t.b; vec3 c = mix(mix(mix(vec3(0.035, 0.03, 0.03), vC, t.g), vS, t.b), vec3(0.62), ws) * l * vL * 0.6; float f = 1.0 - exp(-uFogD * uFogD * vFd * vFd); gl_FragColor = vec4(mix(c, uFog, f), 1.0);
        #include <tonemapping_fragment>
        #include <colorspace_fragment>
      }`,
  });
  const meshes = seats.map((list, id) => {
    const pickd = list.filter((s) => s[4] || r() < Q.crowd), n = pickd.length, m = new THREE.InstancedMesh(geo.clone(), mat, n), col = new Float32Array(n * 3), ski = new Float32Array(n * 3), rr = new Float32Array(n * 4), mt = new THREE.Matrix4(), c = new THREE.Color();
    pickd.forEach((s, i) => { mt.makeTranslation(s[0], s[1], s[2]); mt.elements[5] = s[3]; m.setMatrixAt(i, mt); const away = id === 7 || (id === 3 && s[2] < -4), k = away ? B : A, q = r(), team = q < 0.46; c.set(s[4] ? '#20242e' : q < 0.31 ? k.a : q < 0.46 ? (hexDist(k.a, k.b) > 80 ? k.b : k.a) : pal[floor(r() * pal.length)]); const v = 0.7 + r() * 0.5; col[i * 3] = c.r * v; col[i * 3 + 1] = c.g * v; col[i * 3 + 2] = c.b * v; rr[i * 4] = r(); const vr = r() * 0.999; rr[i * 4 + 1] = vr; ski.set(SKR[floor(vr * 8)][floor(r() * 2)], i * 3); rr[i * 4 + 2] = r(); rr[i * 4 + 3] = s[4] ? 3 : team || r() < 0.7 ? (away ? 1 : 0) : 2; });
    m.geometry.setAttribute('iCol', new THREE.InstancedBufferAttribute(col, 3)); m.geometry.setAttribute('iSkin', new THREE.InstancedBufferAttribute(ski, 3)); m.geometry.setAttribute('iR', new THREE.InstancedBufferAttribute(rr, 4)); m.computeBoundingSphere(); m.boundingSphere.radius += 3; m.matrixAutoUpdate = false; G.add(m); return m;
  });
  return { meshes, U, count: meshes.reduce((a, m) => a + m.count, 0) };
}
function buildFlashes(G, seats) {
  const r = mulberry(9), p = [], a = []; for (let i = 0; i < 260; i++) { const l = seats[floor(r() * 8)], s = l[floor(r() * l.length)]; if (!s) continue; p.push(s[0], s[1] + 1, s[2]); a.push(r() * 100); } const g = new THREE.BufferGeometry(); g.setAttribute('position', new THREE.Float32BufferAttribute(p, 3)); g.setAttribute('aS', new THREE.Float32BufferAttribute(a, 1));
  const U = { uT: { value: 0 }, uA: { value: 0.3 }, uP: { value: 1 } }, m = new THREE.Points(g, new THREE.ShaderMaterial({ uniforms: U, transparent: true, depthWrite: false, blending: THREE.AdditiveBlending, vertexShader: 'attribute float aS; uniform float uT, uA, uP; varying float vA; void main(){ float t = floor(uT * 9.0 + aS), h = fract(sin(t * 12.9898 + aS * 78.233) * 43758.5453); vA = step(1.0 - 0.022 * uA, h); vec4 mv = modelViewMatrix * vec4(position, 1.0); gl_Position = projectionMatrix * mv; gl_PointSize = vA * uP * 420.0 / -mv.z; }', fragmentShader: 'varying float vA; void main(){ vec2 q = gl_PointCoord - 0.5; float d = length(q), s = exp(-d * d * 60.0) * 3.0 + exp(-abs(q.x) * 40.0) * exp(-abs(q.y) * 8.0) + exp(-abs(q.y) * 40.0) * exp(-abs(q.x) * 8.0); gl_FragColor = vec4(vec3(0.9, 0.95, 1.0) * s * vA, 1.0); }' })); m.frustumCulled = false; G.add(m); return U;
}

/* ---- Goals, poles, nets, corner flags ---- */
function buildGoals(G, Q) {
  const o = new THREE.Object3D(), up = new THREE.Vector3(0, 1, 0), list = [], add = (a, b, r, c) => list.push([new THREE.Vector3(...a), new THREE.Vector3(...b), r, c]); const { L, W, gw, gh, gd, gt } = P, white = '#ffffff', grey = '#8d96a5';
  for (const s of [-1, 1]) { const x = s * (L / 2 - POST_R), z = gw / 2 + POST_R; add([x, 0, -z], [x, gh + POST_R * 2, -z], POST_R, white); add([x, 0, z], [x, gh + POST_R * 2, z], POST_R, white); add([x, gh + POST_R, -z], [x, gh + POST_R, z], POST_R, white); for (const q of [-1, 1]) { add([x + s * gt, gh, q * gw / 2], [x + s * gd, 0, q * gw / 2], 0.022, grey); add([x, gh + POST_R, q * z], [x + s * gt, gh, q * gw / 2], 0.018, grey); add([x, 0.02, q * z], [x + s * gd, 0.02, q * gw / 2], 0.02, grey); } add([x + s * gd, 0.02, -gw / 2], [x + s * gd, 0.02, gw / 2], 0.02, grey); for (const q of [-1, 1]) add([s * L / 2, 0, q * W / 2], [s * L / 2, 1.5, q * W / 2], 0.02, '#f7f3d0'); }
  const m = new THREE.InstancedMesh(new THREE.CylinderGeometry(1, 1, 1, Q.tier > 1 ? 14 : 8), Q.tier > 0 ? new THREE.MeshStandardMaterial({ roughness: 0.32, metalness: 0.05, envMapIntensity: 1.1 }) : new THREE.MeshLambertMaterial(), list.length), c = new THREE.Color(), d = new THREE.Vector3();
  list.forEach(([a, b, r, k], i) => { d.subVectors(b, a); const l = d.length(); o.position.addVectors(a, b).multiplyScalar(0.5); o.quaternion.setFromUnitVectors(up, d.normalize()); o.scale.set(r, l, r); o.updateMatrix(); m.setMatrixAt(i, o.matrix); m.setColorAt(i, c.set(k)); }); m.castShadow = true; m.frustumCulled = false; G.add(m);
  const tex = makeNetTex(Q.aniso), nets = [-1, 1].map((s) => { const n = new GoalNet(s), g = new THREE.BufferGeometry(), a = (n.sync(), new THREE.BufferAttribute(n.draw, 3)); a.setUsage(THREE.DynamicDrawUsage); g.setAttribute('position', a); const uv = n.uv.slice(); for (let i = 0; i < uv.length; i++) uv[i] /= 0.135; g.setAttribute('uv', new THREE.BufferAttribute(uv, 2)); g.setIndex(new THREE.BufferAttribute(n.index, 1)); g.boundingSphere = new THREE.Sphere(new THREE.Vector3(s * (L / 2 + 1), 1.2, 0), 6); const me = new THREE.Mesh(g, new THREE.MeshBasicMaterial({ map: tex, transparent: true, opacity: 0.82, side: THREE.DoubleSide, depthWrite: false, color: new THREE.Color(0.78, 0.82, 0.88) })); me.renderOrder = 3; G.add(me); n.mesh = me; const dm = n.solid = new THREE.Mesh(g, new THREE.MeshBasicMaterial({ map: tex, alphaTest: 0.35, side: THREE.DoubleSide, colorWrite: false })); dm.renderOrder = 4; dm.visible = false; G.add(dm); return n; });
  return { frame: m, nets };
}
function buildFlags(G) {
  const U = { uT: { value: 0 }, uC: { value: new THREE.Color(M.teams[0].kit.a) } }, g = new THREE.PlaneGeometry(0.46, 0.34, 8, 3); g.translate(0.23, 0, 0); const m = new THREE.InstancedMesh(g, new THREE.ShaderMaterial({ uniforms: U, side: THREE.DoubleSide, vertexShader: 'uniform float uT; varying float vL; varying vec2 vUv; void main(){ vUv = uv; vec3 p = position; float a = p.x / 0.46, t = uT * 9.0 + instanceMatrix[3].x; p.z += sin(t - a * 6.0) * 0.07 * a; p.y += cos(t * 0.8 - a * 4.0) * 0.025 * a - a * a * 0.05; vL = 0.62 + 0.38 * cos(t - a * 6.0); gl_Position = projectionMatrix * modelViewMatrix * instanceMatrix * vec4(p, 1.0); }', fragmentShader: 'uniform vec3 uC; varying float vL; varying vec2 vUv; void main(){ vec3 c = mix(uC, vec3(0.95), step(0.5, abs(fract(vUv.x + vUv.y) - 0.5) * 2.0) * 0.0); gl_FragColor = vec4(c * vL * 1.1, 1.0);\n#include <tonemapping_fragment>\n#include <colorspace_fragment>\n}' }), 4), o = new THREE.Object3D(); let i = 0;
  for (const s of [-1, 1]) for (const q of [-1, 1]) { o.position.set(s * P.L / 2, 1.33, q * P.W / 2); o.rotation.y = 0.5; o.updateMatrix(); m.setMatrixAt(i++, o.matrix); } m.frustumCulled = false; G.add(m); return U;
}
function buildSky(G) {
  const U = { uT: { value: 0 } }, m = new THREE.Mesh(new THREE.SphereGeometry(420, 32, 16), new THREE.ShaderMaterial({ side: THREE.BackSide, depthWrite: false, uniforms: U, defines: { NOISE_OCT: 4 }, vertexShader: 'varying vec3 vD; void main(){ vD = position; vec4 p = projectionMatrix * modelViewMatrix * vec4(position, 1.0); gl_Position = p.xyww; }', fragmentShader: `uniform float uT; varying vec3 vD; ${GLSL_NOISE}
    void main(){ vec3 d = normalize(vD); float e = max(d.y, 0.0), k = exp(-e * 4.2); vec3 c = mix(vec3(0.006, 0.01, 0.028), vec3(0.075, 0.08, 0.125), k); vec2 q = d.xz / (e + 0.18); float n = fbm3(vec3(q * 0.9 + uT * 0.004, uT * 0.006)); c += vec3(0.075, 0.08, 0.105) * smoothstep(-0.15, 0.75, n) * smoothstep(0.02, 0.3, e) * (0.35 + k); gl_FragColor = vec4(c, 1.0);
      #include <tonemapping_fragment>
      #include <colorspace_fragment>
    }` })); m.renderOrder = -10; m.frustumCulled = false; G.add(m); return U;
}

/* ---- Volumetric floodlight shafts: additive cones with drifting 3D haze, Fresnel edges and depth fade ---- */
function buildBeams(Q) {
  const g = new THREE.CylinderGeometry(1, 1, 1, Q.tier > 1 ? 28 : 16, 6, true), src = [], dst = [], rad = []; TOWERS.forEach((T) => { for (const [fx0, fz0, r1] of [[0.3, 0.22, 13], [-0.18, -0.1, 16]]) { src.push(T.x, T.y, T.z); dst.push(T.x * fx0, -4, T.z * fz0); rad.push(2.6, r1); } });
  const ig = new THREE.InstancedBufferGeometry(); ig.index = g.index; ig.setAttribute('position', g.attributes.position); ig.setAttribute('aA', new THREE.InstancedBufferAttribute(new Float32Array(src), 3)); ig.setAttribute('aB', new THREE.InstancedBufferAttribute(new Float32Array(dst), 3)); ig.setAttribute('aR', new THREE.InstancedBufferAttribute(new Float32Array(rad), 2)); ig.instanceCount = 8;
  const U = { uT: { value: 0 }, uI: { value: 1 }, tDepth: { value: null }, uRes: { value: new THREE.Vector2(1, 1) }, uNF: { value: new THREE.Vector2(0.5, 900) }, uSoft: { value: 0 } };
  const mat = new THREE.ShaderMaterial({
    uniforms: U, transparent: true, depthWrite: false, depthTest: true, side: THREE.DoubleSide, blending: THREE.AdditiveBlending, defines: { NOISE_OCT: Q.tier > 2 ? 3 : 2, ...(Q.tier > 0 ? { HAZE: 1 } : {}) },
    vertexShader: 'attribute vec3 aA, aB; attribute vec2 aR; varying vec3 vW, vN; varying float vH; void main(){ float h = 0.5 - position.y; vec3 ax = normalize(aB - aA), u = normalize(cross(ax, vec3(0.0, 1.0, 0.0))), v = cross(u, ax); float r = mix(aR.x, aR.y, h); vec3 n = u * position.x + v * position.z; vW = mix(aA, aB, h) + n * r; vN = n; vH = h; gl_Position = projectionMatrix * viewMatrix * vec4(vW, 1.0); }',
    fragmentShader: `uniform float uT, uI, uSoft; uniform sampler2D tDepth; uniform vec2 uRes, uNF; varying vec3 vW, vN; varying float vH; ${GLSL_NOISE}
      void main(){ vec3 V = cameraPosition - vW; float D = length(V); V /= D; float f = abs(dot(normalize(vN), V)); f = f * f * (3.0 - 2.0 * f); float al = exp(-vH * 2.1) * smoothstep(0.0, 0.02, vH) * (1.0 - smoothstep(0.7, 1.0, vH)), n = 1.0;
        #ifdef HAZE
          n = 0.8 + 0.5 * fbm3(vW * 0.055 + vec3(uT * 0.11, -uT * 0.035, uT * 0.07));
        #endif
        float a = f * al * max(n, 0.0) * smoothstep(4.0, 34.0, D) * smoothstep(9.0, 33.0, vW.y);
        if (uSoft > 0.5) { float z = texture2D(tDepth, gl_FragCoord.xy / uRes).x * 2.0 - 1.0, sz = 2.0 * uNF.x * uNF.y / (uNF.y + uNF.x - z * (uNF.y - uNF.x)), mz = 2.0 * uNF.x * uNF.y / (uNF.y + uNF.x - (gl_FragCoord.z * 2.0 - 1.0) * (uNF.y - uNF.x)); a *= clamp((sz - mz) / 9.0, 0.0, 1.0); }
        gl_FragColor = vec4(vec3(0.62, 0.74, 1.0) * a * uI, 1.0);
        #include <tonemapping_fragment>
        #include <colorspace_fragment>
      }`,
  });
  const m = new THREE.Mesh(ig, mat); m.frustumCulled = false; m.renderOrder = 6; return { mesh: m, U };
}
/* ============================================================
   5. BALL & NET PHYSICS
   ============================================================ */
const GRAV = 9.81, BR = 0.11, POST_R = 0.06;
const PHYS = { wet: 1, magnus: 0.0064 };

/* Drag coefficient drops as the airflow turns turbulent, which is why hard shots carry and slow lobs die. */
const dragK = (sp) => 0.0532 * lerp(0.44, 0.19, smooth(8, 19, sp));

const ball = {
  x: 0, y: BR, z: 0, vx: 0, vy: 0, vz: 0, wx: 0, wy: 0, wz: 0,
  q: [0, 0, 0, 1], inGoal: 0, owner: null, held: null, last: null, lastTeam: 0, still: 0, bounces: 0,
  set(x, y, z) { this.x = x; this.y = y; this.z = z; this.vx = this.vy = this.vz = this.wx = this.wy = this.wz = 0; this.inGoal = 0; },
};

function flyStep(b, h) {
  const sp = hypot(b.vx, b.vy, b.vz), kd = dragK(sp) * sp, km = PHYS.magnus;
  const ax = -kd * b.vx + km * (b.wy * b.vz - b.wz * b.vy);
  const ay = -kd * b.vy + km * (b.wz * b.vx - b.wx * b.vz) - GRAV;
  const az = -kd * b.vz + km * (b.wx * b.vy - b.wy * b.vx);
  b.vx += ax * h; b.vy += ay * h; b.vz += az * h;
  b.x += b.vx * h; b.y += b.vy * h; b.z += b.vz * h;
  const dk = 1 - 0.22 * h; b.wx *= dk; b.wy *= dk; b.wz *= dk;
}
/* Rolling resistance on wet turf, plus sliding friction until spin matches ground speed. */
function rollStep(b, h) {
  const ux = b.vx + b.wz * BR, uz = b.vz - b.wx * BR, us = hypot(ux, uz);
  if (us > 0.12) {
    const mu = (PHYS.wet ? 0.3 : 0.42) * GRAV * h, j = min(mu, us * 0.4), k = j / us;
    b.vx -= ux * k; b.vz -= uz * k; b.wx += 1.5 * k * uz / BR; b.wz -= 1.5 * k * ux / BR;
  } else { b.wx = b.vz / BR; b.wz = -b.vx / BR; }
  const sp = hypot(b.vx, b.vz);
  if (sp > 0) {
    const dec = (PHYS.wet ? 0.62 : 0.85) + 0.045 * sp + dragK(sp) * sp * sp, ns = max(0, sp - dec * h), k = ns / sp;
    b.vx *= k; b.vz *= k;
  }
  b.wy *= 1 - 1.6 * h;
  b.x += b.vx * h; b.z += b.vz * h; b.y = BR; b.vy = 0;
}
function bounce(b) {
  const vn = -b.vy;
  let e = (PHYS.wet ? 0.56 : 0.62) - 0.011 * vn; if (e < 0.25) e = 0.25;
  const ux = b.vx + b.wz * BR, uz = b.vz - b.wx * BR, us = hypot(ux, uz);
  if (us > 1e-4) {
    const j = min((PHYS.wet ? 0.3 : 0.45) * (1 + e) * vn, us * 0.4), k = j / us;
    b.vx -= ux * k; b.vz -= uz * k; b.wx += 1.5 * k * uz / BR; b.wz -= 1.5 * k * ux / BR;
  }
  b.y = BR; b.vy = vn * e; if (b.vy < 0.55) b.vy = 0;
  return vn;
}
/* One physics tick with no goal collisions: shared by live play, prediction and the kick solvers. */
function freeStep(b, h) {
  if (b.y <= BR + 0.001 && b.vy <= 0) { if (b.vy < -0.55) { return bounce(b); } rollStep(b, h); return 0; }
  flyStep(b, h);
  if (b.y < BR) return bounce(b);
  return 0;
}

function postHit(b, ax, ay, az, bx, by, bz) {
  const dx = bx - ax, dy = by - ay, dz = bz - az, L2 = dx * dx + dy * dy + dz * dz;
  const t = sat(((b.x - ax) * dx + (b.y - ay) * dy + (b.z - az) * dz) / L2);
  let nx = b.x - (ax + dx * t), ny = b.y - (ay + dy * t), nz = b.z - (az + dz * t);
  const d = hypot(nx, ny, nz), R = BR + POST_R;
  if (d >= R || d < 1e-5) return 0;
  nx /= d; ny /= d; nz /= d;
  b.x += nx * (R - d); b.y += ny * (R - d); b.z += nz * (R - d);
  const vn = b.vx * nx + b.vy * ny + b.vz * nz;
  if (vn >= 0) return 0;
  const j = -(1 + 0.68) * vn;
  b.vx += nx * j; b.vy += ny * j; b.vz += nz * j;
  b.wx += (rnd() - 0.5) * 10; b.wy += (nx * b.vz - nz * b.vx) * 0.6; b.wz += (rnd() - 0.5) * 10;
  return -vn;
}
/* Woodwork cylinders and the soft net volume for one goal (s = -1 or +1). */
function goalCollide(b, s, h) {
  const gx = s * (P.L / 2 - POST_R), hz = P.gw / 2 + POST_R, top = P.gh + POST_R;
  if (abs(b.x - gx) < 0.6) {
    let hit = postHit(b, gx, 0, -hz, gx, top, -hz) || postHit(b, gx, 0, hz, gx, top, hz) || postHit(b, gx, top, -hz, gx, top, hz);
    if (hit > 1) Bus.emit('post', { x: b.x, y: b.y, z: b.z, v: hit, side: s });
  }
  const d = (b.x * s) - P.L / 2;                         // depth behind the goal line
  if (d < -0.3 || d > P.gd + 1.4 || abs(b.z) > hz + 1.2 || b.y > top + 1.2) { if (d < -0.3 && b.inGoal === s) b.inGoal = 0; return; }
  if (d < 0.25 && d > -0.05 && abs(b.z) < P.gw / 2 && b.y < P.gh && b.vx * s > 0) b.inGoal = s;
  const slope = (P.gd - P.gt) / P.gh, nl = hypot(1, slope), bnx = 1 / nl, bny = slope / nl;
  const back = (d - P.gd) * bnx + b.y * bny;             // signed distance to the slanted back panel (+ outside)
  const topD = b.y - P.gh, side = abs(b.z) - P.gw / 2, sz = sign(b.z) || 1;
  if (b.inGoal === s) {
    let hit = 0;
    const soak = (pen, nx, ny, nz) => {                  // spring + damper gives the ball a realistic net "catch"
      if (pen <= 0) return;
      const vn = b.vx * nx + b.vy * ny + b.vz * nz, f = ((420 * pen + 520 * pen * pen) * (vn > 0 ? 1 : 0.07) + (vn > 0 ? 9 : 5) * vn) * h;
      b.vx -= nx * f; b.vy -= ny * f; b.vz -= nz * f;
      const td = 1 - 4.5 * h; b.vx *= td; b.vy *= td; b.vz *= td;
      if (vn > 2) hit = max(hit, vn);
    };
    if (d > 0) { soak(back + BR, bnx * s, bny, 0); soak(topD + BR, 0, 1, 0); soak(side + BR, 0, 0, sz); }
    if (hit && !b.netHit) { b.netHit = 1; Bus.emit('net', { x: b.x, y: b.y, z: b.z, v: hit, side: s }); }
  } else if (d > 0 && back < BR && topD < BR && side < BR) {
    const pb = BR - back, pt = BR - topD, ps = BR - side, m = min(pb, pt, ps);
    const push = (nx, ny, nz, pen) => { b.x += nx * pen; b.y += ny * pen; b.z += nz * pen; const vn = b.vx * nx + b.vy * ny + b.vz * nz; if (vn < 0) { if (vn < -2) Bus.emit('net', { x: b.x, y: b.y, z: b.z, v: -vn, side: s, outside: 1 }); const j = -1.18 * vn; b.vx = (b.vx + nx * j) * 0.72; b.vy = (b.vy + ny * j) * 0.72; b.vz = (b.vz + nz * j) * 0.72; } };
    if (m === ps) push(0, 0, sz, ps); else if (m === pt) push(0, 1, 0, pt); else push(bnx * s, bny, 0, pb);
  }
}
/* Live ball: sub-stepped so it never moves more than half its radius per collision test. */
function stepBall(h) {
  const sp = hypot(ball.vx, ball.vy, ball.vz), n = clamp(Math.ceil(sp * h / (BR * 0.5)), 1, 12), dt = h / n;
  const near = abs(ball.x) > P.L / 2 - 2;
  for (let i = 0; i < n; i++) {
    const vn = freeStep(ball, dt);
    if (vn > 1.2) { ball.bounces++; Bus.emit('bounce', { x: ball.x, z: ball.z, v: vn, sp }); }
    if (near) { goalCollide(ball, 1, dt); goalCollide(ball, -1, dt); }
  }
  const w = hypot(ball.wx, ball.wy, ball.wz);
  if (w > 0.01) {
    const a = min(w * h, 1.2) * 0.5, s = sin(a) / w, x = ball.wx * s, y = ball.wy * s, z = ball.wz * s, c = cos(a), q = ball.q;
    const [qx, qy, qz, qw] = q;
    q[0] = c * qx + x * qw + y * qz - z * qy; q[1] = c * qy - x * qz + y * qw + z * qx; q[2] = c * qz + x * qy - y * qx + z * qw; q[3] = c * qw - x * qx - y * qy - z * qz;
    const l = 1 / hypot(q[0], q[1], q[2], q[3]); q[0] *= l; q[1] *= l; q[2] *= l; q[3] *= l;
  }
  if (!ball.inGoal) ball.netHit = 0;
}

/* Forward prediction of a loose ball, sampled every 50 ms. Used by interceptions, keepers and the landing marker. */
const PRED = { n: 84, dt: 0.05, x: new Float32Array(84), y: new Float32Array(84), z: new Float32Array(84), land: -1, stamp: -1 };
const _sb = { x: 0, y: 0, z: 0, vx: 0, vy: 0, vz: 0, wx: 0, wy: 0, wz: 0 };
const copyBall = (o, b) => { o.x = b.x; o.y = b.y; o.z = b.z; o.vx = b.vx; o.vy = b.vy; o.vz = b.vz; o.wx = b.wx; o.wy = b.wy; o.wz = b.wz; return o; };
function predictBall() {
  const b = copyBall(_sb, ball); PRED.land = -1;
  let air = b.y > 0.5 || b.vy > 1.5;
  for (let i = 0; i < PRED.n; i++) {
    PRED.x[i] = b.x; PRED.y[i] = b.y; PRED.z[i] = b.z;
    for (let k = 0; k < 3; k++) { const v = freeStep(b, PRED.dt / 3); if (v > 0 && air && PRED.land < 0) PRED.land = i; }
  }
}

/* ---- Kick solvers: every pass, shot and cross is aimed by simulating the real flight, then correcting ---- */
const _out = { vx: 0, vy: 0, vz: 0, wx: 0, wy: 0, wz: 0, t: 0 };
/* Launch speed for a rolling pass that covers D metres and arrives at va: integrated backwards from arrival. */
function rollSpeed(D, va) { let v = va, s = 0, t = 0; const h = 0.02; while (s < D && t < 6) { v += ((PHYS.wet ? 0.62 : 0.85) + 0.045 * v + dragK(v) * v * v) * h; s += v * h; t += h; } _out.t = t; return min(v, 36); }
/* Flat or driven strike at speed v0 that passes through (tx,ty,tz), with side and top spin already accounted for. */
function solveStrike(bx, by, bz, tx, ty, tz, v0, side, topspin) {
  const dx = tx - bx, dz = tz - bz, D = max(0.5, hypot(dx, dz)), ux = dx / D, uz = dz / D;
  let yaw = 0, pitch = atan2(ty - by + 0.5 * GRAV * (D / v0) * (D / v0), D), best = null, bestE = 1e9;
  pitch = clamp(pitch, -0.2, 0.9);
  for (let it = 0; it < 8; it++) {
    const cy = cos(yaw), sy = sin(yaw), dirx = ux * cy - uz * sy, dirz = uz * cy + ux * sy, cp = cos(pitch), vh = v0 * cp;
    const b = _sb; b.x = bx; b.y = max(by, BR + 0.002); b.z = bz; b.vx = dirx * vh; b.vy = v0 * sin(pitch); b.vz = dirz * vh;
    b.wx = dirz * topspin; b.wy = side; b.wz = -dirx * topspin;
    const w = [b.vx, b.vy, b.vz, b.wx, b.wy, b.wz];
    let t = 0, al = 0, la = 0, pal = 0, pla = 0, py = b.y;
    while (t < 4) { pal = al; pla = la; py = b.y; freeStep(b, 0.01); t += 0.01; al = (b.x - bx) * ux + (b.z - bz) * uz; la = -(b.x - bx) * uz + (b.z - bz) * ux; if (al >= D || hypot(b.vx, b.vz) < 0.4) break; }
    const f = al > pal ? sat((D - pal) / (al - pal)) : 1, yy = lerp(py, b.y, f), ll = lerp(pla, la, f);
    const eY = ty - yy, eL = -ll, e = hypot(eY, eL) + (al < D ? (D - al) * 2 : 0);
    if (e < bestE) { bestE = e; best = w; best.t = t; }
    if (e < 0.03) break;
    pitch = clamp(pitch + (al < D ? 0.05 : eY / D * 0.95), -0.25, 1.0); yaw += eL / D;
  }
  [_out.vx, _out.vy, _out.vz, _out.wx, _out.wy, _out.wz] = best; _out.t = best.t; _out.err = bestE;
  return _out;
}
/* Lofted ball at a fixed launch angle that comes down through height hy exactly D metres away. */
function solveLoft(bx, by, bz, tx, tz, hy, ang, side, backspin) {
  const dx = tx - bx, dz = tz - bz, D = max(1, hypot(dx, dz)), ux = dx / D, uz = dz / D;
  let v = sqrt(GRAV * D / max(0.2, sin(2 * ang))) * 1.12, yaw = 0, t = 0;
  for (let it = 0; it < 9; it++) {
    const cy = cos(yaw), sy = sin(yaw), dirx = ux * cy - uz * sy, dirz = uz * cy + ux * sy, b = _sb;
    b.x = bx; b.y = max(by, BR + 0.002); b.z = bz; b.vx = dirx * v * cos(ang); b.vy = v * sin(ang); b.vz = dirz * v * cos(ang);
    b.wx = -dirz * backspin; b.wy = side; b.wz = dirx * backspin;
    _out.vx = b.vx; _out.vy = b.vy; _out.vz = b.vz; _out.wx = b.wx; _out.wy = b.wy; _out.wz = b.wz;
    t = 0; while (t < 6) { flyStep(b, 0.0125); t += 0.0125; if (b.vy < 0 && b.y <= hy) break; }
    const al = (b.x - bx) * ux + (b.z - bz) * uz, la = -(b.x - bx) * uz + (b.z - bz) * ux;
    if (abs(al - D) < 0.12 && abs(la) < 0.12) break;
    v = clamp(v * sqrt(D / max(0.5, al)), 4, 38); yaw -= la / D;
  }
  _out.t = t;
  return _out;
}

/* ---- Goal net: a Verlet cloth pinned to the frame, pushed by the ball and settling on its own ---- */
class GoalNet {
  constructor(side) {
    this.side = side;
    const nz = 26, nt = 4, nb = 9, { gw, gh, gd, gt } = P;
    const pts = [], pin = [], uv = [], idx = [], links = [], key = new Map(), rv = [];
    const node = (d, y, z, pinned, u, v) => {
      const k = `${d.toFixed(3)},${y.toFixed(3)},${z.toFixed(3)}`;
      if (key.has(k)) { const i = key.get(k); if (pinned) pin[i] = 1; rv.push(i); uv.push(u, v); return i; }
      const i = pts.length / 3; pts.push(side * (P.L / 2 - POST_R + d), y, z); pin.push(pinned ? 1 : 0); uv.push(u, v); rv.push(i); key.set(k, i); return i;
    };
    const link = (a, b) => { if (a !== b) links.push(a, b); };
    const quad = (g, r, c) => { const v0 = rv.length - r * c; for (let i = 0; i < r - 1; i++) for (let j = 0; j < c - 1; j++) { const a = v0 + i * c + j; idx.push(a, a + c, a + 1, a + 1, a + c, a + c + 1); } for (let i = 0; i < r; i++) for (let j = 0; j < c; j++) { if (j < c - 1) link(g[i * c + j], g[i * c + j + 1]); if (i < r - 1) link(g[i * c + j], g[(i + 1) * c + j]); } };
    const sheet = [], backLen = hypot(gh, gd - gt);
    for (let i = 0; i <= nt + nb; i++) for (let j = 0; j <= nz; j++) {
      const z = -gw / 2 + gw * j / nz, edge = j === 0 || j === nz; let d, y, v;
      if (i <= nt) { d = gt * i / nt; y = gh; v = d; } else { const f = (i - nt) / nb; d = lerp(gt, gd, f); y = gh * (1 - f); v = gt + backLen * f; }
      sheet.push(node(d, y, z, i === 0 || i === nt + nb || (edge && i === nt), z, v));
    }
    quad(sheet, nt + nb + 1, nz + 1);
    for (const sz of [-1, 1]) {
      const g = [];
      for (let i = 0; i <= nb; i++) for (let j = 0; j <= nt; j++) { const f = i / nb, y = gh * (1 - f), dm = lerp(gt, gd, f), d = dm * j / nt; g.push(node(d, y, sz * gw / 2, j === 0 || i === nb, d, y)); }
      quad(g, nb + 1, nt + 1);
    }
    this.n = pts.length / 3; this.pos = new Float32Array(pts); this.prev = new Float32Array(pts); this.rest = new Float32Array(pts);
    this.pin = new Uint8Array(pin); this.uv = new Float32Array(uv); this.index = new Uint16Array(idx); this.links = new Uint16Array(links); this.rv = new Uint16Array(rv); this.draw = new Float32Array(rv.length * 3);   // panels keep their own UVs, so drawn vertices map onto shared cloth nodes
    this.len = new Float32Array(links.length / 2);
    for (let i = 0; i < this.len.length; i++) { const a = links[i * 2] * 3, b = links[i * 2 + 1] * 3; this.len[i] = hypot(pts[a] - pts[b], pts[a + 1] - pts[b + 1], pts[a + 2] - pts[b + 2]) * 1.05; }
    this.awake = 2.5; this.wind = 0;
    for (let i = 0; i < 90; i++) this.step(1 / 60, null);
    this.awake = 0; this.dirty = true;
  }
  sync() { const d = this.draw, p = this.pos, v = this.rv; for (let i = 0; i < v.length; i++) { const o = v[i] * 3; d[i * 3] = p[o]; d[i * 3 + 1] = p[o + 1]; d[i * 3 + 2] = p[o + 2]; } }
  kick(x, y, z, v) {                                        // ripple radiating from an impact
    this.awake = 3; const p = this.pos, q = this.prev, dx = this.side * v * 0.0032;
    for (let i = 0; i < this.n; i++) { if (this.pin[i]) continue; const o = i * 3, d = hypot(p[o] - x, p[o + 1] - y, p[o + 2] - z), w = exp(-d * d * 1.4); q[o] -= dx * w; }
  }
  wrap(b) {                                                 // drape the cloth over the ball along the panel it is pressing
    const p = this.pos, pin = this.pin, s = this.side, rr = 0.42, inside = b.inGoal === s;
    const d = b.x * s - P.L / 2, sl = (P.gd - P.gt) / P.gh, nl = hypot(1, sl);
    const pb = ((d - P.gd) + b.y * sl) / nl, pt = b.y - P.gh, ps = abs(b.z) - P.gw / 2, m = max(pb, pt, ps);
    if (m < -0.45 || m > 1.6 || d < 0) return;
    let nx = 0, ny = 0, nz = 0; if (m === pb) { nx = s / nl; ny = sl / nl; } else if (m === pt) ny = 1; else nz = sign(b.z);
    if (!inside) { nx = -nx; ny = -ny; nz = -nz; }
    for (let i = 0; i < this.n; i++) {
      if (pin[i]) continue; const o = i * 3, dx = p[o] - b.x, dy = p[o + 1] - b.y, dz = p[o + 2] - b.z, a = dx * nx + dy * ny + dz * nz;
      const lx = dx - nx * a, ly = dy - ny * a, lz = dz - nz * a, l2 = lx * lx + ly * ly + lz * lz; if (l2 > rr * rr) continue;
      const need = BR + 0.03 - l2 * 0.9; if (a < need && a > -1.4) { const k = need - a; p[o] += nx * k; p[o + 1] += ny * k; p[o + 2] += nz * k; }
    }
  }
  step(dt, b) {
    if (b && abs(b.x - this.side * (P.L / 2 + 1)) < 2.6 && abs(b.z) < P.gw / 2 + 1 && b.y < P.gh + 1) this.awake = max(this.awake, 1.2);
    if (this.awake <= 0) return false;
    this.awake -= dt;
    const p = this.pos, q = this.prev, r = this.rest, n = this.n, g = -GRAV * dt * dt * 0.55, dk = 0.975;
    for (let i = 0; i < n; i++) {
      if (this.pin[i]) continue; const o = i * 3;
      for (let a = 0; a < 3; a++) { const c = p[o + a], v = (c - q[o + a]) * dk; q[o + a] = c; p[o + a] = c + v + (r[o + a] - c) * 0.004 + (a === 1 ? g : 0); }
    }
    const L = this.links, R = this.len, pin = this.pin;
    for (let it = 0; it < 3; it++) {
      for (let i = 0, m = R.length; i < m; i++) {
        const a = L[i * 2], c = L[i * 2 + 1], ao = a * 3, co = c * 3, dx = p[co] - p[ao], dy = p[co + 1] - p[ao + 1], dz = p[co + 2] - p[ao + 2], d = hypot(dx, dy, dz);
        if (d <= R[i]) continue;                            // rope only resists stretching
        const k = (d - R[i]) / d * 0.8, wa = pin[a] ? 0 : pin[c] ? 1 : 0.5, wc = pin[c] ? 0 : pin[a] ? 1 : 0.5;
        p[ao] += dx * k * wa; p[ao + 1] += dy * k * wa; p[ao + 2] += dz * k * wa; p[co] -= dx * k * wc; p[co + 1] -= dy * k * wc; p[co + 2] -= dz * k * wc;
      }
      if (b) this.wrap(b);
    }
    this.dirty = true;
    return true;
  }
}
/* ============================================================
   6. CLUBS, LEAGUES, PLAYERS & FORMATIONS (all fictional)
   ============================================================ */
/* Kit = [shirt, second colour, pattern, shorts, socks, numbers]. Patterns: 0 plain, 1 stripes, 2 hoops, 3 sash, 4 halves, 5 contrast sleeves, 6 chest band, 7 gradient.
   Crest = [shape 0-5, field 0-7, symbol]. A missing away kit is worked out from the home colours. */
const CLUBS = [
  ['AUR', 'Aurora City', 84, '4-3-3', 0.65, [0, 0, 'star'], ['#c8102e', '#7d0a1e', 7, '#f4f4f4', '#c8102e', '#ffffff'], ['#f2f2f0', '#c8102e', 6, '#15171c', '#f2f2f0', '#c8102e'], '#e7c51d', 'NORTHLINE'],
  ['MER', 'Port Meridian', 83, '4-2-3-1', 0.45, [1, 1, 'anchor'], ['#1750b8', '#eef2f8', 1, '#0f2f7a', '#1750b8', '#ffe14d'], ['#ffd21f', '#1750b8', 5, '#1750b8', '#ffd21f', '#11307c'], '#22b573', 'HARBOR+'],
  ['CAS', 'Real Castellan', 86, '4-3-3', 0.55, [2, 2, 'crown'], ['#f5f5f2', '#c9a24a', 0, '#f5f5f2', '#f5f5f2', '#232a55'], ['#262b5c', '#c9a24a', 3, '#262b5c', '#262b5c', '#f0d07a'], '#ff7a1a', 'ORIENTE'],
  ['VAL', 'Inter Valdora', 82, '3-5-2', 0.30, [0, 3, 'ball'], ['#141518', '#1b6fd0', 1, '#141518', '#141518', '#ffffff'], ['#e9eef4', '#1b6fd0', 3, '#e9eef4', '#e9eef4', '#13161c'], '#d92f7f', 'VOLTAIC'],
  ['RWU', 'Redwick United', 81, '4-4-2', 0.45, [1, 0, 'hammer'], ['#8a1538', '#7cc3ea', 5, '#ffffff', '#7cc3ea', '#ffffff'], ['#0e1b33', '#7cc3ea', 6, '#0e1b33', '#0e1b33', '#7cc3ea'], '#b7e000', 'IRONBREW'],
  ['NOR', 'Nordhavn FK', 80, '5-3-2', 0.20, [2, 1, 'ship'], ['#0b8a55', '#ffffff', 2, '#ffffff', '#0b8a55', '#0a2c1e'], ['#23272e', '#19c37d', 7, '#23272e', '#23272e', '#19c37d'], '#7a3ff2', 'FJORDNET'],
  ['SAK', 'Sakura Athletic', 81, '4-2-3-1', 0.70, [3, 2, 'flower'], ['#f39ab8', '#1c1c22', 4, '#1c1c22', '#1c1c22', '#ffffff'], ['#fdfdfd', '#f39ab8', 2, '#fdfdfd', '#fdfdfd', '#1c1c22'], '#13b8c8', 'KOMOREBI'],
  ['EST', 'Estrela do Sul', 83, '4-3-3', 0.50, [1, 3, 'sun'], ['#ffcc00', '#0a7d3b', 5, '#1b4fb0', '#ffffff', '#0a5c2c'], ['#1b4fb0', '#ffcc00', 6, '#ffffff', '#1b4fb0', '#ffffff'], '#8f98a3', 'TROPIX'],
  /* Albion */
  ['KGM', 'Kingsmere Rovers', 86, '4-3-3', 0.72, [0, 4, 'crown'], ['#7fc4ea', '#ffffff', 0, '#ffffff', '#7fc4ea', '#12305c'], null, '#ff8a1f', 'AEROLUX'],
  ['THW', 'Thornwick Athletic', 82, '4-2-3-1', 0.58, [4, 2, 'castle'], ['#d3121f', '#f6f6f4', 5, '#f6f6f4', '#d3121f', '#ffffff'], ['#0d1b3a', '#ffd23a', 6, '#0d1b3a', '#0d1b3a', '#ffd23a'], '#2bc48a', 'SKYBRIDGE'],
  ['CSB', 'Castlebridge City', 80, '3-5-2', 0.50, [2, 5, 'castle'], ['#123c9c', '#0b2566', 7, '#123c9c', '#ffffff', '#ffffff'], ['#f3f0e2', '#123c9c', 3, '#f3f0e2', '#123c9c', '#123c9c'], '#ffb400', 'BLUEPEAK'],
  ['NGU', 'Northgate Union', 80, '4-4-2', 0.60, [1, 1, 'bird'], ['#17181b', '#f4f4f4', 1, '#17181b', '#17181b', '#ffd23a'], null, '#33b1e8', 'TYNECOAL'],
  ['HOL', 'Hollowgate FC', 78, '4-3-3', 0.40, [3, 0, 'key'], ['#6b1fa8', '#ffffff', 0, '#ffffff', '#6b1fa8', '#ffffff'], ['#f0f0f3', '#6b1fa8', 1, '#6b1fa8', '#f0f0f3', '#6b1fa8'], '#c9e000', 'LOCKWELL'],
  ['ASH', 'Ashcombe Albion', 78, '4-2-3-1', 0.45, [0, 6, 'tree'], ['#f4f4f0', '#1552b0', 1, '#1552b0', '#f4f4f0', '#0c2f6e'], ['#ffcf24', '#1552b0', 0, '#1552b0', '#ffcf24', '#0c2f6e'], '#e0452f', 'OAKFIELD'],
  ['BLK', 'Blackmoor Wanderers', 77, '3-5-2', 0.35, [5, 4, 'moon'], ['#f29a1d', '#17181b', 0, '#17181b', '#f29a1d', '#17181b'], null, '#28a7d8', 'NIGHTJAR'],
  ['LAR', 'Larkmoor Rangers', 77, '4-3-3', 0.55, [2, 6, 'bird'], ['#1b57c9', '#f6f6f6', 2, '#f6f6f6', '#1b57c9', '#c4142a'], null, '#58c322', 'HEDGEROW'],
  ['SIL', 'Silverbrook United', 76, '4-4-2', 0.42, [1, 5, 'wave'], ['#a5adb8', '#17407d', 5, '#17407d', '#a5adb8', '#17407d'], ['#17407d', '#a5adb8', 3, '#17407d', '#17407d', '#ffffff'], '#f0502d', 'STERLING'],
  ['FAI', 'Fairhaven Mariners', 76, '4-2-3-1', 0.48, [4, 1, 'anchor'], ['#0f7d84', '#f3e9cf', 6, '#0c4f56', '#0f7d84', '#ffffff'], null, '#ff7b2e', 'SALTLINE'],
  ['STX', 'Stonecross Vale', 75, '5-3-2', 0.22, [0, 5, 'cross'], ['#0e6b3a', '#0a4727', 7, '#f3f3f3', '#0e6b3a', '#ffffff'], ['#f3f3f3', '#0e6b3a', 1, '#0e6b3a', '#f3f3f3', '#0e6b3a'], '#ff5ca8', 'QUARRYMAN'],
  ['DUN', 'Dunmere Athletic', 75, '4-4-2', 0.40, [3, 3, 'fish'], ['#e5342b', '#ffffff', 1, '#17181b', '#e5342b', '#17181b'], null, '#46b4f0', 'LOCHSIDE'],
  ['MIL', 'Millhaven Forge', 74, '5-3-2', 0.30, [5, 2, 'hammer'], ['#5d6673', '#ff7a1a', 5, '#23262c', '#5d6673', '#ff7a1a'], ['#ff7a1a', '#23262c', 6, '#23262c', '#ff7a1a', '#23262c'], '#8ce04a', 'FERROCAST'],
  ['EAM', 'Eastmarsh Town', 73, '4-4-2', 0.38, [2, 0, 'bird'], ['#ffd92e', '#0c7a3f', 5, '#0c7a3f', '#ffd92e', '#0c5c30'], null, '#c13bd6', 'FENLAND'],
  ['WEX', 'Wexcombe County', 73, '4-3-3', 0.50, [1, 4, 'wheel'], ['#b01c4b', '#f0c24a', 3, '#f7f4ec', '#b01c4b', '#ffffff'], null, '#3aa0ff', 'CARTWRIGHT'],
  ['BRI', 'Briarwood Park', 72, '4-2-3-1', 0.35, [4, 7, 'tree'], ['#2a8f3c', '#ffffff', 4, '#ffffff', '#2a8f3c', '#0f3d1a'], null, '#ff9f1a', 'GREENWAY'],
  ['QUA', 'Quayside Dynamo', 72, '4-3-3', 0.62, [5, 1, 'bolt'], ['#0e2b5c', '#29c5ff', 6, '#0e2b5c', '#0e2b5c', '#29c5ff'], ['#29c5ff', '#0e2b5c', 0, '#0e2b5c', '#29c5ff', '#0e2b5c'], '#e8e23a', 'DOCKYARD'],
  ['MOO', 'Moorfield Town', 71, '4-4-2', 0.40, [0, 7, 'wheel'], ['#4a2f8f', '#e7c14a', 1, '#ffffff', '#4a2f8f', '#ffffff'], null, '#40c9a2', 'HEATHER'],
  ['OLD', 'Oldcastle Borough', 71, '5-3-2', 0.25, [2, 3, 'castle'], ['#7a1420', '#e9d8a6', 6, '#7a1420', '#e9d8a6', '#ffffff'], null, '#59b8ff', 'RAMPART'],
  ['PIN', 'Pinewater FC', 70, '4-3-3', 0.52, [1, 6, 'tree'], ['#0c5a4a', '#c8f04a', 5, '#0c5a4a', '#0c5a4a', '#ffffff'], null, '#ff6b6b', 'EVERGLADE'],
  ['RAV', 'Ravensholt United', 70, '4-4-2', 0.44, [3, 5, 'bird'], ['#22242b', '#d01f3c', 4, '#22242b', '#d01f3c', '#ffffff'], null, '#ffd12e', 'CORVUS'],
  /* Iberia */
  ['AMV', 'Atl\u00e9tico Monteverde', 84, '4-4-2', 0.60, [0, 1, 'mountain'], ['#cf1b2b', '#ffffff', 1, '#143a8c', '#cf1b2b', '#ffffff'], ['#101a33', '#cf1b2b', 7, '#101a33', '#101a33', '#ffffff'], '#ffb01f', 'SOLARIS'],
  ['ALM', 'Sporting Almendra', 80, '4-3-3', 0.55, [1, 2, 'flower'], ['#0f8a4b', '#ffffff', 2, '#17181b', '#0f8a4b', '#ffffff'], null, '#ff8c1a', 'ALMARA'],
  ['TOR', 'Real Torreluna', 79, '4-2-3-1', 0.42, [2, 4, 'moon'], ['#f4f4f4', '#7a2fb0', 3, '#f4f4f4', '#7a2fb0', '#4c1a73'], ['#4c1a73', '#f4f4f4', 0, '#4c1a73', '#4c1a73', '#ffffff'], '#37c6d0', 'LUMINA'],
  ['CVL', 'Deportivo Caravel', 79, '4-3-3', 0.50, [4, 5, 'ship'], ['#1c6fd6', '#ffffff', 1, '#1c6fd6', '#ffffff', '#0d2f66'], null, '#ffc21f', 'MARE NOSTRA'],
  ['OLV', 'Racing Olivera', 78, '3-5-2', 0.38, [3, 6, 'tree'], ['#7d8f2a', '#f4eedb', 5, '#f4eedb', '#7d8f2a', '#2c330c'], null, '#d6336c', 'OLIVAR'],
  ['SOL', 'CF Solana', 78, '4-2-3-1', 0.62, [5, 0, 'sun'], ['#ff8a1e', '#ffffff', 0, '#ffffff', '#ff8a1e', '#5c2600'], ['#17181b', '#ff8a1e', 6, '#17181b', '#17181b', '#ff8a1e'], '#3cc46b', 'HELIOS'],
  ['MAR', 'Uni\u00f3n Marisma', 77, '5-3-2', 0.24, [1, 7, 'wave'], ['#27a7a0', '#12343b', 2, '#12343b', '#27a7a0', '#ffffff'], null, '#ffd84a', 'SALINAS'],
  ['RIS', 'Atl\u00e9tico Riosol', 76, '4-4-2', 0.45, [0, 3, 'wave'], ['#e2b007', '#a3141f', 1, '#a3141f', '#e2b007', '#5e0a12'], null, '#4aa8ff', 'RIBERA'],
  ['SER', 'Vila Serena', 76, '4-3-3', 0.48, [2, 7, 'bell'], ['#1d7a46', '#d3202e', 4, '#ffffff', '#1d7a46', '#ffffff'], null, '#ffb52e', 'ATLANTICO'],
  ['RMZ', 'Real Montaraz', 75, '4-2-3-1', 0.40, [4, 3, 'mountain'], ['#f2f2ef', '#0b7a4a', 6, '#0b7a4a', '#f2f2ef', '#0b4a2e'], null, '#ff5f3c', 'CUMBRES'],
  ['PRC', 'CD Pe\u00f1aroca', 75, '5-3-2', 0.20, [5, 5, 'castle'], ['#8c1d2f', '#274ea8', 1, '#274ea8', '#274ea8', '#ffd24a'], null, '#9be03b', 'GRANITO'],
  ['CDO', 'Costa Dourada', 74, '4-3-3', 0.58, [1, 5, 'sun'], ['#f0c12b', '#14459c', 7, '#14459c', '#f0c12b', '#14459c'], null, '#e94f8a', 'DOURO'],
  ['ABD', 'CF Alborada', 74, '4-4-2', 0.36, [3, 1, 'bird'], ['#f26d85', '#ffffff', 0, '#26305e', '#f26d85', '#26305e'], null, '#2ec4b6', 'AMANECER'],
  ['GSL', 'Girasol FC', 73, '3-5-2', 0.46, [1, 0, 'flower'], ['#ffd100', '#17181b', 5, '#17181b', '#ffd100', '#17181b'], null, '#7a5cff', 'PIPAS'],
  ['SIE', 'Deportivo Sierra Alta', 73, '4-4-2', 0.34, [2, 5, 'mountain'], ['#2f4a7d', '#ffffff', 6, '#ffffff', '#2f4a7d', '#ffffff'], null, '#ff9d2e', 'NIEVE'],
  ['ENC', 'CD Encina', 72, '4-2-3-1', 0.44, [0, 4, 'tree'], ['#5a7d2f', '#ffffff', 3, '#ffffff', '#5a7d2f', '#ffffff'], null, '#e0457b', 'DEHESA'],
  ['RZF', 'Real Zafiro', 72, '4-3-3', 0.52, [4, 0, 'gem'], ['#1330a8', '#8fd0ff', 7, '#ffffff', '#1330a8', '#ffffff'], null, '#ffcf33', 'JOYEL'],
  ['PAL', 'UD Palmeral', 71, '4-4-2', 0.40, [5, 6, 'tree'], ['#ffe36b', '#0b8a6a', 6, '#0b8a6a', '#ffe36b', '#07523f'], null, '#ff5a5a', 'ISLENA'],
  ['MOL', 'CF Molinos', 71, '4-3-3', 0.42, [1, 3, 'wheel'], ['#c9472b', '#f2e6cf', 2, '#f2e6cf', '#c9472b', '#3a120a'], null, '#58c6ff', 'HARINA'],
  ['RAR', 'Racing Arenal', 70, '5-3-2', 0.28, [3, 7, 'bolt'], ['#e8dcc0', '#7a3b12', 1, '#7a3b12', '#e8dcc0', '#4a2208'], null, '#45d08a', 'DUNARIA'],
  ['SDU', 'Sporting Dunas', 70, '4-2-3-1', 0.48, [2, 2, 'wave'], ['#c7352c', '#f0a53a', 7, '#17181b', '#c7352c', '#ffffff'], null, '#62d2ff', 'SIROCCO'],
  /* Continental */
  ['NHB', 'New Harbor FC', 78, '4-3-3', 0.60, [1, 4, 'ship'], ['#6fb7e6', '#0f2a4d', 5, '#0f2a4d', '#6fb7e6', '#0f2a4d'], null, '#ff8f2e', 'METROLINE'],
  ['LBU', 'Liberty Bay United', 77, '4-2-3-1', 0.52, [0, 2, 'star'], ['#c71f37', '#101d3f', 4, '#101d3f', '#c71f37', '#ffffff'], null, '#3bd07f', 'BAYSTATE'],
  ['MAG', 'Magnolia City', 76, '4-3-3', 0.58, [3, 0, 'flower'], ['#a81c30', '#17181b', 1, '#17181b', '#a81c30', '#e9d28a'], null, '#48b7ff', 'PEACHWAY'],
  ['CAP', 'Capitol Union', 75, '4-4-2', 0.40, [2, 4, 'bird'], ['#17181b', '#d8232a', 6, '#17181b', '#17181b', '#ffffff'], null, '#f5d03b', 'FEDERAL'],
  ['ATB', 'Atlantic Breakers', 74, '4-2-3-1', 0.50, [5, 3, 'wave'], ['#0a4d8c', '#4fd6e0', 3, '#0a4d8c', '#4fd6e0', '#ffffff'], null, '#ff6f3c', 'SURFSIDE'],
  ['GLS', 'Great Lakes SC', 74, '5-3-2', 0.28, [4, 6, 'fish'], ['#0b3d5c', '#c9d7df', 2, '#c9d7df', '#0b3d5c', '#ffffff'], null, '#ffc62e', 'STEELHEAD'],
  ['PCF', 'Palm Coast FC', 78, '4-3-3', 0.56, [1, 2, 'tree'], ['#f7a8c4', '#17181b', 5, '#17181b', '#f7a8c4', '#17181b'], null, '#7be04a', 'OCEANIX'],
  ['FOU', 'Foundry City', 72, '4-4-2', 0.45, [0, 5, 'wheel'], ['#17181b', '#f2b705', 4, '#17181b', '#f2b705', '#ffffff'], null, '#4ac1ff', 'BESSEMER'],
  ['GCF', 'Golden Coast FC', 79, '4-3-3', 0.62, [2, 0, 'sun'], ['#f5f3ea', '#12295c', 3, '#12295c', '#f5f3ea', '#12295c'], ['#12295c', '#f1c40f', 6, '#12295c', '#12295c', '#f1c40f'], '#ff6a3d', 'PACIFICA'],
  ['CAE', 'Cascade Evergreens', 76, '4-2-3-1', 0.66, [3, 4, 'tree'], ['#0f5c3a', '#c6e84a', 5, '#ffffff', '#0f5c3a', '#c6e84a'], null, '#ff9a3c', 'TIMBERLY'],
  ['LSA', 'Lone Star Athletic', 75, '4-4-2', 0.48, [1, 0, 'star'], ['#ffffff', '#c2281d', 2, '#12305e', '#ffffff', '#12305e'], null, '#28c4a0', 'BRONCO'],
  ['SSU', 'Silver State United', 75, '3-5-2', 0.44, [5, 2, 'gem'], ['#b9c0c9', '#17181b', 1, '#17181b', '#b9c0c9', '#b3122a'], null, '#ffb52b', 'NEONIX'],
  ['BAY', 'Bayview Gulls', 74, '4-3-3', 0.54, [4, 4, 'bird'], ['#3f4c5a', '#ff7f3f', 6, '#3f4c5a', '#3f4c5a', '#ffffff'], null, '#58e0c0', 'FOGLINE'],
  ['DSF', 'Desert Sun FC', 73, '4-3-3', 0.60, [2, 3, 'sun'], ['#d9531e', '#5a1a0a', 7, '#5a1a0a', '#d9531e', '#ffe2a8'], null, '#35b6e6', 'SAGUARO'],
  ['PRA', 'Prairie Fire', 73, '4-4-2', 0.50, [0, 7, 'flame'], ['#b3122a', '#f0a500', 3, '#b3122a', '#f0a500', '#ffffff'], null, '#5cc8ff', 'WINDROW'],
  ['SUM', 'Summit City', 72, '5-3-2', 0.32, [1, 6, 'mountain'], ['#5a2d82', '#9fd3ff', 4, '#ffffff', '#5a2d82', '#ffffff'], null, '#ffd23c', 'ALTITUDE'],
].map(([code, name, ovr, form, press, crest, h, a, gk, sp]) => {
  const K = (k) => ({ a: k[0], b: k[1], pat: k[2], sh: k[3], so: k[4], nu: k[5] }); return { code, name, ovr, form, press, crest, home: K(h), away: a ? K(a) : null, gk, sp };
});
/* rounds = times you meet each rival in a full season. The two Continental conferences meet their own side twice and the other side once, then play off. */
const LEAGUES = [
  { id: 'ALB', name: 'Albion Premier League', short: 'Premier League', cur: '\u00a3', cup: 'Albion Cup', top: 4, down: 3, month: 7, clubs: 'KGM AUR MER THW RWU CSB NGU HOL ASH BLK LAR SIL FAI STX DUN MIL EAM WEX BRI QUA', reserve: 'MOO OLD PIN RAV', mix: { eng: 9, afr: 3, fra: 2, esp: 2, por: 1.5, ger: 1.5, nor: 1.5, ita: 1, sla: 1, jpn: 0.5, ara: 0.5 }, home: { eng: 'ENG' }, about: '20 clubs. The bottom three go down.' },
  { id: 'IBE', name: 'Liga Ib\u00e9rica', short: 'Liga Ib\u00e9rica', cur: '\u20ac', cup: 'Copa Ib\u00e9rica', top: 4, down: 3, month: 7, clubs: 'CAS AMV EST VAL ALM TOR CVL OLV SOL MAR RIS SER RMZ PRC CDO ABD GSL SIE ENC RZF', reserve: 'PAL MOL RAR SDU', mix: { esp: 9, por: 3.5, afr: 1.5, fra: 1.5, ita: 1, ger: 0.8, sla: 1, nor: 0.5, eng: 0.5, ara: 0.8, jpn: 0.4 }, home: { esp: 'ESP' }, about: '20 clubs. Technical football, and the bottom three go down.' },
  { id: 'CSL', name: 'Continental Soccer League', short: 'Continental', cur: '$', top: 0, down: 0, month: 1, conf: [['East', 'NHB LBU MAG CAP ATB GLS PCF FOU'], ['West', 'GCF CAE LSA SSU BAY DSF PRA SUM']], through: 4, mix: { eng: 6, esp: 5, por: 1, afr: 2, fra: 0.8, ger: 0.8, nor: 0.8, sla: 0.6, ita: 0.6, jpn: 0.6 }, home: { eng: 'USA', esp: 'MEX' }, about: '16 clubs, East and West. Top four in each go to the play-offs.' },
].map((l) => { const sp = (s) => (s ? s.split(' ') : []); if (l.conf) l.conf = l.conf.map(([n, s]) => ({ name: n, clubs: sp(s) })); l.clubs = l.conf ? l.conf.flatMap((c) => c.clubs) : sp(l.clubs); l.reserve = sp(l.reserve); return l; });
const WORLD = { id: 'INT', name: 'Rest of the world', short: 'World', clubs: ['NOR', 'SAK'], reserve: [], mix: { nor: 6, jpn: 6, sla: 1, afr: 1, ger: 1 }, home: {} };
const GROUPS = [...LEAGUES, WORLD], clubBy = (c) => CLUBS.find((k) => k.code === c), leagueOf = (c) => (c[0] === '@' ? NATL : GROUPS.find((l) => l.clubs.includes(c) || l.reserve.includes(c)) || WORLD);
/* Away kits: pale kits turn dark and the other way round, always trimmed in the club's own colours. */
function autoAway(h) { const L = hexLum(h.a), dk = L > 0.42; const base = dk ? (hexLum(h.b) < 0.3 ? h.b : '#17203a') : '#f3f3ef'; return { a: base, b: h.a, pat: [6, 3, 5, 1][floor(L * 97) % 4], sh: dk ? base : h.a, so: base, nu: dk ? (hexLum(h.a) > 0.4 ? h.a : '#ffffff') : hexLum(h.a) < 0.42 ? h.a : '#17203a' }; }

/* Surnames by origin. Every one of them has been recorded by the commentator. */
const NAMES = {
  eng: ['Hargrave', 'Falkner', 'Halloran', 'Wexford', 'Grieves', 'Lomax', 'Whitlock', 'Kettering', 'Thorne', 'Wolcott', 'Wrenfield', 'Yarrow', 'Bramhall', 'Drexel', 'Ashworth', 'Barlow', 'Bishop', 'Blackwood', 'Bradshaw', 'Carver', 'Chadwick', 'Clayton', 'Crawford', 'Dalton', 'Dawson', 'Ellison', 'Fairley', 'Fletcher', 'Garner', 'Gibson', 'Hadley', 'Harding', 'Hartley', 'Hastings', 'Holloway', 'Jarvis', 'Kirkwood', 'Langdon', 'Lawson', 'Marlow', 'Marsden', 'Mercer', 'Morley', 'Norwood', 'Osborne', 'Parrish', 'Preston', 'Radcliffe', 'Redfern', 'Rowland', 'Shelton', 'Stanton', 'Sutton', 'Tanner', 'Thatcher', 'Tyler', 'Wakefield', 'Walton', 'Whitaker', 'Winslow', 'Woodley', 'Brennan', 'Callahan', 'Donnelly'],
  esp: ['Castano', 'Duarez', 'Navarez', 'Ramiro', 'Ulloa', 'Xavi-Roy', 'Escudo', 'Gallardo', 'Jurado', 'Lazaro', 'Orellana', 'Saaved', 'Urbano', 'Cordova', 'Garrido', 'Lucero', 'Prado', 'Sandoval', 'Quintero', 'Zubiri', 'Aldana', 'Dovale', 'Almada', 'Acosta', 'Aguilar', 'Alarcon', 'Arroyo', 'Barrera', 'Benitez', 'Bravo', 'Cabrera', 'Calderon', 'Campos', 'Cardenas', 'Cortez', 'Delgado', 'Espinosa', 'Fuentes', 'Galindo', 'Herrera', 'Ibanez', 'Linares', 'Lozano', 'Medina', 'Mendoza', 'Miranda', 'Molina', 'Montero', 'Morales', 'Moreno', 'Navarro', 'Ochoa', 'Olmedo', 'Ortega', 'Paredes', 'Peralta', 'Quiroga', 'Reyes', 'Rivas', 'Robles', 'Roldan', 'Rosales', 'Salazar', 'Serrano', 'Soriano', 'Toledo', 'Vega', 'Velasco', 'Villar', 'Zamora', 'Zapata'],
  por: ['Teixo', 'Abrantes', 'Barros', 'Cardoso', 'Carvalho', 'Correia', 'Esteves', 'Figueira', 'Lacerda', 'Macedo', 'Moura', 'Nogueira', 'Pacheco', 'Rocha', 'Tavares', 'Vasco'],
  fra: ['Dubreuil', 'Bouchard', 'Fontaine', 'Beaumont', 'Chevalier', 'Delacroix', 'Girard', 'Lambert', 'Laurent', 'Marchand', 'Moreau', 'Renard', 'Rousseau'],
  ita: ['Moretta', 'Rossetti', 'Marchetti', 'Santoro', 'Ferrano', 'Pellegri', 'Corvino', 'Mancuso', 'Rinaldo', 'Zanetto', 'Belluci', 'Esteri', 'Bianchi', 'Conti', 'Esposito', 'Leone', 'Lombardi', 'Marino', 'Romano', 'Vitale'],
  ger: ['Brandt', 'Vandermeer', 'Albrecht', 'Bauer', 'Becker', 'Dietrich', 'Engel', 'Hartmann', 'Keller', 'Kessler', 'Lehmann', 'Richter', 'Vogel', 'Winkler', 'Dekker', 'Visser'],
  nor: ['Lindell', 'Sorvik', 'Bergdal', 'Eklund', 'Ilves', 'Ostrand', 'Quist', 'Holmgren', 'Nygaard', 'Vestby', 'Engstrom', 'Jokinen', 'Mikkel', 'Ravnaas', 'Tolvanen', 'Fjellman', 'Gudmar', 'Andersen', 'Dahl', 'Haugen', 'Lindqvist', 'Solberg', 'Strand'],
  sla: ['Varga', 'Petrow', 'Kovash', 'Jansko', 'Zelenko', 'Pavlik', 'Isakov', 'Szabel', 'Vidmar', 'Czerny', 'Stavros', 'Imanov', 'Horvat', 'Kralik', 'Marek', 'Novak', 'Petrovic', 'Radic', 'Sokolov', 'Volkov'],
  afr: ['Okoro', 'Nkemba', 'Oduya', 'Kantara', 'Mbeke', 'Amadou', 'Dieng', 'Kimathi', 'Oyelaran', 'Adebayo', 'Asante', 'Bamba', 'Banda', 'Danso', 'Diallo', 'Diarra', 'Kamara', 'Keita', 'Mensah', 'Nwosu', 'Okonkwo', 'Owusu', 'Sowande', 'Traore', 'Achebe'],
  jpn: ['Ikeda', 'Tanabe', 'Yamato', 'Hoshino', 'Nakaya', 'Kimura', 'Mori', 'Nakamura', 'Okada', 'Sato', 'Takeda', 'Yoshida'],
  ara: ['Yilmar', 'Haddou', 'Farouk', 'Umarov', 'Cisko', 'Benali', 'Haddad', 'Mansour', 'Rahimi'],
};
const NATIONS = { eng: 'ENG ENG ENG IRL SCO WAL', esp: 'ESP ARG COL URU MEX CHI', por: 'POR BRA BRA', fra: 'FRA FRA BEL', ita: 'ITA', ger: 'GER GER NED AUT', nor: 'NOR SWE DEN FIN', sla: 'CRO SRB POL CZE UKR', afr: 'NGA GHA SEN CIV CMR MLI', jpn: 'JPN', ara: 'MAR TUR EGY ALG' };
const TONE = { eng: 'fair fair fair olive brown dark', esp: 'olive olive fair tan', por: 'olive tan brown fair dark', fra: 'fair olive dark dark brown', ita: 'olive fair olive', ger: 'fair fair fair tan dark', nor: 'fair fair fair fair dark', sla: 'fair fair fair olive', afr: 'dark dark dark brown', jpn: 'asian', ara: 'tan olive brown' };
const FIRST = 'A B C D E F G H I J K L M N O P R S T V Y Z'.split(' ');

/* Slot = [role, depth 0..1 (last line to front line), lateral -1..1, attacking depth, attacking lateral] */
const FORMATIONS = {
  '4-3-3': [['GK'], ['FB', .03, -.8, .3, -.95], ['CB', 0, -.27, .0, -.3], ['CB', 0, .27, .0, .3], ['FB', .03, .8, .3, .95], ['DM', .3, 0, .26, 0], ['CM', .5, -.38, .56, -.4], ['CM', .5, .38, .56, .4], ['W', .86, -.8, .92, -.88], ['ST', 1, 0, 1, 0], ['W', .86, .8, .92, .88]],
  '4-2-3-1': [['GK'], ['FB', .03, -.8, .3, -.95], ['CB', 0, -.27, 0, -.3], ['CB', 0, .27, 0, .3], ['FB', .03, .8, .3, .95], ['DM', .32, -.24, .3, -.25], ['CM', .36, .24, .42, .26], ['W', .7, -.8, .86, -.86], ['AM', .74, 0, .76, .05], ['W', .7, .8, .86, .86], ['ST', 1, 0, 1, 0]],
  '4-4-2': [['GK'], ['FB', .03, -.8, .28, -.94], ['CB', 0, -.27, 0, -.3], ['CB', 0, .27, 0, .3], ['FB', .03, .8, .28, .94], ['W', .5, -.82, .72, -.88], ['CM', .4, -.24, .42, -.26], ['CM', .4, .24, .46, .28], ['W', .5, .82, .72, .88], ['ST', 1, -.2, 1, -.26], ['ST', .94, .2, .94, .26]],
  '3-5-2': [['GK'], ['CB', 0, -.44, .03, -.5], ['CB', -.03, 0, -.03, 0], ['CB', 0, .44, .03, .5], ['FB', .26, -.9, .58, -.96], ['DM', .32, 0, .28, 0], ['CM', .5, -.34, .56, -.36], ['CM', .5, .34, .56, .36], ['FB', .26, .9, .58, .96], ['ST', 1, -.18, 1, -.24], ['ST', .95, .2, .95, .26]],
  '5-3-2': [['GK'], ['FB', .06, -.9, .4, -.96], ['CB', 0, -.42, 0, -.46], ['CB', -.03, 0, -.03, 0], ['CB', 0, .42, 0, .46], ['FB', .06, .9, .4, .96], ['CM', .42, -.4, .5, -.42], ['DM', .34, 0, .3, 0], ['CM', .42, .4, .5, .42], ['ST', 1, -.18, 1, -.24], ['ST', .92, .2, .94, .26]],
};
const FORMATIONS7 = {
  '2-3-1': [['GK'], ['CB', 0, -.42, .02, -.5], ['CB', 0, .42, .02, .5], ['W', .5, -.82, .66, -.9], ['CM', .42, 0, .42, 0], ['W', .5, .82, .66, .9], ['ST', 1, 0, 1, 0]],
  '3-2-1': [['GK'], ['FB', .04, -.74, .3, -.9], ['CB', 0, 0, 0, 0], ['FB', .04, .74, .3, .9], ['CM', .5, -.36, .56, -.44], ['CM', .5, .36, .56, .44], ['ST', 1, 0, 1, 0]],
  '2-2-2': [['GK'], ['CB', 0, -.42, .04, -.52], ['CB', 0, .42, .04, .52], ['CM', .45, -.45, .5, -.6], ['CM', .45, .45, .5, .6], ['ST', 1, -.3, 1, -.42], ['ST', .94, .3, .94, .42]],
};
/* cut = how well the computer picks off your passes. aid = how strongly your passes prefer an open lane. */
const DIFFS = [
  { name: 'Amateur', react: 0.62, pace: 0.9, err: 1.8, tackle: 0.34, press: 0.3, gk: 0.62, hold: 0.7, cut: 0.38, aid: 1 },
  { name: 'Semi-Pro', react: 0.42, pace: 0.94, err: 1.45, tackle: 0.52, press: 0.5, gk: 0.76, hold: 0.5, cut: 0.55, aid: 0.8 },
  { name: 'Professional', react: 0.27, pace: 0.975, err: 1.08, tackle: 0.74, press: 0.76, gk: 0.89, hold: 0.34, cut: 0.78, aid: 0.55 },
  { name: 'World Class', react: 0.17, pace: 1.0, err: 0.8, tackle: 0.95, press: 1, gk: 1.0, hold: 0.22, cut: 1, aid: 0.3 },
  { name: 'Legendary', react: 0.1, pace: 1.02, err: 0.62, tackle: 1.1, press: 1.1, gk: 1.07, hold: 0.15, cut: 1.08, aid: 0.15 },
];

const hexLum = (h) => { const n = parseInt(h.slice(1), 16); return (0.3 * (n >> 16) + 0.59 * ((n >> 8) & 255) + 0.11 * (n & 255)) / 255; };
const hexDist = (a, b) => { const x = parseInt(a.slice(1), 16), y = parseInt(b.slice(1), 16); return hypot((x >> 16) - (y >> 16), ((x >> 8) & 255) - ((y >> 8) & 255), (x & 255) - (y & 255)); };

/* Faces 0-11: african, european, east asian, south asian, south-east asian, bearded, bald, african+beard, african shaved, stubble, mixed, bald+beard */
const FACES = { fair: [1, 9, 1, 5, 9, 1, 5, 9, 10, 6, 1, 9, 11], olive: [5, 3, 10, 9, 3, 1, 10, 6], tan: [3, 10, 5, 4, 9], brown: [3, 0, 7, 10, 0], dark: [0, 7, 8, 0, 8], asian: [2, 4, 2, 4, 10] };
const TONES = { fair: ['#c08d74', '#b8866c', '#c6957c'], olive: ['#a8745a', '#a06e50'], tan: ['#8d5d41', '#97674a'], brown: ['#6f4530', '#7b4f37'], dark: ['#4f3022', '#3f271b', '#5b3827'], asian: ['#bb8b68', '#b0815f'] };
const HAIRS = { fair: ['#2c1e14', '#4d3521', '#7c5d38', '#a5834f', '#5e3119', '#1c1512'], other: '#100d0c #17120f #1f1713 #100d0c #17120f #2b1c12 #100d0c #17120f #1f1713 #100d0c #17120f #3a2718 #100d0c #1f1713 #17120f #100d0c #2b1c12 #c3a164'.split(' ') };
const pick2 = (r, a) => a[floor(r() * a.length)];
function lookFor(pool, r) { const g = pick2(r, (TONE[pool] || 'fair olive tan dark').split(' ')); return { skin: pick2(r, TONES[g]), hair: pick2(r, g === 'fair' ? HAIRS.fair : HAIRS.other), face: pick2(r, FACES[g]) }; }

/* A believable mix of heads for one squad: no more than two shaven ones, and the same face with the same hair as rarely as the group allows. Starters come first in the list, so they differ most. */
const SHAVEN = new Set([6, 11]), TONEOF = Object.fromEntries(Object.entries(TONES).flatMap(([g, l]) => l.map((c) => [c, g])));
function spreadLooks(L) {
  const n = {}; let bald = 0, dyed = 0; for (const p of L) {
    if (p.hair === '#c3a164' && dyed++) p.hair = '#17120f';                                            // one bleached head per squad is plenty
    const g = TONEOF[p.skin]; if (!g) continue; let best = p.face, low = 1e9; for (const f of new Set([p.face, ...FACES[g]])) { const s = (n[f] || 0) * 1.5 + (n[f + p.hair] || 0) * 2 + (SHAVEN.has(f) ? (bald > 1 ? 99 : 1.4) : 0) - (f === p.face ? 0.7 : 0); if (s < low) { low = s; best = f; } }
    p.face = best; n[best] = (n[best] || 0) + 1; n[best + p.hair] = (n[best + p.hair] || 0) + 1; if (SHAVEN.has(best)) bald++;
  } return L;
}
/* Twelve sculpted heads are not enough for a whole league, so everyone borrows part of a second face and has his own jaw and width. It depends only on who he is, so he looks the same everywhere. */
function headMix(I) {
  if (!I.cid) return [0, 0, 0, 0]; let h = 2166136261; for (const c of I.first + I.last + I.skin) h = Math.imul(h ^ c.charCodeAt(0), 16777619); const r = mulberry(h >>> 0), o = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].filter((f) => f !== I.face); r(); const b = o[floor(r() * o.length)], k = 0.35 + r() * 0.4, crop = r() < 0.4 ? 0 : 0.2 + r() * 0.65; return [b + crop * 0.48, k, r() * 2 - 1, r() * 2 - 1];   // the fraction of the first number is how short the hair is cut
}

/* ---- Players. at = [pace, shooting, passing, dribbling, defending, physical, goalkeeping] ---- */
const ROLES = ['GK', 'CB', 'FB', 'DM', 'CM', 'AM', 'W', 'ST'], ATTR = ['Pace', 'Shooting', 'Passing', 'Dribbling', 'Defending', 'Physical', 'Goalkeeping'];
const ROLEN = { GK: 'Goalkeeper', CB: 'Centre back', FB: 'Full back', DM: 'Holding midfielder', CM: 'Central midfielder', AM: 'Attacking midfielder', W: 'Winger', ST: 'Striker' };
const SHAPE = { GK: [-18, -25, -8, -14, -20, 4, 2], CB: [-6, -20, -4, -10, 7, 7, -60], FB: [6, -12, 0, 1, 3, 0, -60], DM: [-3, -8, 4, 0, 5, 5, -60], CM: [0, -2, 6, 3, -2, 1, -60], AM: [3, 4, 7, 7, -14, -4, -60], W: [9, 3, 2, 8, -14, -5, -60], ST: [6, 8, -2, 4, -24, 5, -60] };
const WEIGH = { GK: [0, 0, 0.05, 0, 0, 0.1, 0.85], CB: [0.15, 0, 0.1, 0, 0.5, 0.25, 0], FB: [0.25, 0, 0.2, 0.1, 0.35, 0.1, 0], DM: [0, 0, 0.3, 0.15, 0.35, 0.2, 0], CM: [0, 0.1, 0.4, 0.25, 0.15, 0.1, 0], AM: [0.1, 0.25, 0.3, 0.35, 0, 0, 0], W: [0.3, 0.2, 0.15, 0.35, 0, 0, 0], ST: [0.2, 0.45, 0, 0.15, 0, 0.2, 0] };
const BIAS = Object.fromEntries(ROLES.map((r) => [r, SHAPE[r].reduce((s, v, i) => s + v * WEIGH[r][i], 0)]));
/* How well a player covers another position, as a share of his ability. */
const COVER = { 'CB-FB': 0.93, 'CB-DM': 0.93, 'FB-W': 0.93, 'FB-DM': 0.9, 'DM-CM': 0.97, 'CM-AM': 0.96, 'CM-W': 0.91, 'AM-W': 0.95, 'AM-ST': 0.94, 'W-ST': 0.93, 'DM-AM': 0.9 };
const cover = (a, b) => (a === b ? 1 : a === 'GK' || b === 'GK' ? 0.45 : COVER[`${a}-${b}`] || COVER[`${b}-${a}`] || 0.85);
const ovrAt = (p, role) => p.at.reduce((s, v, i) => s + v * WEIGH[role][i], 0) - BIAS[role];
const ovr = (p) => Math.round(ovrAt(p, p.role));
const rateIn = (p, role) => ovr(p) * cover(p.role, role);
let PID = 1;
function mkPerson(r, role, base, pool, nat, age) {
  const at = SHAPE[role].map((o, i) => clamp(Math.round(base + o + (r() * 8 - 4)), i === 6 && role !== 'GK' ? 10 : 28, 97)), d = base - (at.reduce((s, v, i) => s + v * WEIGH[role][i], 0) - BIAS[role]); for (let i = 0; i < 7; i++) if (WEIGH[role][i]) at[i] = clamp(Math.round(at[i] + d), 28, 97);
  const pot = clamp(Math.round(base + max(0, 24 - age) * (0.5 + r() * 1.5)), base, 95); return { id: PID++, last: '', first: pick2(r, FIRST), nat, pool, age, role, at, pot: Math.round(pot), ...lookFor(pool, r), boots: pick2(r, ['#f5f5f5', '#101114', '#ff4d1f', '#d8ff1f', '#17d1ff', '#ff2f92']), tall: +(role === 'GK' || role === 'CB' ? 1.02 + r() * 0.05 : 0.95 + r() * 0.09).toFixed(3), wide: +(0.95 + r() * 0.12).toFixed(3) };
}
const BUILD = ['GK', 'CB', 'CB', 'FB', 'FB', 'DM', 'CM', 'CM', 'AM', 'W', 'W', 'ST', 'ST', 'CB', 'GK', 'CB', 'FB', 'DM', 'CM', 'W', 'FB'];
const weighted = (r, o) => { let t = 0; for (const k in o) t += o[k]; t *= r(); for (const k in o) if ((t -= o[k]) <= 0) return k; return Object.keys(o)[0]; };
/* Deterministic: the same club always starts with the same people. The first 13 are the core of the team, the rest are cover and youngsters. */
function makeRoster(club) {
  if (club.nat) return natNumbers(nationOf(club).slice(0, 26));
  const lg = leagueOf(club.code), r = mulberry(4100 + CLUBS.indexOf(club) * 977), used = new Set(), nums = new Set(), out = []; const bag = makeRoster.bag || (makeRoster.bag = {});
  BUILD.forEach((role, i) => {
    const core = i < 13, kid = i > 16 && r() < 0.75, age = kid ? 17 + floor(r() * 4) : core ? 21 + floor(r() * 12) : 20 + floor(r() * 15), base = club.ovr + (core ? r() * 7 - 3.2 : kid ? -11 + r() * 5 : -7 + r() * 5) - (age > 32 ? 1 : 0), pool = weighted(r, lg.mix), nat = lg.home[pool] && r() < 0.72 ? lg.home[pool] : pick2(r, NATIONS[pool].split(' ')), p = mkPerson(r, role, base, pool, nat, age);
    let n = 0; do { p.last = pick2(r, NAMES[pool]); } while (used.has(p.last) && n++ < 40); used.add(p.last); let num = (NUMS[role] || []).find((q) => !nums.has(q)); if (!num) { num = 22; while (nums.has(num)) num++; } nums.add(num); p.num = num; out.push(p);
  }); return spreadLooks(out);
}
const NUMS = { GK: [1, 13], CB: [4, 5, 15, 25], FB: [2, 3, 12, 27], DM: [6, 16], CM: [8, 14, 18], AM: [10], W: [7, 11, 17], ST: [9, 19] };
/* Pick a side for a formation: fill the hardest slots first, then see whether swapping any pair makes the team better. ok() can rule players out. */
function bestXI(list, slots, score = rateIn) {
  const free = list.slice(), xi = Array(slots.length).fill(null), order = slots.map((s, i) => i).sort((a, b) => ROLES.indexOf(slots[a][0]) - ROLES.indexOf(slots[b][0])); order.sort((a, b) => list.filter((p) => p.role === slots[a][0]).length - list.filter((p) => p.role === slots[b][0]).length);
  for (const i of order) { let b = -1, s = -1; free.forEach((p, k) => { const v = score(p, slots[i][0]); if (v > s) { s = v; b = k; } }); if (b >= 0) xi[i] = free.splice(b, 1)[0]; }
  for (let pass = 0; pass < 3; pass++) for (let i = 0; i < xi.length; i++) { for (let j = i + 1; j < xi.length; j++) { const a = slots[i][0], b = slots[j][0]; if (xi[i] && xi[j] && score(xi[j], a) + score(xi[i], b) > score(xi[i], a) + score(xi[j], b) + 0.01) [xi[i], xi[j]] = [xi[j], xi[i]]; } for (let k = 0; k < free.length; k++) if (xi[i] && score(free[k], slots[i][0]) > score(xi[i], slots[i][0]) + 0.01) [xi[i], free[k]] = [free[k], xi[i]]; }
  return { xi, bench: free.sort((a, b) => (b.role === 'GK') - (a.role === 'GK') || ovr(b) - ovr(a)) };
}
/* What the match engine needs to know about someone playing in a given slot. Out of position, everything drops a little. */
function matchInfo(p, slot) { const c = slot ? 0.5 + 0.5 * cover(p.role, slot[0]) : 1, a = p.at.map((v) => Math.round(v * c)); return { cid: p.id, role: slot ? slot[0] : p.role, nat: p.role, num: p.num, first: p.first, last: p.last, sn: p.sn, pace: a[0], shoot: a[1], pass: a[2], drib: a[3], def: a[4], phys: a[5], gk: p.role === 'GK' ? a[6] : 20, skin: p.skin, hair: p.hair, face: p.face, boots: p.boots, tall: p.tall, wide: p.wide, slot: slot || null, fit: p.en === undefined ? 1 : p.en, src: p }; }
const rosterCache = new Map(), rosterOf = (club) => { if (!rosterCache.has(club.code)) rosterCache.set(club.code, makeRoster(club)); return rosterCache.get(club.code); };
/* Exhibition matches use the club's opening-day squad. */
function makeSquad(club, formName, n7) { const slots = (n7 ? FORMATIONS7 : FORMATIONS)[formName], { xi, bench } = bestXI(rosterOf(club), slots); return { xi: xi.map((p, i) => matchInfo(p, slots[i])), bench: bench.slice(0, n7 ? 4 : club.nat ? 15 : 7).map((p) => matchInfo(p)) }; }
for (const c of CLUBS) if (!c.away) c.away = autoAway(c.home);
/* ============================================================
   6b. NATIONAL TEAMS (real countries, invented players)
   ============================================================ */
/* More surnames, so a squad of 26 sounds like it comes from one place. Also recorded by the commentator, in a separate pack that loads only when a national team plays. */
Object.assign(NAMES, {
  arb: ['Haddou', 'Farouk', 'Benali', 'Haddad', 'Mansour', 'Amrani', 'Barakat', 'Belkacem', 'Bennani', 'Bouazza', 'Cherif', 'Fahmy', 'Ghanem', 'Hamdan', 'Hassan', 'Hijazi', 'Ibrahim', 'Jaber', 'Khalil', 'Khoury', 'Latif', 'Mahmoud', 'Moussa', 'Naji', 'Najjar', 'Nasser', 'Omari', 'Othman', 'Qasim', 'Rashed', 'Sabri', 'Saidi', 'Salem', 'Sharif', 'Tahiri', 'Taleb', 'Yousef', 'Zaki', 'Zayed'],
  tur: ['Yilmar', 'Aksoy', 'Arslan', 'Avci', 'Aydin', 'Bulut', 'Celik', 'Demir', 'Dogan', 'Karaca', 'Kaya', 'Keskin', 'Kilic', 'Koc', 'Kurt', 'Ozdemir', 'Ozturk', 'Polat', 'Sahin', 'Tekin', 'Unal', 'Yildirim'],
  per: ['Rahimi', 'Ahmadi', 'Bahrami', 'Ebrahimi', 'Farahani', 'Ghasemi', 'Heidari', 'Hosseini', 'Jafari', 'Karimi', 'Kazemi', 'Mohammadi', 'Moradi', 'Nazari', 'Norouzi', 'Rostami', 'Sadeghi', 'Salehi', 'Shirazi', 'Tehrani', 'Zamani'],
  uzb: ['Umarov', 'Abdullaev', 'Aliyev', 'Azimov', 'Ergashev', 'Hamidov', 'Ismailov', 'Kadirov', 'Karimov', 'Khasanov', 'Mirzaev', 'Nazarov', 'Rashidov', 'Saidov', 'Sharipov', 'Toshev', 'Tursunov', 'Yusupov', 'Zakirov'],
  nip: ['Ikeda', 'Tanabe', 'Yamato', 'Hoshino', 'Nakaya', 'Kimura', 'Mori', 'Nakamura', 'Okada', 'Sato', 'Takeda', 'Yoshida', 'Arai', 'Fujita', 'Hayashi', 'Inoue', 'Ishikawa', 'Kato', 'Kobayashi', 'Matsumoto', 'Nakajima', 'Ogawa', 'Sasaki', 'Shimizu', 'Suzuki', 'Tanaka', 'Watanabe', 'Yamada'],
  kor: ['Ahn', 'Bae', 'Baek', 'Cha', 'Cho', 'Choi', 'Han', 'Heo', 'Hong', 'Hwang', 'Jang', 'Jung', 'Kang', 'Kim', 'Kwon', 'Lee', 'Lim', 'Moon', 'Nam', 'Noh', 'Park', 'Ryu', 'Seo', 'Shin', 'Song', 'Yang', 'Yoon'],
  ind: ['Bhutia', 'Borges', 'Bose', 'Chauhan', 'Das', 'Fernandes', 'Ghosh', 'Gurung', 'Iyer', 'Jadhav', 'Khan', 'Kumar', 'Mehta', 'Menon', 'Mondal', 'Naik', 'Nair', 'Patel', 'Pillai', 'Rai', 'Rathore', 'Reddy', 'Roy', 'Sarkar', 'Sharma', 'Singh', 'Thapa', 'Verma'],
  gal: ['Dubreuil', 'Bouchard', 'Fontaine', 'Beaumont', 'Chevalier', 'Delacroix', 'Girard', 'Lambert', 'Laurent', 'Marchand', 'Moreau', 'Renard', 'Rousseau', 'Blanchard', 'Carpentier', 'Colin', 'Dumont', 'Dupont', 'Faure', 'Garnier', 'Gauthier', 'Lacroix', 'Leclerc', 'Lefebvre', 'Mercier', 'Perrin', 'Picard', 'Roussel', 'Vidal'],
  deu: ['Brandt', 'Albrecht', 'Bauer', 'Becker', 'Dietrich', 'Engel', 'Hartmann', 'Keller', 'Kessler', 'Lehmann', 'Richter', 'Vogel', 'Winkler', 'Baumann', 'Egger', 'Fischer', 'Gruber', 'Hoffmann', 'Huber', 'Krause', 'Lang', 'Neumann', 'Schneider', 'Schreiber', 'Schulz', 'Steiner', 'Wagner', 'Weber', 'Zimmermann'],
  ned: ['Vandermeer', 'Dekker', 'Visser', 'Bakker', 'Claes', 'De Groot', 'De Vries', 'Hendriks', 'Jansen', 'Janssens', 'Kuipers', 'Maes', 'Mulder', 'Peeters', 'Postma', 'Smit', 'Van Dalen', 'Van Houten', 'Van Leeuwen', 'Verhoeven', 'Vermeulen', 'Willems', 'Wouters'],
  lus: ['Teixo', 'Abrantes', 'Barros', 'Cardoso', 'Carvalho', 'Correia', 'Esteves', 'Figueira', 'Lacerda', 'Macedo', 'Moura', 'Nogueira', 'Pacheco', 'Rocha', 'Tavares', 'Vasco', 'Almeida', 'Andrade', 'Azevedo', 'Batista', 'Coelho', 'Dantas', 'Freitas', 'Gouveia', 'Lopes', 'Machado', 'Martins', 'Medeiros', 'Moraes', 'Pinheiro', 'Queiroz', 'Ramalho', 'Ribeiro', 'Sampaio', 'Siqueira', 'Vieira'],
  rom: ['Moretta', 'Rossetti', 'Marchetti', 'Santoro', 'Ferrano', 'Pellegri', 'Corvino', 'Mancuso', 'Rinaldo', 'Zanetto', 'Belluci', 'Esteri', 'Bianchi', 'Conti', 'Esposito', 'Leone', 'Lombardi', 'Marino', 'Romano', 'Vitale', 'Caruso', 'Ferrara', 'Fontana', 'Gallo', 'Greco', 'Ricci', 'Serra'],
  bal: ['Horvat', 'Petrovic', 'Radic', 'Vidmar', 'Babic', 'Barisic', 'Bozic', 'Filipovic', 'Grgic', 'Ilic', 'Jovanovic', 'Juric', 'Knezevic', 'Kovac', 'Lukic', 'Maric', 'Markovic', 'Nikolic', 'Pavlovic', 'Peric', 'Saric', 'Stankovic', 'Tomic', 'Vukovic', 'Zoric'],
  pol: ['Petrow', 'Szabel', 'Novak', 'Baran', 'Dabrowski', 'Grabowski', 'Jablonski', 'Jankowski', 'Kaminski', 'Kowalski', 'Kozlowski', 'Krawczyk', 'Krol', 'Mazur', 'Michalski', 'Pawlak', 'Sikora', 'Szymanski', 'Wieczorek', 'Wisniewski', 'Wozniak', 'Zielinski'],
  ukr: ['Kovash', 'Zelenko', 'Pavlik', 'Varga', 'Bondar', 'Boyko', 'Kravets', 'Lysenko', 'Marchuk', 'Melnyk', 'Moroz', 'Polishchuk', 'Rudenko', 'Savchuk', 'Shevchuk', 'Tkachuk'],
  sca: ['Lindell', 'Sorvik', 'Bergdal', 'Eklund', 'Ostrand', 'Quist', 'Holmgren', 'Nygaard', 'Vestby', 'Engstrom', 'Ravnaas', 'Fjellman', 'Gudmar', 'Andersen', 'Dahl', 'Haugen', 'Lindqvist', 'Solberg', 'Strand', 'Berglund', 'Christensen', 'Hansen', 'Jensen', 'Johansen', 'Karlsson', 'Larsen', 'Madsen', 'Nilsen', 'Nilsson', 'Olsen', 'Pedersen', 'Rasmussen', 'Sandberg'],
  gha: ['Okoro', 'Nkemba', 'Oduya', 'Oyelaran', 'Adebayo', 'Asante', 'Danso', 'Mensah', 'Nwosu', 'Okonkwo', 'Owusu', 'Sowande', 'Achebe', 'Addo', 'Adeyemi', 'Agyeman', 'Amoah', 'Ansah', 'Appiah', 'Balogun', 'Bello', 'Boateng', 'Eze', 'Musa', 'Obi', 'Ogbonna', 'Osei', 'Quansah', 'Tetteh'],
  sen: ['Amadou', 'Dieng', 'Bamba', 'Diallo', 'Diarra', 'Kamara', 'Keita', 'Traore', 'Kantara', 'Bakayoko', 'Camara', 'Cisse', 'Coulibaly', 'Diop', 'Doumbia', 'Faye', 'Ilunga', 'Kabongo', 'Kasongo', 'Kone', 'Kouassi', 'Mbala', 'Mukendi', 'Ndour', 'Ngoma', 'Ouattara', 'Sangare', 'Sissoko', 'Sow', 'Toure', 'Yao'],
  zul: ['Banda', 'Botha', 'Buthelezi', 'Dlamini', 'Khumalo', 'Mabaso', 'Mahlangu', 'Maseko', 'Modise', 'Mokoena', 'Molefe', 'Naidoo', 'Ndlovu', 'Nkosi', 'Radebe', 'Sithole', 'Van Wyk', 'Zulu', 'Zwane'],
  hai: ['Baptiste', 'Celestin', 'Charles', 'Desir', 'Etienne', 'Joseph', 'Laguerre', 'Noel', 'Philippe', 'Pierre', 'Toussaint'],
  cuw: ['Isenia', 'Janga', 'Maduro', 'Martina', 'Rosalia'],
  sco: ['Campbell', 'Drummond', 'Duncan', 'Ferguson', 'Fraser', 'Mackay', 'MacLeod', 'McAllister', 'Murray', 'Sinclair', 'Stewart'],
  irl: ['Brennan', 'Callahan', 'Donnelly', 'Halloran', 'Byrne', 'Doyle', 'Fitzgerald', 'Kavanagh', 'Kinsella', 'Nolan', 'Quinlan'],
});
Object.assign(TONE, { arb: 'tan olive brown tan', tur: 'olive fair olive', per: 'olive tan olive', uzb: 'olive asian fair', nip: 'asian', kor: 'asian', ind: 'brown tan brown dark', gal: 'fair olive dark dark brown', deu: 'fair fair fair tan dark', ned: 'fair fair fair dark brown', lus: 'olive tan brown fair dark', rom: 'olive fair olive', bal: 'fair fair olive', pol: 'fair fair fair olive', ukr: 'fair fair fair olive', sca: 'fair fair fair fair dark', gha: 'dark dark dark brown', sen: 'dark dark dark brown', zul: 'dark dark brown dark tan', hai: 'dark dark brown', cuw: 'dark brown dark tan', sco: 'fair fair fair olive', irl: 'fair fair fair' });

/* [code, name, region, strength, shape, pressing, where the names come from, home kit, away kit, keeper colour]. Kits are written like the clubs' kits. */
const REGIONS = ['Europe', 'South America', 'Africa', 'Asia', 'North and Central America', 'Oceania'];
const NATIONS_RAW = [
  ['ARG', 'Argentina', 1, 86, '4-3-3', 0.6, { esp: 9, rom: 4 }, ['#7cc0ea', '#ffffff', 1, '#14171f', '#ffffff', '#14171f'], ['#1b2452', '#7cc0ea', 7, '#1b2452', '#1b2452', '#ffffff'], '#3fbf5f'],
  ['FRA', 'France', 0, 86, '4-2-3-1', 0.5, { gal: 8, sen: 3, arb: 1.5 }, ['#1d2f6f', '#c8a24a', 0, '#ffffff', '#c8102e', '#e9d7a0'], ['#f5f5f3', '#1d2f6f', 6, '#1d2f6f', '#f5f5f3', '#1d2f6f'], '#f0c419'],
  ['ESP', 'Spain', 0, 87, '4-3-3', 0.7, { esp: 10 }, ['#c60b1e', '#ffc400', 5, '#16254f', '#16254f', '#ffd54a'], ['#f3ead0', '#c60b1e', 6, '#f3ead0', '#f3ead0', '#7d1020'], '#35c08a'],
  ['ENG', 'England', 0, 85, '4-2-3-1', 0.5, { eng: 10, gha: 1 }, ['#f6f6f4', '#1c2c5b', 5, '#1c2c5b', '#f6f6f4', '#1c2c5b'], ['#c8102e', '#ffffff', 0, '#c8102e', '#c8102e', '#ffffff'], '#ffd12e'],
  ['BRA', 'Brazil', 1, 85, '4-3-3', 0.55, { lus: 10 }, ['#ffdc1f', '#009c3b', 5, '#1f4bb8', '#ffffff', '#00753a'], ['#1f4bb8', '#ffdc1f', 7, '#ffffff', '#1f4bb8', '#ffffff'], '#9aa3ad'],
  ['POR', 'Portugal', 0, 84, '4-3-3', 0.5, { lus: 10 }, ['#c8102e', '#046a38', 5, '#046a38', '#c8102e', '#ffd54a'], ['#f3f3ef', '#046a38', 6, '#f3f3ef', '#f3f3ef', '#1c1c1c'], '#ff8a1f'],
  ['NED', 'Netherlands', 0, 83, '4-3-3', 0.6, { ned: 9, sen: 1 }, ['#ff6a13', '#1c2340', 0, '#ffffff', '#ff6a13', '#1c2340'], ['#1c2c5b', '#ff6a13', 6, '#1c2c5b', '#1c2c5b', '#ff8b3d'], '#33c3a6'],
  ['GER', 'Germany', 0, 83, '4-2-3-1', 0.65, { deu: 9, tur: 1.4, gha: 0.8 }, ['#f7f7f5', '#15171c', 6, '#15171c', '#f7f7f5', '#15171c'], ['#15171c', '#c8102e', 7, '#15171c', '#15171c', '#ffffff'], '#58c322'],
  ['ITA', 'Italy', 0, 83, '3-5-2', 0.4, { rom: 10 }, ['#1657b8', '#ffffff', 0, '#ffffff', '#1657b8', '#ffffff'], ['#f6f6f4', '#1657b8', 5, '#1657b8', '#f6f6f4', '#12377a'], '#ffb52e'],
  ['BEL', 'Belgium', 0, 82, '4-3-3', 0.5, { ned: 6, gal: 4, sen: 1.5 }, ['#b8122a', '#17181b', 5, '#b8122a', '#b8122a', '#f3cf4a'], ['#8fcdea', '#ffffff', 6, '#ffffff', '#8fcdea', '#17315e'], '#46c96f'],
  ['CRO', 'Croatia', 0, 81, '4-3-3', 0.4, { bal: 10 }, ['#d3202e', '#ffffff', 1, '#ffffff', '#1a3f8f', '#1a3f8f'], ['#152657', '#3f7fd8', 1, '#152657', '#152657', '#ffffff'], '#ffd12e'],
  ['MAR', 'Morocco', 2, 81, '4-3-3', 0.35, { arb: 10 }, ['#b8142a', '#0b6b3c', 5, '#0b6b3c', '#b8142a', '#ffffff'], ['#f5f5f2', '#0b6b3c', 6, '#f5f5f2', '#f5f5f2', '#0b6b3c'], '#ffbf2e'],
  ['URU', 'Uruguay', 1, 81, '4-3-3', 0.7, { esp: 9, rom: 2 }, ['#64b5e6', '#17181b', 0, '#17181b', '#17181b', '#ffffff'], ['#f6f6f4', '#64b5e6', 6, '#f6f6f4', '#f6f6f4', '#17315e'], '#f05a3c'],
  ['COL', 'Colombia', 1, 80, '4-2-3-1', 0.5, { esp: 10 }, ['#ffd71f', '#c8102e', 5, '#14357f', '#c8102e', '#14357f'], ['#14233f', '#ffd71f', 3, '#14233f', '#14233f', '#ffd71f'], '#3fbf8f'],
  ['SUI', 'Switzerland', 0, 79, '3-5-2', 0.4, { deu: 6, gal: 2, bal: 2.4, rom: 1 }, ['#d3121f', '#ffffff', 0, '#ffffff', '#d3121f', '#ffffff'], ['#f6f6f4', '#d3121f', 6, '#d3121f', '#f6f6f4', '#d3121f'], '#33b1e8'],
  ['JPN', 'Japan', 3, 79, '4-2-3-1', 0.65, { nip: 10 }, ['#15307f', '#ffffff', 7, '#15307f', '#15307f', '#ffffff'], ['#f7f7f5', '#d3121f', 6, '#f7f7f5', '#f7f7f5', '#15307f'], '#f0c419'],
  ['SEN', 'Senegal', 2, 79, '4-3-3', 0.5, { sen: 10 }, ['#f5f5f2', '#0c8a4a', 5, '#f5f5f2', '#f5f5f2', '#0c8a4a'], ['#0c7a43', '#ffd12e', 6, '#0c7a43', '#0c7a43', '#ffffff'], '#ff8a1f'],
  ['DEN', 'Denmark', 0, 79, '4-3-3', 0.55, { sca: 10 }, ['#c8102e', '#ffffff', 5, '#ffffff', '#c8102e', '#ffffff'], ['#f6f6f4', '#c8102e', 6, '#c8102e', '#f6f6f4', '#c8102e'], '#58c322'],
  ['TUR', 'T\u00fcrkiye', 0, 79, '4-2-3-1', 0.5, { tur: 10 }, ['#f6f6f4', '#d3121f', 6, '#f6f6f4', '#f6f6f4', '#d3121f'], ['#c8102e', '#ffffff', 0, '#c8102e', '#c8102e', '#ffffff'], '#33c3a6'],
  ['NOR', 'Norway', 0, 79, '4-3-3', 0.5, { sca: 10 }, ['#ba0c2f', '#14234f', 5, '#ffffff', '#14234f', '#ffffff'], ['#f6f6f4', '#14234f', 7, '#14234f', '#f6f6f4', '#14234f'], '#ffcf24'],
  ['ECU', 'Ecuador', 1, 78, '4-3-3', 0.5, { esp: 10 }, ['#ffdd1a', '#14357f', 5, '#14357f', '#c8102e', '#14357f'], ['#14357f', '#ffdd1a', 6, '#14357f', '#14357f', '#ffdd1a'], '#49c06a'],
  ['USA', 'United States', 4, 78, '4-3-3', 0.6, { eng: 6, esp: 3, deu: 1, gha: 1.4 }, ['#f5f5f3', '#b31942', 2, '#0a3161', '#f5f5f3', '#0a3161'], ['#0a3161', '#b31942', 7, '#0a3161', '#0a3161', '#ffffff'], '#ffb52e'],
  ['MEX', 'Mexico', 4, 78, '4-3-3', 0.55, { esp: 10 }, ['#0b6b45', '#ffffff', 5, '#ffffff', '#c8102e', '#ffffff'], ['#f3efe2', '#7a1f2b', 6, '#7a1f2b', '#f3efe2', '#7a1f2b'], '#ff8a1f'],
  ['AUT', 'Austria', 0, 78, '4-2-3-1', 0.75, { deu: 8, bal: 2 }, ['#c8202e', '#ffffff', 6, '#ffffff', '#c8202e', '#ffffff'], ['#17181b', '#8fd8c8', 5, '#17181b', '#17181b', '#8fd8c8'], '#ffd12e'],
  ['KOR', 'South Korea', 3, 77, '4-2-3-1', 0.6, { kor: 10 }, ['#d9243a', '#17181b', 7, '#17181b', '#d9243a', '#ffffff'], ['#17181b', '#d9243a', 6, '#17181b', '#17181b', '#f7c9d2'], '#46b4f0'],
  ['ALG', 'Algeria', 2, 77, '4-3-3', 0.45, { arb: 10 }, ['#f6f6f4', '#0a7a42', 5, '#f6f6f4', '#f6f6f4', '#0a7a42'], ['#0a7a42', '#ffffff', 7, '#0a7a42', '#0a7a42', '#ffffff'], '#ffb52e'],
  ['CIV', 'Ivory Coast', 2, 77, '4-3-3', 0.5, { sen: 10 }, ['#ff7f1a', '#ffffff', 5, '#ff7f1a', '#ff7f1a', '#ffffff'], ['#f6f6f4', '#0a8a4a', 6, '#f6f6f4', '#f6f6f4', '#0a6b3a'], '#3aa0ff'],
  ['EGY', 'Egypt', 2, 76, '4-3-3', 0.35, { arb: 10 }, ['#c8102e', '#17181b', 5, '#17181b', '#17181b', '#ffffff'], ['#f6f6f4', '#c8102e', 3, '#17181b', '#f6f6f4', '#17181b'], '#58c322'],
  ['IRN', 'Iran', 3, 76, '4-4-2', 0.3, { per: 10 }, ['#f6f6f4', '#c8202e', 6, '#f6f6f4', '#f6f6f4', '#c8202e'], ['#c8202e', '#ffffff', 0, '#c8202e', '#c8202e', '#ffffff'], '#46b4f0'],
  ['POL', 'Poland', 0, 76, '3-5-2', 0.35, { pol: 10 }, ['#f6f6f4', '#d3121f', 5, '#d3121f', '#f6f6f4', '#d3121f'], ['#d3121f', '#ffffff', 6, '#ffffff', '#d3121f', '#ffffff'], '#ffb52e'],
  ['CAN', 'Canada', 4, 76, '4-4-2', 0.65, { eng: 6, gal: 2.5, gha: 1.5 }, ['#d3121f', '#8f0d17', 7, '#d3121f', '#d3121f', '#ffffff'], ['#f6f6f4', '#d3121f', 5, '#f6f6f4', '#f6f6f4', '#d3121f'], '#8f98a3'],
  ['AUS', 'Australia', 3, 75, '4-4-2', 0.5, { eng: 8, bal: 1, gha: 0.6 }, ['#ffcd1f', '#0b6b45', 5, '#0b6b45', '#ffcd1f', '#0b6b45'], ['#12304a', '#ffcd1f', 6, '#12304a', '#12304a', '#ffcd1f'], '#c05ad6'],
  ['SCO', 'Scotland', 0, 75, '3-5-2', 0.5, { sco: 6, eng: 5 }, ['#152348', '#ffffff', 5, '#ffffff', '#152348', '#ffffff'], ['#f2c9d6', '#152348', 6, '#152348', '#f2c9d6', '#152348'], '#ffcf24'],
  ['PAR', 'Paraguay', 1, 75, '4-4-2', 0.4, { esp: 10 }, ['#d3202e', '#ffffff', 1, '#1a3f8f', '#1a3f8f', '#1a3f8f'], ['#1a2f6b', '#8fcdea', 6, '#1a2f6b', '#1a2f6b', '#ffffff'], '#58c322'],
  ['GHA', 'Ghana', 2, 75, '4-2-3-1', 0.5, { gha: 10 }, ['#f6f6f4', '#17181b', 6, '#f6f6f4', '#f6f6f4', '#17181b'], ['#ffcd1f', '#c8102e', 5, '#17181b', '#ffcd1f', '#17181b'], '#49c06a'],
  ['TUN', 'Tunisia', 2, 74, '4-3-3', 0.35, { arb: 10 }, ['#d3121f', '#ffffff', 5, '#d3121f', '#d3121f', '#ffffff'], ['#f6f6f4', '#d3121f', 6, '#f6f6f4', '#f6f6f4', '#d3121f'], '#33b1e8'],
  ['COD', 'DR Congo', 2, 74, '4-3-3', 0.45, { sen: 10 }, ['#2f8fdc', '#f7d618', 3, '#2f8fdc', '#2f8fdc', '#ffffff'], ['#c8202e', '#f7d618', 5, '#c8202e', '#c8202e', '#ffffff'], '#58c322'],
  ['RSA', 'South Africa', 2, 73, '4-2-3-1', 0.45, { zul: 10, eng: 1 }, ['#ffc72c', '#0b7a4a', 5, '#0b7a4a', '#ffc72c', '#0b7a4a'], ['#0b6b45', '#ffc72c', 6, '#0b6b45', '#0b6b45', '#ffc72c'], '#c05ad6'],
  ['PAN', 'Panama', 4, 73, '4-3-3', 0.45, { esp: 10 }, ['#d3202e', '#ffffff', 0, '#d3202e', '#d3202e', '#ffffff'], ['#f6f6f4', '#1a3f8f', 3, '#1a3f8f', '#f6f6f4', '#1a3f8f'], '#ffd12e'],
  ['UZB', 'Uzbekistan', 3, 73, '3-5-2', 0.4, { uzb: 10 }, ['#f6f6f4', '#1c8fd6', 6, '#f6f6f4', '#f6f6f4', '#1c6fb0'], ['#1c7fc9', '#ffffff', 7, '#1c7fc9', '#1c7fc9', '#ffffff'], '#ff9f1a'],
  ['KSA', 'Saudi Arabia', 3, 72, '4-3-3', 0.4, { arb: 10 }, ['#0b7a45', '#ffffff', 5, '#0b7a45', '#0b7a45', '#ffffff'], ['#f6f6f4', '#0b7a45', 6, '#f6f6f4', '#f6f6f4', '#0b7a45'], '#ffb52e'],
  ['QAT', 'Qatar', 3, 72, '5-3-2', 0.3, { arb: 10 }, ['#7a1533', '#ffffff', 5, '#7a1533', '#7a1533', '#ffffff'], ['#f6f6f4', '#7a1533', 6, '#f6f6f4', '#f6f6f4', '#7a1533'], '#46c96f'],
  ['IRQ', 'Iraq', 3, 72, '4-2-3-1', 0.4, { arb: 10 }, ['#0c7a4a', '#ffffff', 6, '#ffffff', '#0c7a4a', '#ffffff'], ['#f6f6f4', '#0c7a4a', 5, '#0c7a4a', '#f6f6f4', '#0c7a4a'], '#ffcf24'],
  ['CPV', 'Cape Verde', 2, 71, '4-3-3', 0.45, { lus: 10 }, ['#123a9c', '#c8202e', 6, '#123a9c', '#123a9c', '#ffffff'], ['#f6f6f4', '#123a9c', 3, '#f6f6f4', '#f6f6f4', '#123a9c'], '#ffd12e'],
  ['JOR', 'Jordan', 3, 71, '3-5-2', 0.35, { arb: 10 }, ['#f6f6f4', '#c8102e', 5, '#f6f6f4', '#f6f6f4', '#17181b'], ['#b8122a', '#ffffff', 6, '#b8122a', '#b8122a', '#ffffff'], '#58c322'],
  ['NZL', 'New Zealand', 5, 70, '4-3-3', 0.4, { eng: 9, sco: 2 }, ['#f6f6f4', '#17181b', 5, '#f6f6f4', '#f6f6f4', '#17181b'], ['#17181b', '#ffffff', 0, '#17181b', '#17181b', '#ffffff'], '#33b1e8'],
  ['HAI', 'Haiti', 4, 69, '4-3-3', 0.45, { hai: 8, gal: 3 }, ['#14318c', '#d3202e', 5, '#d3202e', '#14318c', '#ffffff'], ['#d3202e', '#14318c', 6, '#14318c', '#d3202e', '#ffffff'], '#ffd12e'],
  ['CUW', 'Cura\u00e7ao', 4, 69, '4-3-3', 0.4, { cuw: 5, ned: 4, lus: 1.5 }, ['#12469c', '#f9e81e', 6, '#12469c', '#12469c', '#ffffff'], ['#f6f6f4', '#12469c', 5, '#f6f6f4', '#f6f6f4', '#12469c'], '#ff7f1a'],
  /* Not in the field by default. Choose one and it takes the place of the weakest side from its region. */
  ['NGA', 'Nigeria', 2, 78, '4-3-3', 0.55, { gha: 10 }, ['#0a8a4a', '#ffffff', 1, '#ffffff', '#0a8a4a', '#ffffff'], ['#f6f6f4', '#0a8a4a', 5, '#0a8a4a', '#f6f6f4', '#0a6b3a'], '#ff8a1f'],
  ['SWE', 'Sweden', 0, 78, '4-4-2', 0.5, { sca: 10 }, ['#ffd12e', '#1157a6', 5, '#1157a6', '#ffd12e', '#1157a6'], ['#14305f', '#ffd12e', 6, '#14305f', '#14305f', '#ffd12e'], '#58c322'],
  ['UKR', 'Ukraine', 0, 77, '4-3-3', 0.45, { ukr: 10, pol: 2 }, ['#ffd91f', '#1a5fc4', 5, '#ffd91f', '#ffd91f', '#1a4fa0'], ['#1a5fc4', '#ffd91f', 6, '#1a5fc4', '#1a5fc4', '#ffd91f'], '#ff7f3f'],
  ['SRB', 'Serbia', 0, 77, '3-5-2', 0.4, { bal: 10 }, ['#c1202e', '#d9b15a', 5, '#c1202e', '#c1202e', '#ffffff'], ['#f6f6f4', '#c1202e', 6, '#f6f6f4', '#f6f6f4', '#152657'], '#33b1e8'],
  ['CMR', 'Cameroon', 2, 76, '4-3-3', 0.45, { sen: 7, gha: 3 }, ['#0b7a4a', '#c8202e', 5, '#c8202e', '#ffd12e', '#ffd12e'], ['#ffd12e', '#0b7a4a', 6, '#0b7a4a', '#ffd12e', '#0b7a4a'], '#46b4f0'],
  ['CHI', 'Chile', 1, 75, '4-3-3', 0.7, { esp: 10 }, ['#d3202e', '#ffffff', 0, '#1a3f8f', '#ffffff', '#ffffff'], ['#f6f6f4', '#d3202e', 5, '#f6f6f4', '#f6f6f4', '#1a3f8f'], '#58c322'],
  ['IRL', 'Ireland', 0, 74, '3-5-2', 0.4, { irl: 6, eng: 5 }, ['#0c8a4f', '#ffffff', 5, '#ffffff', '#0c8a4f', '#ffffff'], ['#f6f6f4', '#0c8a4f', 6, '#0c8a4f', '#f6f6f4', '#0c8a4f'], '#ff8a1f'],
  ['JAM', 'Jamaica', 4, 72, '4-4-2', 0.45, { eng: 10 }, ['#ffd12e', '#17181b', 5, '#17181b', '#ffd12e', '#17181b'], ['#17181b', '#ffd12e', 6, '#17181b', '#17181b', '#ffd12e'], '#46c96f'],
  ['IND', 'India', 3, 68, '4-2-3-1', 0.5, { ind: 10 }, ['#1c5fc4', '#ff8a1f', 5, '#1c5fc4', '#1c5fc4', '#ffffff'], ['#f6f6f4', '#1c5fc4', 6, '#f6f6f4', '#f6f6f4', '#1c5fc4'], '#49c06a'],
];
const LGCLUBS = CLUBS.slice();                               // league clubs only, for the career
const NATS = NATIONS_RAW.map(([tag, name, reg, ov, form, press, mix, h, a, gk]) => { const K = (k) => ({ a: k[0], b: k[1], pat: k[2], sh: k[3], so: k[4], nu: k[5] }); return { code: '@' + tag, tag, name, reg, ovr: ov, form, press, mix, crest: [0, 0, 'star'], home: K(h), away: K(a), gk, sp: '', nat: true }; });
CLUBS.push(...NATS);
const NATL = { id: 'NAT', name: 'World Nations Cup', short: 'National teams', clubs: NATS.slice(0, 48).map((c) => c.code), reserve: NATS.slice(48).map((c) => c.code), mix: {}, home: {} };
const MGROUPS = [...GROUPS, NATL], tagOf = (c) => c.tag || c.code, isNat = (code) => code[0] === '@';
/* World ranking: by strength, with a fixed tie-break, so there is always an order. */
const WRANK = NATS.slice().sort((a, b) => b.ovr - a.ovr || NATS.indexOf(a) - NATS.indexOf(b)).map((c) => c.code), rankOf = (code) => WRANK.indexOf(code) + 1;

/* Forty names on the provisional list, always the same people for the same country. The first 26 are the natural squad: three goalkeepers and cover everywhere. */
const NATB = 'GK CB CB FB FB DM CM CM AM W W ST CB FB ST GK CB FB DM CM W W AM ST CM GK CB FB DM CM W ST GK CB FB CM AM W ST CB'.split(' ');
function makeNation(c) {
  const ni = NATS.indexOf(c), r = mulberry(9100 + ni * 733), used = new Set(), stars = new Set([floor(r() * 12), 6 + floor(r() * 6)]), kid = 12 + floor(r() * 13), out = [], byO = LGCLUBS.slice().sort((a, b) => a.ovr - b.ovr);
  NATB.forEach((role, i) => {
    const core = i < 12, age = i === kid ? 17 + floor(r() * 3) : core ? 22 + floor(r() * 11) : 19 + floor(r() * 16), base = c.ovr + (core ? r() * 6 - 2.6 + (stars.has(i) ? 2 + r() * 3 : 0) : i < 26 ? -2.6 - r() * 4.2 + (i === kid ? 3 : 0) : -5.5 - r() * 5.5) - (age > 33 ? 1 : 0); let pool = weighted(r, c.mix), last = '', n = 0;
    const free = (k) => NAMES[k].filter((q) => !used.has(q)); if (!free(pool).length) { const o = Object.keys(c.mix).filter((k) => free(k).length); if (o.length) pool = pick2(r, o); } const l = free(pool); last = l.length ? pick2(r, l) : pick2(r, NAMES[pool]);
    const p = mkPerson(r, role, base, pool, c.tag, age); PID--; p.id = 100000 + ni * 100 + i; p.last = last; if (used.has(last)) p.sn = last; used.add(last); while (p.sn && out.some((q) => q.last === last && q.first === p.first)) p.first = pick2(r, FIRST);
    const o = ovr(p), near = byO.filter((k) => abs(k.ovr - o) < 5); p.cl = (near.length ? pick2(r, near) : byO[floor(r() * byO.length)]).code; p.caps = max(0, Math.round((age - 19) * (core ? 5.5 : 2.6) * (0.5 + r() * 0.7))); p.ig = Math.round(p.caps * (0.02 + r() * 0.05) * ({ ST: 9, W: 5.5, AM: 5, CM: 2.4, DM: 1, FB: 0.8, CB: 1.2, GK: 0 })[role]); p.i40 = i; out.push(p);
  }); return spreadLooks(out);
}
/* Shirt numbers run from 1 to 26 and number 1 always belongs to a goalkeeper. */
function natNumbers(L) {
  const T = { GK: [1, 12, 23], CB: [4, 5, 15, 25], FB: [2, 3, 13, 22], DM: [6, 16], CM: [8, 14, 18, 26], AM: [10, 20], W: [7, 11, 17, 21], ST: [9, 19, 24] }, used = new Set(), s = L.slice().sort((a, b) => ovr(b) - ovr(a)); for (const p of s) { p.num = (T[p.role] || []).find((q) => !used.has(q)) || 0; if (p.num) used.add(p.num); } for (const p of s) if (!p.num) { let n = 2; while (used.has(n)) n++; p.num = n; used.add(n); } return L;
}
const natCache = new Map(), nationOf = (c) => { if (!natCache.has(c.code)) natCache.set(c.code, makeNation(c)); return natCache.get(c.code); };
/* ============================================================
   7. PLAYERS: movement, ball control and the action state machine
   ============================================================ */
const M = {
  mode: 11, state: 'idle', stateT: 0, t: 0, teams: [], players: [], ref: null, lines: [], all: [],
  score: [0, 0], half: 1, clock: 0, stop: 0, added: 0, mins: 6, diff: 1,
  poss: 0, possT: 0, pass: null, shot: null, sp: null, pend: null, st: null, goals: [], excite: 0, icT: 0, slow: 1, lastCut: 0, seats: [],
};
/* A seat is one person holding one device. A match has none (CPU v CPU), one, or two: on opposite sides or sharing a team. */
const mkSeat = (i) => ({ i, team: 0, dev: 'any', active: null, next: null, lock: 0, mods: {}, ctl: { x: 0, z: 0, sprint: false, close: false, fin: false, chip: false, press2: false, rush: false, contain: false, charge: null } });
const SEATS = [mkSeat(0), mkSeat(1)];
for (const k of ['active', 'next', 'lock']) Object.defineProperty(M, k, { get: () => (M.seats.length ? M.seats[0][k] : null), set: (v) => { if (M.seats.length) M.seats[0][k] = v; } });          // shorthand for the first player
Object.defineProperty(M, 'userTeam', { get: () => (M.seats.length ? M.seats[0].team : 0) });
Object.defineProperty(M, 'demo', { get: () => !M.seats.length });
const other = (T) => M.teams[1 - T.id];
const seatOf = (p) => { for (const s of M.seats) if (s.active === p) return s; return null; };
const isUser = (p) => seatOf(p) !== null;
const inBox = (x, z, side) => abs(x - side * P.L / 2) <= P.box && abs(z) <= P.boxW / 2 && abs(x) <= P.L / 2 + 0.2;  // side = sign of the goal
const fx = (p) => sin(p.h), fz = (p) => cos(p.h);

function mkPlayer(T, i, info) {
  return {
    T, team: T ? T.id : 2, i, cell: T ? T.id * 11 + i : 24, id: 0, info, role: info.role, gk: info.role === 'GK', slot: info.slot, num: info.num, name: info.last,
    vmax: 6.85 + (info.pace - 50) / 47 * 2.05, acc: 8.6 + (info.pace - 50) / 47 * 3.2,
    x: 0, y: 0, z: 0, vx: 0, vy: 0, vz: 0, h: 0, mx: 0, mz: 0, face: null, hx: 0, hz: 0, act: null, q: null, noTouch: 0, touchT: 0, stealT: 0, tackT: 0,
    stam: info.fit === undefined ? 1 : info.fit, fit: info.fit === undefined ? 1 : info.fit, sprint: false, close: false, task: 'home', tx: 0, tz: 0, think: rnd() * 0.2, dec: 0, hold: 0, run: null, runCd: rand(1, 4), mark: null, off: false, cards: 0, out: false, hurt: 0,
    ic: 99, icx: 0, icz: 0, icy: 0, seen: 0, an: null,
  };
}
const pressureOn = (p) => { let d = 99; for (const o of other(p.T).players) if (!o.out) d = min(d, dist2(o.x, o.z, p.x, p.z)); return sat((4.2 - d) / 3.4); };

/* Steering request: jog, run or sprint toward a point with a soft arrival. */
function go(p, tx, tz, sp, stopR = 0.35) {
  const dx = tx - p.x, dz = tz - p.z, d = hypot(dx, dz);
  if (d < stopR) { p.mx = p.mz = 0; return d; }
  const v = min(sp, d * 2.6 + 0.4); p.mx = dx / d * v; p.mz = dz / d * v; return d;
}
const turnTo = (p, a, h, rate) => { const d = wrapPi(a - p.h); p.h = wrapPi(p.h + clamp(d, -rate * h, rate * h)); };
const topSpeed = (p) => p.vmax * (0.84 + 0.16 * sat(p.stam * 2.2)) * (0.94 + 0.06 * sat((p.fit - 0.35) / 0.45)) * (p.T && !p.T.user ? DIFFS[M.diff].pace : 1);

function integrate(p, h) {
  const sp = hypot(p.vx, p.vz), dvx = p.mx - p.vx, dvz = p.mz - p.vz, dv = hypot(dvx, dvz);
  if (dv > 1e-4) {
    const al = sp > 0.1 ? (dvx * p.vx + dvz * p.vz) / (dv * sp) : 1, A = p.acc * (isUser(p) ? 1.22 : 1);
    const a = al > 0 ? A * (1 - 0.6 * sat(sp / p.vmax)) : lerp(A * 1.05, A * 1.55, -al), st = min(1, a * h / dv);
    p.vx += dvx * st; p.vz += dvz * st;
  }
  p.x += p.vx * h; p.z += p.vz * h;
  if (p.face !== null) turnTo(p, p.face, h, 10); else if (sp > 0.7) turnTo(p, atan2(p.vx, p.vz), h, lerp(15, 8.5, sat(sp / 8)));
  const lx = p.free ? 99 : P.L / 2 + 4, lz = p.free ? 99 : P.W / 2 + 3.4; p.x = clamp(p.x, -lx, lx); p.z = clamp(p.z, -lz, lz);
  if (p.y > 0 || p.vy > 0) { p.y += p.vy * h; p.vy -= GRAV * h; if (p.y <= 0) { p.y = 0; p.vy = 0; } }
  p.fit = max(0.3, p.fit - (sp > 6.2 ? 0.0042 : sp > 3 ? 0.0011 : 0.0002) * (1.42 - p.info.phys / 180) * (6 / M.mins) * h);          // legs go over ninety minutes, however long those minutes are
  p.stam = clamp(p.stam + (sp > 6.4 ? -0.05 * (1.45 - p.info.phys / 170) : sp > 4.8 ? 0.012 : 0.045) * h, 0.04, p.fit);
}
/* Soft body separation, with strength deciding shoulder-to-shoulder duels. */
function separate() {
  const a = M.all, n = a.length;
  for (let i = 0; i < n; i++) {
    const p = a[i]; if (p.out) continue;
    for (let j = i + 1; j < n; j++) {
      const q = a[j]; if (q.out) continue;
      const dx = q.x - p.x, dz = q.z - p.z; if (dx > 0.8 || dx < -0.8 || dz > 0.8 || dz < -0.8) continue;
      const d = hypot(dx, dz), R = (p.act && p.act.k === 'fall') || (q.act && q.act.k === 'fall') || p.y > 0.2 || q.y > 0.2 ? 0.42 : 0.74;
      if (d >= R || d < 1e-4) continue;
      const pen = R - d, nx = dx / d, nz = dz / d, mp = p.info.phys + (p.gk ? 40 : 0), mq = q.info.phys + (q.gk ? 40 : 0), wp = mq / (mp + mq);
      p.x -= nx * pen * wp; p.z -= nz * pen * wp; q.x += nx * pen * (1 - wp); q.z += nz * pen * (1 - wp);
      const rv = (q.vx - p.vx) * nx + (q.vz - p.vz) * nz;
      if (rv < 0) { const k = rv * 0.55; p.vx += nx * k * wp; p.vz += nz * k * wp; q.vx -= nx * k * (1 - wp); q.vz -= nz * k * (1 - wp); if (rv < -4.5) Bus.emit('bump', { x: p.x, z: p.z }); }
    }
  }
}

/* ---- Possession ---- */
function setPoss(t) { if (M.poss !== t) { M.poss = t; M.possT = 0; for (const p of M.players) { p.run = null; p.mark = null; } } }
function gainBall(p) {
  const prev = ball.last, T = p.T;
  if (p.off && M.pass && M.state === 'play') { p.off = false; return offside(p); }
  if (M.pass && M.pass.from.team === p.team && M.pass.from !== p) { T.st.passOk++; M.pass.from.assistT = M.t; T.lastPasser = M.pass.from; }
  if (prev && prev.team !== p.team) { T.lastPasser = null; if (M.pass && !p.gk) T.st.int++; }
  ball.owner = p; ball.last = p; ball.lastTeam = p.team; ball.held = null; ball.still = 0; M.pass = null; M.shot = null;
  for (const q of M.players) q.off = false;
  p.hold = 0; p.touchT = 0.1; p.run = null; p.dec = T.user && !M.demo ? 0.1 : DIFFS[M.diff].hold * rand(0.5, 1.1) * (1 - 0.6 * pressureOn(p));
  setPoss(p.team);
  if (T.user && !M.demo) setActive(p);
  Bus.emit('trap', { x: ball.x, z: ball.z, p });
}
function touchBall(p) { ball.last = p; ball.lastTeam = p.team; for (const q of M.players) if (q.team !== p.team || q === p) q.off = false; }

/* First touch: kill the pace and lay the ball into the direction the player wants to go. */
function firstTouch(p) {
  const b = ball, rel = hypot(b.vx - p.vx, b.vz - p.vz), skill = sat((p.info.drib - 45) / 50);
  const ml = hypot(p.mx, p.mz), dx = ml > 0.5 ? p.mx / ml : fx(p), dz = ml > 0.5 ? p.mz / ml : fz(p);
  const push = (ml > 6 ? 5.2 : ml > 1 ? 3.0 : 0.9) + (p.close ? -1 : 0), keep = clamp(rel / 26, 0, 0.42) * (1.05 - 0.75 * skill);
  const bx = b.vx, bz = b.vz;
  b.vx = p.vx * 0.55 + dx * push + bx * keep; b.vz = p.vz * 0.55 + dz * push + bz * keep;
  b.vy = b.y > 0.35 ? -0.6 : rel > 12 ? rand(0.4, 1.3) * (1 - skill) : 0;
  b.wx = b.vz / BR; b.wz = -b.vx / BR; b.wy = 0;
  if (p.an) p.an.trap = b.y > 0.7 ? 2 : 1;
}

/* Physical dribbling: the ball is a free body and each touch plays it to where the feet will be next. */
function dribble(p, h) {
  const b = ball; p.touchT -= h; p.hold += h;
  const dx = b.x - p.x, dz = b.z - p.z, d = hypot(dx, dz);
  if (d > 2.7 || b.y > 1.4) { b.owner = null; return; }
  if (p.act && p.act.k === 'kick' && !p.act.done) {          // guide the ball to the striking foot while the leg swings back
    const s = p.act.foot * ({ shot: 0.3, lob: 0.27, cross: 0.3, clear: 0.3, chip: 0.22 }[p.act.type] || 0.19), gx = p.x + fx(p) * 0.52 + fz(p) * s, gz = p.z + fz(p) * 0.52 - fx(p) * s, k = 1 - exp(-16 * h);
    b.vx = lerp(b.vx, p.vx + (gx - b.x) * 9, k); b.vz = lerp(b.vz, p.vz + (gz - b.z) * 9, k); return;
  }
  const ms = hypot(p.mx, p.mz), sp = hypot(p.vx, p.vz);
  if (ms < 0.4) {
    if (d < 1.3) { const gx = p.x + fx(p) * 0.46, gz = p.z + fz(p) * 0.46, k = 1 - exp(-10 * h); b.vx = lerp(b.vx, p.vx + (gx - b.x) * 5, k); b.vz = lerp(b.vz, p.vz + (gz - b.z) * 5, k); }
    return;
  }
  const ux = p.mx / ms, uz = p.mz / ms, bs = hypot(b.vx, b.vz), al = bs > 0.5 ? (b.vx * ux + b.vz * uz) / bs : 1;
  const sharp = al < 0.8 && p.touchT < (p.close ? 0.3 : 0.24), reach = sp > 6.5 ? 1.12 : 0.98;
  if (d < reach && b.y < 0.45 && (p.touchT <= 0 || sharp)) {
    const T = p.close ? 0.21 : ms > 6.4 ? 0.44 : 0.33, lead = p.close ? 0.36 : ms > 6.4 ? 0.95 : 0.56, ev = 0.55;
    const ex = lerp(p.vx, p.mx, ev), ez = lerp(p.vz, p.mz, ev), nx = p.x + ex * T + ux * lead, nz = p.z + ez * T + uz * lead;
    let vx = (nx - b.x) / T, vz = (nz - b.z) / T, v = hypot(vx, vz); const fr = v + (0.6 + 0.045 * v + dragK(v) * v * v) * T * 0.5, cap = ms * 1.5 + 2.4;
    if (v > 0.01) { const k = min(fr, cap) / v; vx *= k; vz *= k; }
    const e = (1 - sat((p.info.drib - 45) / 50)) * (ms > 6.4 ? 0.9 : 0.35); vx += gauss() * e * 0.5; vz += gauss() * e * 0.5;
    b.vx = vx; b.vz = vz; b.vy = ms > 6.4 ? 0.35 : 0; b.wx = vz / BR; b.wz = -vx / BR; b.wy = 0; p.touchT = T;
    touchBall(p); if (p.an) { p.an.touch = 1; if (sharp && al < 0.35 && sp > 2.5) p.an.cut = sign(ux * p.vz - uz * p.vx) || 1; }
    Bus.emit('touch', { x: b.x, z: b.z, v: hypot(vx, vz) });
  } else if (p.touchT < 0.12 && d > 0.55) { const k = 2.4 * h; b.vx += (ux * ms - b.vx) * k * 0.6; b.vz += (uz * ms - b.vz) * k * 0.6; }
}

/* ---- Kicking ---- */
const WIND = { shot: 0.17, pass: 0.085, through: 0.095, lob: 0.13, cross: 0.14, clear: 0.13, chip: 0.12, punt: 0.3, gthrow: 0.32, throwin: 0.34 };
function startKick(p, type, power, o = {}) {
  const side = (ball.x - p.x) * fz(p) - (ball.z - p.z) * fx(p), W = (WIND[type] || 0.12) + (type === 'shot' ? 0.06 * power : 0);
  p.act = { k: 'kick', type, power, t: 0, W: o.quick ? min(W, o.quick) : W, D: W + (type === 'shot' ? 0.42 : 0.26), done: false, foot: abs(side) > 0.05 ? sign(side) : (p.num % 4 ? -1 : 1), ...o };
  p.q = null;
  Bus.emit('windup', { p, type, power });
}
const aimSign = (p) => { const g = other(p.T).players[0]; const d = g ? -(g.z - lerp(p.z, 0, 0.75)) : 0; return abs(d) > 0.25 ? sign(d) : p.z > 0 ? -1 : 1; };
function shotTarget(p, a) {                                 // where in the goal mouth the player is trying to put it
  const hw = P.gw / 2 - 0.32; let z;
  if (a.tz !== undefined) z = a.tz; else if (a.aim && abs(a.az) > 0.22) z = clamp(a.az * 1.35, -1, 1) * hw; else z = aimSign(p) * hw * 0.72;
  const pw = a.power; let y = a.ty !== undefined ? a.ty : pw < 0.3 ? 0.28 : 0.3 + ((pw - 0.3) / 0.7) ** 1.6 * 2.2;
  if (a.fin) y = min(y + 0.25, P.gh - 0.38); return [z, y];
}
function kickErr(p, a) {
  const cpu = !p.T.user || M.demo, ft = ball.owner !== p, body = abs(wrapPi(atan2(a.gx - p.x, a.gz - p.z) - p.h)) / PI;
  return (1 + 0.8 * pressureOn(p) + 1.1 * body + (ft ? 0.45 : 0)) * (cpu ? DIFFS[M.diff].err : 0.8) * (1.5 - 0.5 * p.stam);
}
function flyBall(vx, vy, vz, wx, wy, wz) { const b = ball; b.vx = vx; b.vy = vy; b.vz = vz; b.wx = wx; b.wy = wy; b.wz = wz; b.owner = null; b.held = null; b.still = 0; b.bounces = 0; M.icT = 0; }

function doKick(p, a) {
  const T = p.T, dir = T.dir, b = ball, ty0 = a.type, sk = (v) => 1.45 - 0.85 * sat((v - 45) / 50);
  a.done = true; let o, v, to = a.to || null, tx = a.gx, tz = a.gz, kind = 'ground';
  if (ty0 === 'shot' || ty0 === 'chip') {
    const gx = dir * P.L / 2, D = max(3, hypot(gx - b.x, b.z)); a.gx = gx; a.gz = 0;
    let [gz, gy] = shotTarget(p, a); const e = kickErr(p, a) * sk(p.info.shoot) * (a.power > 0.86 ? 1 + (a.power - 0.86) * 5 : 1) * (a.fin ? 0.72 : 1), s = 0.046 * D;
    gz += gauss() * s * e; gy = max(0.12, gy + gauss() * s * e * 0.62);
    if (ty0 === 'chip') { o = solveLoft(b.x, b.y, b.z, gx + dir * 0.4, gz, 0.9, D < 12 ? 1.02 : 0.86, 0, 34); }
    else {
      v = (16.5 + 15.5 * a.power + (p.info.shoot - 75) * 0.07) * (a.fin ? 0.8 : 1) * (b.y > 0.5 ? 0.92 : 1);
      const cs = (sign(gz) || 1) * dir, side = a.fin ? cs * (44 + 16 * a.power) : cs * gauss() * 5, top = a.fin ? 4 : a.power > 0.72 ? 16 + 22 * (a.power - 0.72) / 0.28 : -4;
      o = solveStrike(b.x, b.y, b.z, gx, gy, gz, v, side, top);
    }
    flyBall(o.vx, o.vy, o.vz, o.wx, o.wy, o.wz);
    const on = abs(gz) < P.gw / 2 && gy < P.gh; T.st.shots++; if (on) T.st.target++;
    M.shot = { by: p, t: 0, on, z: gz, y: gy, D, pw: a.power, fin: a.fin, chip: ty0 === 'chip' }; M.pass = null; p.lastShot = M.t;
    Bus.emit('kick', { p, power: 0.55 + 0.45 * a.power, type: 'shot', x: b.x, y: b.y, z: b.z, D });
  } else if (ty0 === 'pass' || ty0 === 'through') {
    const D = max(1.5, hypot(tx - b.x, tz - b.z)), e = kickErr(p, a) * sk(p.info.pass) * 0.017, an = atan2(tx - b.x, tz - b.z) + gauss() * e;
    const va = a.va || clamp(5.4 + D * 0.085 + a.power * 4, 5.5, 11.5); v = clamp(rollSpeed(D, va), 6, 27) * (1 + gauss() * 0.025);
    const vx = sin(an) * v, vz = cos(an) * v; flyBall(vx, b.y > 0.4 ? 0.6 : 0, vz, vz / BR, 0, -vx / BR);
    Bus.emit('kick', { p, power: 0.2 + v / 70, type: ty0, x: b.x, y: b.y, z: b.z, to, tx, tz });
  } else if (ty0 === 'throwin' || ty0 === 'gthrow') {
    const y0 = ty0 === 'throwin' ? 2.15 : 1.7; b.x = p.x + fx(p) * 0.35; b.z = p.z + fz(p) * 0.35; b.y = y0; if (ty0 === 'throwin') b.z = clamp(b.z, -P.W / 2 + 0.04, P.W / 2 - 0.04); const D = hypot(tx - b.x, tz - b.z);
    if (ty0 === 'gthrow' && D < 17) { const an = atan2(tx - b.x, tz - b.z); v = rollSpeed(D, 5); b.y = 0.3; flyBall(sin(an) * v, 0, cos(an) * v, cos(an) * v / BR, 0, -sin(an) * v / BR); }
    else { o = solveLoft(b.x, b.y, b.z, tx + gauss() * 0.4, tz + gauss() * 0.4, D < 12 ? 0.5 : 0.9, D < 12 ? 0.24 : 0.52, 0, 8); flyBall(o.vx, o.vy, o.vz, o.wx, o.wy, o.wz); }
    kind = 'throw'; Bus.emit('throw', { p });
  } else {                                                  // lob, cross, clear, punt
    const D = max(6, hypot(tx - b.x, tz - b.z)), e = kickErr(p, a) * sk(p.info.pass) * 0.034 * D, cr = ty0 === 'cross';
    if (ty0 === 'punt') { b.x = p.x + fx(p) * 0.6; b.z = p.z + fz(p) * 0.6; b.y = 0.55; }
    const ang = a.ang || (cr ? lerp(0.42, 0.56, sat(D / 45)) : ty0 === 'clear' ? 0.72 : ty0 === 'punt' ? 0.78 : lerp(0.78, 0.6, sat(D / 45)));
    const cs = (sign(p.z) || 1) * dir, side = cr ? cs * -38 : 0;
    o = solveLoft(b.x, b.y, b.z, tx + gauss() * e, tz + gauss() * e, cr ? 1.55 : D > 14 && to && ty0 === 'lob' ? 0.95 : BR, ang, side, ty0 === 'clear' ? 14 : 30);
    flyBall(o.vx, o.vy, o.vz, o.wx, o.wy, o.wz); kind = 'air';
    Bus.emit('kick', { p, power: 0.4 + min(0.4, D / 110), type: ty0, x: b.x, y: b.y, z: b.z, to, tx, tz });
  }
  touchBall(p); p.noTouch = 0.42; p.touchT = 0.2;
  if (M.pass === null || ty0 !== 'shot') {
    if (ty0 !== 'shot' && ty0 !== 'chip') { M.pass = { from: p, to, kind, t: 0, x: tx, z: tz, type: ty0 }; if (ty0 !== 'clear') T.st.pass++; M.shot = null; }
  }
  markOffside(p, a.sp);
  if (T.user && to && ty0 !== 'clear') setActive(to, p);
  if (M.sp) setPieceTaken();
}

/* Header or volley contact. The wanted outcome comes from the queued command, or from context when there is none. */
function doHeader(p, a) {
  const b = ball, T = p.T, dir = T.dir; a.done = true;
  const gx = dir * P.L / 2, D = hypot(gx - b.x, b.z), sk = 1.5 - 0.8 * sat((p.info.phys - 45) / 50), cpu = !T.user || M.demo; a.gx = gx; a.gz = 0;
  const e = kickErr(p, a) * sk; let o;
  if (a.type === 'shot') {
    let [gz, gy] = shotTarget(p, { ...a, power: 0.35 }); gz += gauss() * 0.036 * D * e; gy = max(0.15, rand(0.3, 1.5) + gauss() * 0.02 * D * e);
    o = solveStrike(b.x, b.y, b.z, gx, gy, gz, 12.5 + 3.5 * (a.power || 0.6), 0, 0); T.st.shots++; const on = abs(gz) < P.gw / 2 && gy < P.gh; if (on) T.st.target++;
    M.shot = { by: p, t: 0, on, z: gz, y: gy, D, pw: 0.5, head: true }; M.pass = null;
  } else {
    let tx = a.gx2 !== undefined ? a.gx2 : p.x + dir * 12, tz = a.gz2 !== undefined ? a.gz2 : p.z + (p.z > 0 ? 6 : -6); const to = a.to || null;
    const dd = hypot(tx - b.x, tz - b.z); if (dd > 17) { tx = b.x + (tx - b.x) * 17 / dd; tz = b.z + (tz - b.z) * 17 / dd; }
    o = solveLoft(b.x, b.y, b.z, tx + gauss() * e, tz + gauss() * e, 0.5, a.type === 'clear' ? 0.55 : 0.12, 0, 0); M.pass = { from: p, to, kind: 'air', t: 0, x: tx, z: tz, type: 'head' }; M.shot = null;
  }
  flyBall(o.vx, o.vy, o.vz, o.wx, o.wy, o.wz); touchBall(p); p.noTouch = 0.4; markOffside(p); setPoss(p.team);
  if (T.user && M.pass && M.pass.to) setActive(M.pass.to, p);
  Bus.emit('kick', { p, power: 0.32, type: 'head', x: b.x, y: b.y, z: b.z });
}

/* ---- Defending actions ---- */
function startTackle(p) { if (p.act || p.tackT > 0) return; const a = atan2(ball.x - p.x, ball.z - p.z); p.h = wrapPi(p.h + clamp(wrapPi(a - p.h), -0.9, 0.9)); p.act = { k: 'tackle', t: 0, D: 0.44, done: false, foot: chance(0.5) ? 1 : -1 }; p.tackT = 0.62; const s = max(hypot(p.vx, p.vz), 2) + 2.1; p.vx = fx(p) * s * 0.85; p.vz = fz(p) * s * 0.85; }
function startSlide(p, dx, dz) {
  if (p.act || p.tackT > 0) return; const lx = ball.x + ball.vx * 0.22 - p.x, lz = ball.z + ball.vz * 0.22 - p.z, near = hypot(lx, lz) < 5.5;
  const a = near ? atan2(lx, lz) : dx || dz ? atan2(dx, dz) : p.h; p.h = wrapPi(p.h + clamp(wrapPi(a - p.h), -1.5, 1.5));
  const s = clamp(hypot(p.vx, p.vz) + 2.4, 5.6, 9.4); p.act = { k: 'slide', t: 0, D: 1.12, done: false, foot: chance(0.5) ? 1 : -1, v: s }; p.vx = fx(p) * s; p.vz = fz(p) * s; p.tackT = 1.6; Bus.emit('slide', { p, x: p.x, z: p.z });
}
function tackleContact(p, a, slide) {
  const reach = slide ? 1.15 : 0.92, ax = p.x + fx(p) * (slide ? 0.75 : 0.55), az = p.z + fz(p) * (slide ? 0.75 : 0.55), b = ball, o = b.owner;
  const db = dist2(ax, az, b.x, b.z);
  if (!a.done && b.y < 0.7 && db < reach * 0.72 && !b.held && M.state === 'play') {
    const vs = o && o.team !== p.team ? o : null; let win = 1;
    if (vs) {
      const bx = vs.x - p.x, bz = vs.z - p.z, screened = hypot(bx, bz) < dist2(p.x, p.z, b.x, b.z) - 0.1 ? 0.45 : 0;
      win = clamp((isUser(p) ? 0.64 : 0.54) + (p.info.def - vs.info.drib) / 120 + (slide ? 0.12 : 0) - screened - (vs.close ? 0.14 : 0) - (M.t < (vs.feT || 0) + 0.12 ? 0.3 : 0), 0.12, 0.96) * (p.T.user || M.demo ? 1 : clamp(DIFFS[M.diff].tackle + 0.1, 0.42, 1.05));
    }
    a.done = true;
    if (chance(win)) {
      b.owner = null; touchBall(p); if (vs) { p.T.st.tack++; vs.noTouch = 0.45; vs.vx *= 0.55; vs.vz *= 0.55; if (vs.an) vs.an.stumble = 1; }
      const c = slide ? rand(5, 9) : rand(1.5, 3.4), an = p.h + gauss() * (slide ? 0.5 : 0.3); b.vx = sin(an) * c + p.vx * 0.3; b.vz = cos(an) * c + p.vz * 0.3; b.vy = slide ? rand(0, 1.8) : 0; M.icT = 0; M.pass = null; M.shot = null;
      setPoss(p.team); Bus.emit('tackle', { x: b.x, z: b.z, p, slide }); if (!slide) p.noTouch = 0.08; if (slide && vs && chance(0.35)) knock(vs, p, 0); return;
    }
    /* Beaten to it: a late foot can catch the man instead. More careful near your own goal. */
    if (vs && !slide && !a.hit && chance((isUser(p) ? 0.13 : 0.46) * (inBox(vs.x, vs.z, -p.T.dir) ? 0.75 : 1))) { a.hit = true; const late = cos(wrapPi(p.h - vs.h)) > 0.3; knock(vs, p, 1); foul(p, vs, late ? 1 : 0); return; }
    if (vs) Bus.emit('beat', { p: vs, by: p }); if (vs && !slide) { a.D = 0.72; p.vx *= 0.4; p.vz *= 0.4; if (p.an) p.an.stumble = 0.7; }
  }
  if (a.t > 0.05 && !a.hit) for (const q of other(p.T).players) {
    if (q.out || q.act && (q.act.k === 'fall' || q.y > 0.35)) continue; const d = dist2(p.x + fx(p) * (slide ? 0.45 : 0.3), p.z + fz(p) * (slide ? 0.45 : 0.3), q.x, q.z);
    if (d > (slide ? 0.62 : 0.5)) continue; a.hit = true;
    const clean = a.done && b.last === p, behind = cos(wrapPi(p.h - q.h)) > 0.45, hasBall = b.owner === q || dist2(b.x, b.z, q.x, q.z) < 2.2;
    const pf = clean ? (slide && behind ? 0.12 : 0.03) : hasBall ? (slide ? (behind ? 0.85 : 0.58) : isUser(p) ? (behind ? 0.34 : 0.17) : behind ? 0.62 : 0.4) : slide ? 0.5 : isUser(p) ? 0.1 : 0.2;
    if (chance(pf)) { knock(q, p, 1); foul(p, q, slide ? (behind ? 2 : 1) : 0); return; } else if (slide) knock(q, p, 0);
  }
}
function knock(q, by, hard) { if (q.act && q.act.k === 'fall') return; if (ball.owner === q) ball.owner = null; q.act = { k: 'fall', t: 0, D: hard ? 2.05 : 1.45, dir: chance(0.5) ? 1 : -1, v: clamp(hypot(q.vx, q.vz) * 0.75 + 0.6, 1.2, 4.6), h: hypot(q.vx, q.vz) > 1 ? atan2(q.vx, q.vz) : q.h }; q.h = q.act.h; q.q = null; q.vx = q.vx * 0.6 + by.vx * 0.3; q.vz = q.vz * 0.6 + by.vz * 0.3; }

/* ---- Goalkeeper: dive geometry shared by saving logic and animation ---- */
const BODY = 1.24;                                           // pelvis to outstretched gloves
function planDive(p, dz, ty) {
  const d = abs(dz), cap = 1.34, y = clamp(ty, 0.15, P.gh + 0.25);
  let ph = clamp(0.3 + d * 0.62 + (1.15 - y) * 0.22, 0.12, 1.66); const lim = y > cap ? Math.acos(min(1, (y - cap) / BODY)) : 9; ph = min(ph, lim);
  const root = max(0, d - BODY * sin(ph)), py = clamp(y - BODY * cos(ph), 0.24, cap);
  return { ph, root, py, T: clamp(0.2 + root / 4.3 + max(0, py - 0.95) * 0.12, 0.22, 0.95), reach: root + BODY * sin(ph) };
}
function gkPose(p, a, out) {                                 // pelvis height and glove position along the dive
  const s = sat(a.t / a.T), e = 1 - (1 - s) * (1 - s), af = max(0, a.t - a.T);
  out.lat = a.root * e; out.ph = a.ph * smooth(0, 0.8, s) + smooth(0, 0.3, af) * (1.57 - a.ph) * (a.ph > 0.5 ? 1 : 0);
  out.py = af > 0 ? max(a.ph > 0.5 ? 0.2 : 0.8, a.py - 0.5 * GRAV * af * af) : lerp(0.92, a.py, e) + sin(s * PI) * 0.05;
  const L = BODY * lerp(0.62, 1, s); out.hy = out.py + L * cos(out.ph); out.hl = out.lat + L * sin(out.ph); return out;
}
const _gp = {};
function startDive(p, dz, ty) {
  const pl = planDive(p, dz, ty); p.act = { k: 'dive', t: 0, D: pl.T + 1.15, ...pl, s: sign(dz) || 1, x0: p.x, z0: p.z, face: p.T.dir > 0 ? 1 : -1, done: false };
  p.h = p.T.dir > 0 ? PI / 2 : -PI / 2; p.vx = p.vz = p.mx = p.mz = 0; Bus.emit('dive', { p });
}
function diveStep(p, a, h) {
  const g = gkPose(p, a, _gp), z = a.z0 + a.s * g.lat; p.x = a.x0 + (a.adv || 0) * sat(a.t / a.T); p.z = z;
  if (a.done || M.state !== 'play' || ball.held) return;
  const b = ball, gz = a.z0 + a.s * g.hl, x = p.x + p.T.dir * 0.12, ax = p.x, sx = b.vx * h, near = (q) => { const k = abs(sx) > 1e-4 ? clamp((b.x - q) / sx, 0, 1) : 0; return [b.x - sx * k - q, b.y - b.vy * h * k, b.z - b.vz * h * k]; };          // closest point of this tick's flight, so a fast ball cannot skip past the gloves
  if (abs(b.x - x) > 1.1 + abs(sx)) return; const [dx, by, bz] = near(x), [px] = near(ax);
  const dh = hypot(dx, by - g.hy, bz - gz), seg = (() => { const y0 = g.py, z0 = z, dy = g.hy - y0, dzz = gz - z0, L2 = dy * dy + dzz * dzz || 1, t = sat(((by - y0) * dy + (bz - z0) * dzz) / L2); return hypot(px, by - (y0 + dy * t), bz - (z0 + dzz * t)); })();
  const v = hypot(b.vx, b.vy, b.vz), rG = 0.36, rB = 0.33;
  if (dh < rG || seg < rB) {
    a.done = true; const hands = dh < rG + 0.06, pc = hands ? clamp(1.22 - v / 25 - dh * 0.6 - a.root * 0.12, 0, 0.92) : 0; p.T.st.saves += M.shot && M.shot.on ? 1 : 0; touchBall(p); M.pass = null; const sh = M.shot; M.shot = null;
    if (chance(pc)) { holdBall(p); a.caught = true; Bus.emit('save', { p, x: b.x, y: b.y, z: b.z, v, caught: true }); }
    else {                                                   // parry wide and away from goal
      const k = hands ? 0.34 : 0.22, out = b.z >= 0 ? 1 : -1; b.vx = p.T.dir * (2 + abs(b.vx) * k * rand(0.5, 1)); b.vz = (out * rand(2.5, 6.5) + b.vz * 0.25) * (hands ? 1 : 0.5); b.vy = rand(0.5, 3.8) * (b.y > 1.4 ? 1.25 : 0.8);
      if (b.y > 1.75 && hands && chance(0.6)) { b.vx = -p.T.dir * abs(rand(3, 6)); b.vy = rand(4.5, 6.5); }
      if (abs(b.z) > 1.7 && b.y < 1.9 && chance(0.5)) { const vx = rand(2.5, 5), t = max(0.05, (abs(b.x + p.T.dir * P.L / 2) + 0.1) / vx); b.vx = -p.T.dir * vx; b.vz = out * max(rand(4, 7), (P.gw / 2 + 0.5 - abs(b.z)) / t); }                      // tipped round the post
      b.wx = b.wy = b.wz = 0; M.icT = 0; p.noTouch = 0.35; Bus.emit('save', { p, x: b.x, y: b.y, z: b.z, v, caught: false, sh });
    }
  }
}
function holdBall(p) { ball.owner = null; ball.held = p; ball.last = p; ball.lastTeam = p.team; ball.vx = ball.vy = ball.vz = ball.wx = ball.wy = ball.wz = 0; p.holdT = 0; M.pass = null; M.shot = null; setPoss(p.team); for (const q of M.players) q.off = false; if (p.T.user && !M.demo) setActive(p); }

/* ---- Per-tick action update ---- */
function updateAct(p, h) {
  const a = p.act; if (!a) return; a.t += h;
  switch (a.k) {
    case 'kick': {
      if (!a.done) {
        const held = ball.held === p, d = dist2(p.x, p.z, ball.x, ball.z);
        if (a.face !== undefined) turnTo(p, a.face, h, held ? 9 : 11);
        if (a.t >= a.W) {
          if (held || (d < 1.35 && ball.y < 1.35 + p.y && !ball.held)) { if (ball.owner && ball.owner !== p && ball.owner.team === p.team) ball.owner = null; const was = ball.owner; if (was && was !== p) { p.act = null; return; } doKick(p, a); }
          else if (a.t > a.W + 0.5) p.act = null;
        }
        p.mx *= 0.985; p.mz *= 0.985;
      } else { p.mx *= 1 - 3.2 * h; p.mz *= 1 - 3.2 * h; }
      break;
    }
    case 'header': {
      if (!a.done) {
        const hx = p.x + fx(p) * 0.16, hz = p.z + fz(p) * 0.16, hy = 1.74 * p.info.tall + p.y, d = hypot(ball.x - hx, ball.y - hy, ball.z - hz);
        if (d < 0.52 && a.t > 0.08 && !ball.held && M.state === 'play') {
          let win = true; for (const q of M.players) if (q !== p && q.act && q.act.k === 'header' && !q.act.done && q.team !== p.team && dist2(q.x, q.z, p.x, p.z) < 1.1) { const s = (r) => r.info.phys + r.info.tall * 60 + r.y * 40 + gauss() * 14 + (M.pass && M.pass.to === r ? 9 : 0) + (isUser(r) ? 6 : 0); if (s(q) > s(p)) { win = false; a.done = true; } }
          if (win) doHeader(p, a);
        }
      }
      break;
    }
    case 'tackle': { p.vx *= 1 - 3.4 * h; p.vz *= 1 - 3.4 * h; p.mx = p.vx; p.mz = p.vz; if (a.t > 0.05 && a.t < 0.3) tackleContact(p, a, false); break; }
    case 'slide': { p.face = p.h; const v = a.v * exp(-2.3 * a.t) * (a.t > 0.75 ? 0.3 : 1); p.vx = p.mx = fx(p) * v; p.vz = p.mz = fz(p) * v; if (a.t > 0.04 && a.t < 0.62) tackleContact(p, a, true); break; }
    case 'fall': { const v = a.v * exp(-1.7 * a.t) * (a.t > a.D * 0.7 ? 0.4 : 1); p.vx = p.mx = sin(a.h) * v; p.vz = p.mz = cos(a.h) * v; p.face = a.h; break; }
    case 'dive': diveStep(p, a, h); break;
    case 'catch': {
      p.mx *= 0.9; p.mz *= 0.9;
      if (!a.done && !ball.held && M.state === 'play') {
        const b = ball, d = dist2(p.x + fx(p) * 0.25, p.z + fz(p) * 0.25, b.x, b.z), up = p.y + 2.35, v = hypot(b.vx, b.vy, b.vz);
        if (d < 0.62 && b.y < up) { a.done = true; const pc = clamp(1.3 - v / 27 - (b.y > 1.9 ? 0.15 : 0) - (p.y > 0.1 ? 0.2 * crowdNear(p) : 0), 0.05, 0.98); if (M.shot && M.shot.on) p.T.st.saves++; touchBall(p); M.shot = null; M.pass = null; if (chance(pc)) { holdBall(p); Bus.emit('save', { p, x: b.x, y: b.y, z: b.z, v, caught: true }); } else { const s = chance(0.5) ? 1 : -1; b.vx = p.T.dir * rand(4, 9); b.vz = s * rand(3, 7); b.vy = rand(1, 4); p.noTouch = 0.5; M.icT = 0; a.punch = 1; Bus.emit('save', { p, x: b.x, y: b.y, z: b.z, v, caught: false }); } }
      }
      break;
    }
    case 'celebrate': break;
  }
  if (p.act === a && a.t >= a.D) p.act = null;
}
const crowdNear = (p) => { let n = 0; for (const q of other(p.T).players) if (dist2(p.x, p.z, q.x, q.z) < 1.6) n++; return min(n, 3); };

/* ---- Contact: who can play a loose or exposed ball right now ---- */
function checkTouches() {
  const b = ball; if (b.held || M.state !== 'play') return;
  const sp = hypot(b.vx, b.vz), ow = b.owner; let best = null, bd = 9;
  for (const p of M.players) {
    if (p.out || p === ow || p.noTouch > 0) continue;
    const dx = b.x - p.x, dz = b.z - p.z; if (dx > 1.5 || dx < -1.5 || dz > 1.5 || dz < -1.5) continue;
    const d = hypot(dx, dz), a = p.act;
    if (a && a.k !== 'kick' && a.k !== 'tackle') continue; if (a && a.k === 'kick') continue;
    if (p.gk && inBox(p.x, p.z, -p.T.dir) && d < 1.05 && b.y < 2.4 && !(b.last && b.last.team === p.team && M.pass && M.pass.type !== 'head' && b.last !== p)) {
      if (ow && ow.team === p.team) continue; if (sp > 15 && !p.act) { startCatch(p); continue; }
      if (ow && dist2(ow.x, ow.z, b.x, b.z) < d - 0.15 && p.stealT > 0) continue; if (ow) { p.stealT = 0.4; if (chance(0.35)) continue; }
      p.act = { k: 'catch', t: 0.12, D: 0.5, done: true, low: b.y < 0.6 }; if (M.shot && M.shot.on) p.T.st.saves++; holdBall(p); Bus.emit('save', { p, x: b.x, y: b.y, z: b.z, v: sp, caught: true, easy: true }); return;
    }
    if (b.y > 1.5) continue;
    if (ow) {                                               // nick it off a dribbler who let it run
      if (ow.team === p.team || p.stealT > 0) continue; const od = dist2(ow.x, ow.z, b.x, b.z);
      if (d < 0.8 && od > d + 0.12) { p.stealT = 0.3; const k = clamp(0.5 + (p.info.def - ow.info.drib) / 130 - (ow.close ? 0.2 : 0) - (isUser(ow) ? 0.12 : 0), 0.1, 0.9) * (p.T.user && !M.demo ? 1 : DIFFS[M.diff].tackle); if (chance(k)) { ow.noTouch = 0.35; b.owner = null; best = p; bd = d; break; } }
      continue;
    }
    if (M.pass && M.pass.to && M.pass.to !== p && M.pass.from.team === p.team && sp > 5 && M.pass.t < 2.2 && dist2(p.x, p.z, M.pass.to.x, M.pass.to.z) > 2) continue;
    if (M.shot && M.shot.by.team === p.team && M.shot.t < 0.7) continue;
    const reach = M.pass && M.pass.to === p ? 0.92 : 0.8; if (d < reach && d < bd) { bd = d; best = p; }
  }
  if (!best) return;
  const p = best, rel = hypot(b.vx - p.vx, b.vz - p.vz), mine = M.pass && M.pass.from.team === p.team, th = b.y > 0.9 ? 10 : 15;
  if (p.q && M.t < p.q.exp) { if (p.off && M.pass) { p.off = false; offside(p); return; } if (mine && M.pass.from !== p) { p.T.st.passOk++; p.T.lastPasser = M.pass.from; M.pass = null; } const q = p.q; startKick(p, q.type, q.power, { ...q, quick: 0.05 }); if (b.last && b.last.team !== p.team) { touchBall(p); } return; }
  if (!mine && M.pass && rel > 5.5 && b.y < 1.2) {           // cutting out a pass takes anticipation: pace, distance and defending all matter
    const hu = p.T.user && !M.demo, k = clamp(1.12 - rel / 23 - (bd - 0.3) * 1.05 + (p.info.def - 72) / 110 + (isUser(p) ? 0.22 : 0), 0.06, 0.95) * (hu ? 1 : M.demo ? lerp(0.72, 1.05, sat(DIFFS[M.diff].tackle)) : DIFFS[M.diff].cut);
    if (!chance(k)) { p.noTouch = 0.4; if (chance(0.16)) { const n = gauss() * 0.35, c = cos(n), s = sin(n), vx = b.vx; b.vx = (vx * c - b.vz * s) * 0.7; b.vz = (vx * s + b.vz * c) * 0.7; touchBall(p); M.icT = 0; } return; }
  }
  if (!mine && rel > th) {                                  // block or deflect: too hot to control
    const c = clamp(1.25 - rel / 30 + (p.info.def - 70) / 160, 0.08, 0.85); p.noTouch = 0.3;
    if (M.shot ? bd < 0.72 && chance(0.85) : chance(c * 0.9)) {
      if (chance(M.shot ? 0.15 : c)) { b.vx *= 0.25; b.vz *= 0.25; gainBall(p); firstTouch(p); return; }
      const n = atan2(b.x - p.x, b.z - p.z) + gauss() * 0.5, v = rel * rand(0.22, 0.5); b.vx = sin(n) * v + b.vx * 0.18; b.vz = cos(n) * v + b.vz * 0.18; b.vy = abs(gauss()) * 2.4; b.wx = b.wy = b.wz = 0; touchBall(p); M.icT = 0; Bus.emit('block', { x: b.x, z: b.z, v: rel }); if (M.shot) { Bus.emit('blocked', {}); M.shot = null; } M.pass = null;
    }
    return;
  }
  if (b.owner !== p) { gainBall(p); if (ball.owner === p) firstTouch(p); }
}
function startCatch(p, jump) { p.act = { k: 'catch', t: 0, D: jump ? 0.75 : 0.5, done: false, low: ball.y < 0.6 && !jump, jump: !!jump }; if (jump) { p.vy = 3.6; p.y = 0.01; } }
/* ============================================================
   8. TACTICAL AI
   Team brain (5 Hz) sets shape, pressing, marking and runs. Player brain (about 8 Hz) picks actions. Movement runs every tick.
   ============================================================ */
function reachT(p, x, z, r) {                                // seconds for p to get within r of a point, from his current velocity
  const dx = x - p.x, dz = z - p.z, D = hypot(dx, dz), d = D - r; if (d <= 0) return 0;
  const vm = topSpeed(p), v0 = clamp((p.vx * dx + p.vz * dz) / D, -3, vm), A = p.acc * 0.72, ta = (vm - v0) / A, da = (v0 + vm) * 0.5 * ta;
  return d < da ? (-v0 + sqrt(v0 * v0 + 2 * A * d)) / A : ta + (d - da) / vm;
}
function computeIntercepts() {
  const free = !ball.owner && !ball.held, LX = P.L / 2 + 0.25, LZ = P.W / 2 + 0.25;
  if (free) { predictBall(); PRED.stamp = M.t; }
  for (const T of M.teams) { T.best = null; T.second = null; }
  for (const p of M.players) {
    if (p.out) { p.ic = 99; continue; }
    if (!free) { const o = ball.owner || ball.held; p.icx = o.x + o.vx * 0.3; p.icz = o.z + o.vz * 0.3; p.icy = 0; p.ic = reachT(p, p.icx, p.icz, 0.8); }
    else {
      let li = 0, ok = false; const hi = p.gk ? 2.7 : 2.3;
      for (let i = 0; i < PRED.n; i++) {
        const x = PRED.x[i], z = PRED.z[i]; if (abs(x) > LX || abs(z) > LZ) break; li = i;
        if (PRED.y[i] > hi) continue; const t = i * PRED.dt;
        if (reachT(p, x, z, 0.5) <= t + 0.02) { p.ic = t; p.icx = x; p.icz = z; p.icy = PRED.y[i]; ok = true; break; }
      }
      if (!ok) { p.icx = PRED.x[li]; p.icz = PRED.z[li]; p.icy = PRED.y[li]; p.ic = li * PRED.dt + 0.4 + max(0, reachT(p, p.icx, p.icz, 0.5) - li * PRED.dt); }
      if (p.act && p.act.k === 'fall') p.ic += 1.5;
    }
    const T = p.T; if (p.gk) continue;
    if (!T.best || p.ic < T.best.ic) { T.second = T.best; T.best = p; } else if (!T.second || p.ic < T.second.ic) T.second = p;
  }
}

/* Expected threat of having the ball at (u, z) in attacking coordinates. */
const threat = (u, z) => { const d = hypot(P.L / 2 - u, z), a = sat(u / P.L + 0.5); return 0.008 + 0.036 * a * a + 0.62 * exp(-d / (7.4 * lerp(1, P.k, 0.5))); };
const goalAngle = (x, z, dir) => { const dx = max(0.3, P.L / 2 - x * dir); return abs(atan2(z + P.gw / 2, dx) - atan2(z - P.gw / 2, dx)); };
function shotXG(p, x, z) {
  const dir = p.T.dir, gx = dir * P.L / 2, d = hypot(gx - x, z), ang = goalAngle(x, z, dir); let bl = 0;
  const ux = (gx - x) / d, uz = -z / d;
  for (const o of other(p.T).players) { if (o.out || o.gk) continue; const al = (o.x - x) * ux + (o.z - z) * uz; if (al < 0.4 || al > d - 1) continue; if (abs((o.x - x) * uz - (o.z - z) * ux) < 0.7 + al * 0.05) bl++; }
  const g = other(p.T).players[0], open = g && dist2(g.x, g.z, gx, 0) > 7 && d < 30 ? 1.35 : 1;
  return sat(1.3 * exp(-d / 9.2)) * sat(ang / 0.4) ** 0.75 * (1 - 0.24 * min(bl, 3)) * open;
}
function laneSafe(T, x0, z0, x1, z1, v) {                    // chance a rolling ball beats every opponent to each point of its path
  const dx = x1 - x0, dz = z1 - z0, D = hypot(dx, dz) || 1, ux = dx / D, uz = dz / D; let s = 1;
  for (const o of other(T).players) {
    if (o.out) continue; const ox = o.x + o.vx * 0.16 - x0, oz = o.z + o.vz * 0.16 - z0, al = ox * ux + oz * uz; if (al < 0.2 || al > D + 1.6) continue;
    const pd = abs(ox * uz - oz * ux), m = (pd > 0.6 ? (pd - 0.6) / 6.1 + 0.2 : 0) - min(al, D) / (v * 0.86);
    if (m < 0.6) s *= lerp(0.3, 1, 1 / (1 + exp(-(m - 0.02) * 8)));
  }
  return s;
}
const nearestOpp = (T, x, z, lead = 0) => { let d = 99; for (const o of other(T).players) if (!o.out) d = min(d, dist2(o.x + o.vx * lead, o.z + o.vz * lead, x, z)); return d; };
const keepIn = (x, z, m) => [clamp(x, -P.L / 2 + m, P.L / 2 - m), clamp(z, -P.W / 2 + m, P.W / 2 - m)];

/* Scores every pass the carrier could play: to feet, into space, over the top, or as a cross. */
function bestPass(p, o = {}) {
  const T = p.T, dir = T.dir, bx = ball.x, bz = ball.z, bu = bx * dir, k = P.k; let best = null;
  const lose = 0.014 + 0.5 * threat(-bu, bz), put = (c) => { c.score *= 1 + gauss() * 0.05; if (!best || c.score > best.score) best = c; };
  const wide = abs(bz) > P.boxW / 2 - 7 * k && bu > P.L / 2 - 29 * k;
  for (const q of T.players) {
    if (q === p || q.out || (q.act && q.act.k !== 'kick')) continue; const qu = q.x * dir, D = dist2(bx, bz, q.x, q.z);
    if (D < 4 || D > 52) continue; if (q.gk && (bu > -P.L * 0.12 || pressureOn(p) < 0.35)) continue;
    const offs = qu > T.offU + 0.15 && !o.throwIn; if (offs && (qu > T.offU + 1.2 || chance(0.9))) continue;
    if (o.short && D > 24) continue;
    const tb = D / 13.5, [tx, tz] = keepIn(q.x + q.vx * tb * 0.8, q.z + q.vz * tb * 0.8, 1.6), v = 7.4 + D * 0.33;
    const sp = nearestOpp(T, tx, tz, tb * 0.6), val = threat(tx * dir, tz), fwd = (tx * dir - bu) / 30;
    const s = laneSafe(T, bx, bz, tx, tz, v) * lerp(0.62, 1, sat((sp - 0.8) / 3.2));
    if (!o.throwIn) put({ to: q, type: 'pass', x: tx, z: tz, safe: s, score: s * (val + 0.012) - (1 - s) * lose + (bu < P.L * 0.3 ? 0.036 : 0.014) * clamp(fwd, -0.7, 1) * s + (q.gk ? -0.02 : 0), power: 0.4 });
    if (D > 17 * k || o.throwIn) { const tf = 0.75 + D / 24; let ct = 9; for (const e of other(T).players) if (!e.out) ct = min(ct, reachT(e, q.x + q.vx * 0.5, q.z + q.vz * 0.5, 0.8) - tf * (o.throwIn ? 0.5 : 1)); const sl = clamp((o.throwIn ? 0.25 : 0.1) + 0.6 * sat((ct + 0.4) / 1.5) - D * 0.0055, 0.04, 0.8); put({ to: q, type: 'lob', x: tx, z: tz, safe: sl, score: sl * val * (o.throwIn ? 1 : 0.72) - (1 - sl) * lose - (o.throwIn ? 0 : 0.012), power: 0.5 }); }
    if (!o.throwIn && !q.gk && (q.run || q.role === 'ST' || q.role === 'W' || q.role === 'AM') && qu > bu - 6) for (const lead of [7, 13, 19]) {
      const rz = q.run ? (q.run.z - q.z) * 0.35 : 0, [ax, az] = keepIn(q.x + dir * lead * k, q.z * (1 - lead * 0.014) + rz * lead / 13, 2.2); if (ax * dir > P.L / 2 - 3) continue;
      const Dt = dist2(bx, bz, ax, az), tr = reachT(q, ax, az, 0.4), vt = clamp(Dt / max(0.4, tr) * (ax * dir > T.offU + 1 ? 1.3 : 1.16), 8, 25), tt = Dt / (vt * 0.87); let td = 9; for (const e of other(T).players) if (!e.out) td = min(td, reachT(e, ax, az, e.gk ? 1.1 : 0.7) + 0.12);
      const beh = ax * dir > T.offU + 1 ? 0.05 : 0.006, st = 1 / (1 + exp(-(td - max(tr, tt)) * 5)) * laneSafe(T, bx, bz, ax, az, vt), sv = threat(ax * dir, az) + 0.012 + beh;
      put({ to: q, type: 'through', x: ax, z: az, safe: st, score: st * sv - (1 - st) * lose * 0.7, va: clamp(vt * 0.5, 3.5, 9), power: 0.5 });
      if (Dt > 18) { const so = 0.42 / (1 + exp(-(td - max(tr, 1.7)) * 4)); put({ to: q, type: 'lob', x: ax, z: az, safe: so, score: so * (sv - beh * 0.75) - (1 - so) * lose - 0.012, power: 0.6 }); }
    }
    if (wide && !o.throwIn && abs(q.z + q.vz) < P.boxW * 0.42 && qu + q.vx * dir * 1.0 > P.L / 2 - 17 * k) { const cx = q.x + q.vx * 0.9, cz = q.z + q.vz * 0.9, c = clamp(0.26 + 0.3 * sat((nearestOpp(T, cx, cz, 0.6) - 0.6) / 2.4) + (q.info.phys - 75) / 200, 0.12, 0.62); put({ to: q, type: 'cross', x: clamp(cx, -P.L / 2 + 5, P.L / 2 - 5), z: cz, safe: c, score: c * 0.36 - (1 - c) * 0.018, power: 0.6 }); }
  }
  return best;
}

function carrierThink(p) {
  const T = p.T, dir = T.dir, D = DIFFS[M.diff], bu = p.x * dir, press = pressureOn(p), gx = dir * P.L / 2, k = P.k;
  if (p.act || ball.held) return;
  const reach = dist2(p.x, p.z, ball.x, ball.z) < 1.35; let xg = 0;
  if (bu > P.L / 2 - 34 * k) xg = shotXG(p, ball.x, ball.z) * (T.user && !M.demo ? 0.9 : 1);
  const pass = bestPass(p), body = cos(wrapPi(atan2(gx - p.x, -p.z) - p.h));
  let bd = null, bs = -9; const ga = atan2(gx - p.x, clamp(-p.z * 0.75, -20, 20));
  for (let i = -5; i <= 5; i++) {                            // eleven dribble headings, judged by clear grass and threat gained
    const a = ga + i * 0.4, ex = p.x + sin(a) * 6.5, ez = p.z + cos(a) * 6.5; if (abs(ex) > P.L / 2 - 0.8 || abs(ez) > P.W / 2 - 0.9) continue;
    let clr = 9; for (const o of other(T).players) { if (o.out) continue; const ox = o.x + o.vx * 0.35 - p.x, oz = o.z + o.vz * 0.35 - p.z, al = ox * sin(a) + oz * cos(a); if (al < -1.2 || al > 9) continue; clr = min(clr, abs(ox * cos(a) - oz * sin(a)) + max(0, al - 6.5) * 0.6 + (al < 0 ? 0.8 : 0)); }
    const keep = sat((clr - 0.5) / 2.7), s = threat(ex * dir, ez) * (0.3 + 0.7 * keep) - (1 - keep) * 0.04 + cos(a - p.h) * 0.005 + (bu < P.L * 0.3 ? 0.011 : 0.006) * cos(a - ga) * keep;
    if (s > bs) { bs = s; bd = { a, clr }; }
  }
  const flank = abs(p.z) > P.W * 0.24 && bu > P.L * 0.1 && bu < P.L / 2 - 9 * k && (p.role === 'W' || p.role === 'FB' || p.role === 'AM'); if (flank && bd && bd.clr > 1.2) { const a = atan2(dir, clamp(sign(p.z) * (P.W * 0.36 - abs(p.z)) * 0.08, -0.5, 0.5)); let ok = true; for (const o of other(T).players) { if (o.out) continue; const ox = o.x - p.x, oz = o.z - p.z, al = ox * sin(a) + oz * cos(a); if (al > 0 && al < 6 && abs(ox * cos(a) - oz * sin(a)) < 1.1) { ok = false; break; } } if (ok) { bd = { a, clr: 4 }; bs += 0.012; } }
  if (bd) { p.dribA = bd.a; p.dribS = bd.clr > ((p.role === 'W' || p.role === 'ST' || p.role === 'AM') && bu > 0 ? 2.1 : 3.6) && bu < P.L / 2 - 9 ? 1 : 0; }
  const shoot = reach && body > -0.25 && xg > 0.05 ? xg * (2.5 + 0.4 * p.info.shoot / 100) * (1 + gauss() * 0.12) : 0;
  const calm = (1 - press) * sat(1 - (p.hold - 0.15) / 1.7), key = pass && (pass.type === 'through' || pass.type === 'cross' || pass.score > threat(bu, p.z) + 0.035);
  const ps = pass ? pass.score * (1 + 0.1 * min(p.hold, 4)) + press * 0.012 - (key ? 0 : 0.02 * calm) : -1, ds = bs * (1 - 0.07 * min(p.hold, 5)) - press * 0.014;
  if (reach && bu < -P.L / 2 + 20 * k && press > 0.55 && (!pass || pass.safe < 0.62) && abs(p.x + gx) < 20 * k) return startKick(p, 'clear', 0.8, { gx: p.x + dir * rand(32, 44) * k, gz: clamp(p.z * 1.5 + rand(-6, 6), -P.W / 2 + 3, P.W / 2 - 3) });
  if (shoot > 0.09 && shoot > ps && shoot > ds * 0.92) {
    const d = hypot(gx - p.x, p.z), gk = other(T).players[0], off = gk ? dist2(gk.x, gk.z, gx, 0) : 0, side = gk ? -sign(gk.z - p.z * 0.25) || 1 : 1, hw = P.gw / 2 - 0.45;
    if (off > 6.5 && d > 11 && d < 28 && chance(0.6)) return startKick(p, 'chip', 0.5, { tz: side * hw * 0.4, gx, gz: 0 });
    const fin = d > 11 && d < 23 && abs(p.z) > 3 && chance(0.36), tz = (chance(0.72) ? side : -side) * hw * rand(0.62, 1);
    return startKick(p, 'shot', clamp(0.42 + d / 46 + rand(-0.08, 0.12), 0.3, 0.92), { fin, tz, ty: chance(0.55) ? rand(0.25, 0.8) : rand(0.9, P.gh - 0.4), gx, gz: 0 });
  }
  if (reach && pass && p.hold > 0.12 && ps > ds && (pass.safe > (pass.type === 'pass' ? 0.5 : 0.3) || press > 0.5 || p.hold > 2.6)) { const f = atan2(pass.x - p.x, pass.z - p.z); return startKick(p, pass.type, pass.power, { to: pass.to, gx: pass.x, gz: pass.z, va: pass.va, face: abs(wrapPi(f - p.h)) > 1 ? f : undefined }); }
}

/* ---- Team brain ---- */
function teamThink(T) {
  const O = other(T), { L, W, k } = P, dir = T.dir, bu = ball.x * dir, bs = ball.z * dir, att = M.poss === T.id; let a = -99, b = -99;
  for (const o of O.players) { if (o.out) continue; const u = o.x * dir; if (u > a) { b = a; a = u; } else if (u > b) b = u; }
  T.offU = max(b, bu, 0); T.press2 = T.press2 || false;
  if (att !== T.wasAtt) { T.wasAtt = att; T.hi = chance(clamp(T.press + ((M.half === 2 && M.clock > 4500 || M.half === 4) && M.score[T.id] < M.score[1 - T.id] ? 0.35 : 0), 0, 1)); }
  T.phase = att ? (M.possT < 3.6 ? 'counter' : 'attack') : M.possT < 2.6 && bu > -L * 0.1 && T.hi ? 'counterpress' : bu > L * 0.14 && T.hi ? 'highpress' : bu < -L * 0.2 ? 'lowblock' : 'midblock';
  let line, front, wide, shift; const set = M.sp || M.state === 'dead';
  if (att) { line = clamp(bu - 21 * k, -L / 2 + 19 * k, 4 * k); front = clamp(max(line + 33 * k, bu + (T.phase === 'counter' ? 22 : 15) * k), -6 * k, min(T.offU - 0.7, L / 2 - 7 * k)); wide = 0.93; shift = 0.1; }
  else if (T.phase === 'highpress' || T.phase === 'counterpress') { line = clamp(bu - 27 * k, -L / 2 + 22 * k, -3 * k); front = min(line + 36 * k, L / 2 - 16 * k); wide = 0.68; shift = 0.38; }
  else if (T.phase === 'midblock') { line = clamp(bu - 21 * k, -L / 2 + 14 * k, -9 * k); front = line + 31 * k; wide = 0.66; shift = 0.42; }
  else { line = clamp(bu - 11 * k, -L / 2 + 7.5 * k, -L / 2 + 23 * k); front = line + 30 * k; wide = 0.6; shift = 0.44; }
  if (T.ment) { line = clamp(line + T.ment * 5 * k, -L / 2 + 6 * k, 6 * k); front = clamp(front + T.ment * 4 * k, line + 18 * k, L / 2 - 6 * k); }                   // the manager's approach moves the whole team up or back
  T.line = T.line === undefined || set ? line : lerp(T.line, line, 0.35); T.front = T.front === undefined || set ? front : lerp(T.front, front, 0.35);
  for (const p of T.players) {
    if (p.gk || p.out) continue; const s = p.slot, dp = att ? s[3] : s[1], lt = att ? s[4] : s[2]; let u = lerp(T.line, T.front, dp), z = lt * wide * W / 2 + shift * bs * (1 - 0.35 * abs(lt));
    if (att && p.role === 'FB' && lt * bs < 0) { u = lerp(T.line, u, 0.45); z *= 0.82; }                       // far-side full back tucks in
    if (att && bu > L / 2 - 31 * k && (p.role === 'ST' || (p.role === 'W' && lt * bs < 0) || p.role === 'AM') && abs(bs) > 11 * k) {   // attack the box for a cross
      const tgt = p.role === 'ST' ? [L / 2 - 7 * k, sign(bs) * (lt >= 0 ? 1 : -1) * 1.5] : p.role === 'W' ? [L / 2 - 8 * k, -sign(bs) * 5.5 * k] : [L / 2 - 14 * k, 0]; u = min(tgt[0], max(T.offU - 0.5, bu)); z = tgt[1];
    }
    if (!att && p.role === 'ST') u = max(u, min(bu - 2, -4 * k));
    z = clamp(z, -W / 2 + 2, W / 2 - 2); p.hx = clamp(u, -L / 2 + 4, L / 2 - 4) * dir; p.hz = z * dir; p.mark = null; p.job = 'home';
  }
  if (att) attackJobs(T, bu); else defendJobs(T, bu);
}
function attackJobs(T, bu) {
  const c = ball.owner && ball.owner.team === T.id ? ball.owner : null, dir = T.dir, k = P.k; if (!c || M.state !== 'play') return;
  const calm = pressureOn(c) < 0.75 && c.hold > 0.25, near = T.players.filter((p) => !p.gk && !p.out && p !== c).sort((a, b) => dist2(a.x, a.z, c.x, c.z) - dist2(b.x, b.z, c.x, c.z));
  let n = 0; for (const p of near) {                         // passing triangle: one short on each side, one behind
    if (p.role === 'ST' || p.run) continue; if (n > 2) break;
    const side = sign((p.z - c.z) || (p.hz - c.z) || 1), ba = n === 2 || p.role === 'CB'; let x = c.x + dir * (ba ? -9 : 5) * k, z = c.z + side * (ba ? 4 : 11) * k; if (abs(z) > P.W / 2 - 3) z = c.z - side * 10 * k;
    if (p.role !== 'CB' || bu < 0) { p.hx = lerp(p.hx, x, p.role === 'CB' ? 0.25 : 0.55); p.hz = lerp(p.hz, z, p.role === 'CB' ? 0.25 : 0.55); } n++;
  }
  for (const p of T.players) {
    if (p.gk || p.out || p === c || p.run || p.runCd > 0 || !calm) continue; const u = p.x * dir;
    if (p.role === 'FB') { const s = sign(p.z); if (sign(c.z) === s && abs(c.z) > P.W * 0.24 && c.x * dir > -8 * k && u < c.x * dir + 4 && chance(0.4)) p.run = { k: 'overlap', t: 0, D: 3.4, x: min(c.x * dir + 13 * k, P.L / 2 - 8) * dir, z: s * (P.W / 2 - 2.5) }; else p.runCd = 0.8; continue; }
    if (!(p.role === 'ST' || p.role === 'W' || p.role === 'AM' || (p.role === 'CM' && chance(0.3)))) { p.runCd = 1; continue; }
    if (bu < -P.L * 0.3 || u > T.offU + 0.4 || u < T.offU - 20 * k || T.offU > P.L / 2 - 9 * k) { p.runCd = 0.6; continue; }
    const inside = p.role === 'W' ? 0.42 : 0, chan = p.role === 'W' ? p.z * inside : clamp(p.z + (chance(0.6) ? sign(c.z - p.z) : -sign(c.z - p.z)) * rand(6, 12) * k, -P.W * 0.3, P.W * 0.3);
    p.run = { k: 'behind', t: 0, D: rand(2.6, 3.6), prep: u > T.offU - 5 * k ? rand(0.5, 0.95) : 0.05, x: min(T.offU + 16 * k, P.L / 2 - 6 * k) * dir, z: chan, side: sign(chan - p.z) || 1 };
  }
}
function defendJobs(T, bu) {
  const o = ball.owner, k = P.k, dir = T.dir, gx = -dir * P.L / 2, ctls = T.seats.map((s) => s.active).filter(Boolean), ctl = ctls.length ? ctls.reduce((a, b) => (b.ic < a.ic ? b : a)) : null, avail = T.players.filter((p) => !p.gk && !p.out && !(p.act && p.act.k === 'fall'));
  const byT = avail.filter((p) => !ctls.includes(p)).sort((a, b) => a.ic - b.ic), deep = bu < -P.L / 2 + 22 * k, hot = T.phase === 'highpress' || T.phase === 'counterpress'; let pr = byT[0], n = 0;
  if (ctl && pr && ctl.ic < pr.ic + 0.9 && !T.press2 && !(deep && ctl.ic > 0.9)) { if (pr) { pr.job = 'cover'; n = 1; } }       // the human presses, a team-mate covers behind
  else if (pr) { pr.job = hot || bu < -5 * k || T.press2 || dist2(pr.x, pr.z, ball.x, ball.z) < 3 ? 'press' : 'screen'; n = 1; if (byT[1] && pr.job === 'press') { byT[1].job = 'cover'; n = 2; } }
  const free = avail.filter((p) => p.job === 'home' && !ctls.includes(p));
  const men = other(T).players.filter((q) => !q.gk && !q.out && q !== o).sort((a, b) => a.x * dir - b.x * dir), goalD = (q) => dist2(q.x, q.z, gx, 0);
  for (const q of men) {
    const qu = q.x * dir, close = hot && dist2(q.x, q.z, ball.x, ball.z) < 20 * k; if (qu > T.line + (deep ? 24 : 15) * k && !close) continue;
    let best = null, bc = (goalD(q) < 26 * k ? 17 : 12) * k; for (const p of free) { if (p.mark || (p.role === 'ST' && !close)) continue; const c = dist2(p.hx, p.hz, q.x, q.z) * 0.6 + dist2(p.x, p.z, q.x, q.z) * 0.5; if (c < bc) { bc = c; best = p; } }
    if (best) { best.mark = q; best.job = 'mark'; }
  }
}

/* ---- Individual decisions ---- */
function playerThink(p) {
  const T = p.T; if (p.gk || p.out) return; p.jit = (p.jit || 0) * 0.7 + gauss() * 0.3;
  if (M.pass && M.pass.to === p && !ball.owner) { p.task = 'ball'; return; }
  if (!ball.owner && !ball.held) { const b = T.best, sec = T.second; if (p === b || (p === sec && p.ic < b.ic + 0.35 && M.poss !== T.id)) { const mate = M.pass && M.pass.to && M.pass.from.team === T.id && !M.pass.to.out; if (!mate || M.pass.t > 2.4) { p.task = 'ball'; return; } } }
  if (p.run) { p.task = 'run'; return; }
  p.task = p.job || 'home';
  if (p.task === 'home' && M.poss === T.id && ball.owner && ball.owner !== p) {      // drift into the nearest pocket of space with an open lane
    const c = ball.owner; let bx = p.hx, bz = p.hz, bs = -99;
    for (let i = 0; i < 7; i++) { const a = i * TAU / 6 + p.i, r = i === 6 ? 0 : 5 * P.k; const [x, z] = keepIn(p.hx + sin(a) * r, p.hz + cos(a) * r, 2); if (x * T.dir > T.offU - 0.4 && T.offU < P.L / 2 - 8) continue; const s = min(nearestOpp(T, x, z, 0.3), 7) + 3.2 * laneSafe(T, c.x, c.z, x, z, 13) - r * 0.22 - dist2(p.x, p.z, x, z) * 0.12; if (s > bs) { bs = s; bx = x; bz = z; } }
    p.sx = p.sx === undefined ? bx : lerp(p.sx, bx, 0.5); p.sz = p.sz === undefined ? bz : lerp(p.sz, bz, 0.5);
  } else { p.sx = p.hx; p.sz = p.hz; }
}
const faceBall = (p) => { p.face = atan2(ball.x - p.x, ball.z - p.z); };
function chaseBall(p) {
  const d = dist2(p.x, p.z, ball.x, ball.z), vb = hypot(ball.vx, ball.vz), mine = M.pass && M.pass.to === p; p.sprint = true; p.face = null;
  if (d < 1.7 && ball.y < 1.6) { const t = 0.12 + d * 0.06; go(p, ball.x + ball.vx * t, ball.z + ball.vz * t, topSpeed(p), 0.05); if (hypot(p.vx, p.vz) < 2.5) faceBall(p); return; }
  const e = dist2(p.x, p.z, p.icx, p.icz), dt = max(0.05, p.ic - (M.t - PRED.stamp)), sp = mine && e / dt < 4.5 && vb > 6 ? clamp(e / dt * 1.15, 1.2, 6) : topSpeed(p); go(p, p.icx, p.icz, sp, 0.2); if (e < 1.2) faceBall(p);
}
function movePlayer(p, h) {
  const T = p.T, k = P.k, dir = T.dir, gx = -dir * P.L / 2, D = DIFFS[M.diff], cpu = !T.user || M.demo; p.face = null; p.sprint = false; p.close = false;
  if (ball.owner === p) {                                   // AI dribbling
    const a = p.dribA === undefined ? atan2(dir, 0) : p.dribA, pr = pressureOn(p), sp = p.dribS ? topSpeed(p) * 0.9 : pr > 0.75 ? 4.2 : 5.3; p.close = pr > 0.75 && !p.dribS; p.sprint = !!p.dribS;
    const d = dist2(p.x, p.z, ball.x, ball.z), bx = ball.x + ball.vx * 0.2 - p.x, bz = ball.z + ball.vz * 0.2 - p.z, w = sat((d - 0.7) / 1.1), bl = hypot(bx, bz) || 1, mx = lerp(sin(a), bx / bl, w), mz = lerp(cos(a), bz / bl, w), ml = hypot(mx, mz) || 1;
    p.mx = mx / ml * sp; p.mz = mz / ml * sp; return;
  }
  switch (p.task) {
    case 'ball': if (!ball.owner && !ball.held) { chaseBall(p); return; } break;
    case 'run': {
      const r = p.run; if (!r || M.poss !== T.id) { p.run = null; break; } r.t += h; const u = p.x * dir;
      if (r.t > r.D || (!ball.owner && !(M.pass && M.pass.from.team === T.id))) { p.run = null; p.runCd = rand(1.2, 3.4) / (0.6 + 0.5 * D.press); break; }
      if (r.k === 'behind' && r.t < r.prep && !(M.pass && M.pass.to === p)) { p.mx = -dir * 4.2; p.mz = -r.side * 2.2; faceBall(p); return; }
      if (r.k === 'behind' && u > T.offU - 0.45 && !(M.pass && M.pass.to === p)) { r.late = (r.late || 0) + h; if (r.late > 0.5) { p.run = null; p.runCd = rand(1.2, 3); return; } p.mx = (T.offU - 0.75 - u) * dir * 3; p.mz = clamp((r.z - p.z) * 1.4, -4.2, 4.2); faceBall(p); } else { go(p, r.x, r.z, topSpeed(p), 0.5); p.sprint = true; }
      return;
    }
    case 'press': {
      const o = ball.owner; if (!o || o.team === p.team) break; const gd = atan2(gx - o.x, -o.z), bx = ball.x + o.vx * 0.22, bz = ball.z + o.vz * 0.22, d = dist2(p.x, p.z, ball.x, ball.z), room = (cpu ? lerp(2.3, 1.15, D.press) : 1.7) + (hypot(o.vx, o.vz) > 5.5 ? 0.6 : 0);
      go(p, bx + sin(gd) * room, bz + cos(gd) * room, d > 3.2 ? topSpeed(p) : d > 2 ? 5.4 : 4.2, 0.15); if (d < 4) faceBall(p); p.sprint = d > 5;
      const loose = dist2(o.x, o.z, ball.x, ball.z), inb = inBox(p.x, p.z, -dir) ? 0.45 : 1, side = dist2(p.x, p.z, ball.x, ball.z) < dist2(p.x, p.z, o.x, o.z) + 0.15;
      if (d < 1.35 && p.tackT <= 0 && chance((loose > 0.85 ? 3 : side ? 0.95 : 0.16) * D.tackle * inb * h * (p.info.def / 75))) startTackle(p);
      else if (d > 1.6 && d < 3 && loose > 0.9 && p.tackT <= 0 && !inBox(p.x, p.z, -dir) && hypot(o.vx, o.vz) > 5.5 && chance(0.32 * D.tackle * h)) startSlide(p);
      else if (o.T.phase === 'counter' && d < 1.5 && p.tackT <= 0 && !p.cards && !inBox(o.x, o.z, -dir) && hypot(o.vx, o.vz) > 5 && (o.x - p.x) * dir < 0.2 && chance(0.5 * h)) { knock(o, p, 1); foul(p, o, 3); }          // beaten on the break: takes one for the team
      return;
    }
    case 'screen': { const gd = atan2(gx - ball.x, -ball.z * 0.8); const d = go(p, ball.x + sin(gd) * 6, ball.z + cos(gd) * 6, 5.4, 0.6); if (d < 7) faceBall(p); return; }
    case 'cover': { const bx = ball.x, bz = ball.z, gd = atan2(gx - bx, -bz * 0.8), r = clamp(dist2(bx, bz, gx, 0) * 0.24, 2.6, 6.5); const d = go(p, bx + sin(gd) * r, bz + cos(gd) * r, 7, 0.4); if (d < 6) faceBall(p); if (d > 7) { p.sprint = true; } return; }
    case 'mark': {
      const q = p.mark; if (!q) break; const lag = 1 - exp(-lerp(2.6, 5.5, D.press) * h); if (p.mq !== q) { p.mq = q; p.mxp = q.x; p.mzp = q.z; } p.mxp += (q.x - p.mxp) * lag; p.mzp += (q.z - p.mzp) * lag; const gd = atan2(gx - q.x, -q.z), g = dist2(q.x, q.z, gx, 0), tight = clamp(g * 0.095, 1.0, 4.6), brk = q.vx * dir < -4.4; p.trk = brk ? (p.trk || 0) + h : 0; const run = brk && p.trk > D.react * 0.9 + 0.16, bd = atan2(ball.x - q.x, ball.z - q.z);
      let x = p.mxp + q.vx * 0.12 + sin(gd) * tight + sin(bd) * 0.5, z = p.mzp + q.vz * 0.12 + cos(gd) * tight + cos(bd) * 0.5; const w = run || g < 24 * k ? 0.95 : 0.6; x = lerp(p.hx, x, w); z = lerp(p.hz, z, w);
      if ((p.role === 'CB' || p.role === 'FB') && !run && x * dir < T.line - 0.5 && g > 15 * k) x = (T.line - 0.5) * dir;       // hold the offside line instead of dropping with a static forward
      const d = go(p, x, z, run || dist2(p.x, p.z, x, z) > 6 ? topSpeed(p) : 5, 0.4); p.sprint = run && d > 1; if (!p.sprint && d < 5) faceBall(p); return;
    }
  }
  const x = p.sx === undefined ? p.hx : p.sx, z = p.sz === undefined ? p.hz : p.sz, d = dist2(p.x, p.z, x, z), hurry = M.poss !== T.id && p.x * dir > x * dir + 6 || T.phase === 'counter' && d > 8;
  go(p, x, z, d > 14 || hurry ? topSpeed(p) * 0.94 : d > 6 ? 5.6 : d > 2 ? 3.6 : 1.7, 0.8); p.sprint = d > 14; if (d < 5) faceBall(p);
}

/* Time the jump so the forehead meets the ball. Runs for whoever is under a high ball. */
function tryHeader(p) {
  if (p.act || p.gk || p.noTouch > 0 || ball.owner || ball.held || ball.y < 1.1 && ball.vy <= 0 || M.state !== 'play') return;
  const T = p.T, i0 = (M.t - PRED.stamp) / PRED.dt; if (hypot(ball.x - p.x, ball.z - p.z) > 14) return;
  for (let j = 1; j < 10; j++) {
    const i = Math.round(i0 + j); if (i >= PRED.n) return; const y = PRED.y[i], x = PRED.x[i], z = PRED.z[i], t = j * PRED.dt, tall = 1.74 * p.info.tall; if (y < 1.42 || y > tall + 0.72) continue;
    const d = dist2(p.x + p.vx * t, p.z + p.vz * t, x, z); if (d > 0.6) continue; const up = clamp(y - tall, 0, 0.7), vy = sqrt(2 * GRAV * up), ta = vy / GRAV; if (t > ta + 0.06 || t < ta * 0.45) { if (t > ta + 0.06) return; continue; }
    const usr = isUser(p), q = p.q && M.t < p.q.exp ? p.q : null, duel = nearestOpp(T, x, z, 0.2) < 1.7, u = x * T.dir; if (y < 1.5 && !duel && !q) return;
    if (!q && (!duel || (M.pass && M.pass.kind === 'throw'))) { let trap = false; for (let m = i; m < min(PRED.n, i + 18); m++) if (PRED.y[m] < 1.25 && dist2(PRED.x[m], PRED.z[m], p.x, p.z) < 1.1 + (m - i) * 0.2) { trap = true; break; } if (trap) return; }   // bring it down instead
    const a = { k: 'header', t: 0, D: max(0.5, ta * 2 + 0.2), done: false, type: 'pass', power: q ? q.power : 0.6 }; let dg = hypot(P.L / 2 - u, z);
    if (q && q.type === 'shot' || !usr && dg < 15 * P.k && goalAngle(x, z, T.dir) > 0.25) { a.type = 'shot'; if (q) { a.aim = q.aim; a.az = q.az; } }
    else if (!q && u < -P.L / 2 + 26 * P.k) { a.type = 'clear'; a.gx2 = x + T.dir * 17; a.gz2 = z + (z > 0 ? 1 : -1) * 9; }
    else { let b = null, bs = -9; for (const m of T.players) { if (m === p || m.out || m.gk) continue; const dm = dist2(x, z, m.x, m.z); if (dm < 3 || dm > 18) continue; const an = q && q.aim ? cos(atan2(m.x - x, m.z - z) - atan2(q.ax, q.az)) * 2 : (m.x - x) * T.dir * 0.05, s = min(nearestOpp(T, m.x, m.z), 6) * 0.4 - dm * 0.06 + an; if (s > bs) { bs = s; b = m; } } if (b) { a.to = b; a.gx2 = b.x + b.vx * 0.6; a.gz2 = b.z + b.vz * 0.6; } }
    p.act = a; p.q = null; if (up > 0.02) { p.vy = vy; p.y = 0.005; } p.face = null; p.h = atan2(ball.x - p.x, ball.z - p.z); Bus.emit('jump', { p }); return;
  }
}
/* First-time finishes for the CPU when a ball is rolling or dropping into its path near goal. */
function cpuFirstTime(p) {
  if (p.q || p.act || ball.owner || ball.held || !(M.pass && M.pass.to === p || p.T.best === p) || p.ic > 0.5 || p.icy > 1.15) return;
  const xg = shotXG(p, p.icx, p.icz); if (xg > 0.16 && chance(0.3)) { const g = other(p.T).players[0], hw = P.gw / 2 - 0.5; p.q = { type: 'shot', power: rand(0.4, 0.68), tz: (chance(0.7) ? -sign(g.z || 0.1) : sign(g.z || 0.1)) * hw * rand(0.55, 0.95), ty: rand(0.25, 1.1), gx: p.T.dir * P.L / 2, gz: 0, exp: M.t + 0.9 }; }
}

/* ---- Goalkeeper brain ---- */
function gkThink(p, h) {
  const T = p.T, dir = T.dir, gx = -dir * P.L / 2, D = DIFFS[M.diff], b = ball, usr = isUser(p), q = clamp(p.info.gk / 82, 0.8, 1.12) * (T.user && !M.demo ? 0.97 : D.gk); p.face = null; p.sprint = false;
  if (b.held === p) { p.holdT += h; if (!usr) gkDistribute(p); return; }
  if (p.act) return;
  if (b.owner === p) { p.dec -= h; if (p.dec <= 0 && !usr) { p.dec = 0.12; if (pressureOn(p) > 0.3 || p.hold > 1.1) { const s = bestPass(p, { short: true }); if (s && s.safe > 0.82 && pressureOn(p) < 0.8) startKick(p, s.type, 0.4, { to: s.to, gx: s.x, gz: s.z }); else startKick(p, 'clear', 0.8, { gx: p.x + dir * 48 * P.k, gz: clamp(p.z + rand(-22, 22), -P.W / 2 + 4, P.W / 2 - 4) }); } } if (!usr) { p.dribA = atan2(dir, 0); movePlayer(p, h); } return; }
  const depth = (b.x - gx) * dir, bd = dist2(b.x, b.z, gx, 0), sp = hypot(b.vx, b.vz), free = !b.owner && !b.held;
  /* 1. Shot-stopping: read the predicted flight, shuffle across, dive only when the time left demands it. */
  if (free && b.vx * dir < -4 && depth > 0) {
    const i0 = (M.t - PRED.stamp) / PRED.dt, line = (p.x - gx) * dir; let on = false, zc = 0, yc = 0, tc = 0, gi = -1;
    for (let i = max(1, floor(i0)); i < PRED.n; i++) if ((PRED.x[i] - gx) * dir <= 0.05) { gi = i; break; }
    if (gi > 0) { const zg = PRED.z[gi], yg = PRED.y[gi]; on = abs(zg) < P.gw / 2 + 0.75 && yg < P.gh + 0.45; }
    if (M.dv && M.shot && gi > 0) {                    // you guessed a side for this penalty: go early, and get there if the guess was right
      let k = gi; for (let i = max(1, floor(i0)); i <= gi; i++) if ((PRED.x[i] - gx) * dir - line - 0.12 <= 0) { k = i; break; } const a0 = (PRED.x[k - 1] - gx) * dir - line - 0.12, a1 = (PRED.x[k] - gx) * dir - line - 0.12, f = a0 > a1 ? sat(a0 / (a0 - a1)) : 1, s = sign(M.dv.z), zg = lerp(PRED.z[k - 1], PRED.z[k], f), yg = lerp(PRED.y[k - 1], PRED.y[k], f), good = s === sign(zg) && abs(zg) > 0.45, left = (k - 1 + f - i0) * PRED.dt; M.dv = null; startDive(p, (good ? zg + gauss() * 0.34 : s * 2.4) - p.z, good ? yg + gauss() * 0.3 : 0.8); if (good) p.act.T = max(0.2, min(p.act.T, left * rand(0.96, 1.22))); return;
    }
    if (on) {
      const S = M.shot, seen = S ? S.t : 0.4; if (S && S.read === undefined) S.read = S.D < 17 && chance(0.2 + 0.55 * q * sat((S.D - 4) / 9)) ? 0.22 : 0.8;      // keepers read some close shots off the striker's body shape
      const react = clamp((D.react * 0.48 + 0.125) / q, 0.1, 0.4) * (T.user && !M.demo ? 0.8 : 1) * (S ? S.read : 1); let best = null;
      for (let i = max(1, floor(i0)); i <= gi; i++) { const d1 = (PRED.x[i] - gx) * dir - line - 0.14; if (d1 > 0) continue; const d0 = (PRED.x[i - 1] - gx) * dir - line - 0.14, f = d0 > d1 ? sat(d0 / (d0 - d1)) : 1; best = [(i - 1 + f - i0) * PRED.dt, lerp(PRED.z[i - 1], PRED.z[i], f), lerp(PRED.y[i - 1], PRED.y[i], f), 0]; break; }
      if (!best) best = [(gi - i0) * PRED.dt, PRED.z[gi], PRED.y[gi], 0]; [tc, zc, yc] = best;
      if (yc > P.gh + 0.32 && line > 0.6) {                         // chipped: race back and claw it out at the line
        if (seen < react) { p.mx = p.mz = 0; faceBall(p); return; } const zg = PRED.z[gi], yg = PRED.y[gi], tg = (gi - i0) * PRED.dt, dg = zg - p.z;
        if (tg < planDive(p, dg, yg).T + 0.03) { startDive(p, clamp(dg, -3.1, 3.1) + gauss() * 0.16, yg + gauss() * 0.14); p.act.adv = -dir * clamp(line - 0.25, 0, 1.3); return; }
        go(p, gx + dir * 0.3, zg, topSpeed(p) * lerp(0.62, 0.86, sat(q)), 0.1); faceBall(p); return;
      }
      const dz = zc - p.z; if (seen < react) { p.mx = p.mz = 0; faceBall(p); return; }
      const pl = planDive(p, dz, yc);
      if (abs(dz) < 0.42 && yc < 2.25 && tc < 0.4) { startCatch(p, yc > 1.95); return; }
      if (tc <= pl.T + 0.05) {
        const err = (0.07 + 0.0078 * hypot(sp, b.vy) * (S && S.D > 22 ? 0.8 : 1) + (S && S.fin ? 0.05 : 0) + (S && S.D < 9 ? 0.08 : 0)) * (2.5 - 1.2 * q), short = pl.T - tc; let tz = dz + gauss() * err, ty = yc + gauss() * err * 0.8;
        if (abs(tz) > 3.3) tz = sign(tz) * 3.3; startDive(p, tz, ty); if (short > 0) p.act.T = max(0.2, pl.T - short * 0.45 * q); return;
      }
      p.mz = clamp(dz * 5, -4.6, 4.6) * q; p.mx = 0; faceBall(p); return;
    }
  }
  /* 2. Come off the line: smother loose balls, claim crosses, rush one-on-ones. */
  const box = abs(p.icx - gx) < P.box - 0.6 && abs(p.icz) < P.boxW / 2 - 0.6, rival = other(T).best;
  if (free && box && rival && M.state === 'play') {
    const pr = M.pass && M.pass.type === 'cross', safe = p.ic < rival.ic - (p.icy > 1.5 ? 0.12 : 0.05) * (2 - q), six = abs(p.icx - gx) < P.six + 3.5 && abs(p.icz) < P.sixW / 2 + 1.5;
    if (safe && (six || p.icy < 1.2 || !pr)) { go(p, p.icx, p.icz, topSpeed(p), 0.12); p.sprint = true; const t = p.ic - (M.t - PRED.stamp), d = dist2(p.x, p.z, p.icx, p.icz); if (t < 0.38 && d < 1.3 && b.y > 1.2) { faceBall(p); p.h = p.face; startCatch(p, p.icy > 1.9 || b.y > 2.4); } return; }
  }
  const o = b.owner && b.owner.team !== p.team ? b.owner : null; let behind = 0; if (o) for (const m of T.players) if (m !== p && !m.out && (m.x - gx) * dir < (o.x - gx) * dir - 0.5 && abs(m.z - o.z) < 7) behind++;
  const solo = o && bd < 24 * P.k && abs(o.z) < P.boxW / 2 && behind === 0, rush = (solo && depth < 21 * P.k) || (T.rush && bd < 40);
  if (rush) { const d = dist2(p.x, p.z, b.x, b.z); const a = atan2(b.x - gx, b.z), stopAt = T.rush ? 0.2 : d < 5 && bd > 5 ? 2.6 : 0.4; go(p, b.x - sin(a) * stopAt, b.z - cos(a) * stopAt, topSpeed(p), 0.15); p.sprint = true; faceBall(p); if (d < 1.55 && p.tackT <= 0) { p.tackT = 1; if (chance(0.72 * q)) { startCatch(p); p.act.low = true; } } return; }
  /* 3. Positioning: stay on the ball-to-goal bisector and step out to shrink the angle. */
  const far = bd > 42 * P.k, out = far ? clamp((bd - 30) * 0.2, 3, 12) : clamp(0.55 + bd * 0.085, 0.7, 3.2), a = atan2((b.x - gx) * dir, b.z), nearPost = abs(b.z) > P.gw && depth < 7 ? 0.78 : 1; let tx = gx + dir * max(0.55, sin(a) * out), tz = cos(a) * out * nearPost;
  tz = clamp(tz, -P.gw / 2 + 0.25, P.gw / 2 - 0.25); const d = go(p, tx, tz, far ? 3.4 : 5.2, 0.12); if (d < 8) faceBall(p);
}
function gkDistribute(p) {
  const T = p.T, dir = T.dir; if (p.act) return; const out = -dir * P.L / 2 + dir * (P.box - 3.5); if (p.holdT < 1.6) { go(p, out, p.z * 0.7, 3, 0.4); p.face = atan2(dir, 0); return; } p.mx = p.mz = 0; p.face = atan2(dir, 0); if (p.holdT < 2) return;
  let best = null, bs = -9; for (const q of T.players) { if (q === p || q.out) continue; const D = dist2(p.x, p.z, q.x, q.z), s = nearestOpp(T, q.x, q.z, 0.8); if (D < 9 || D > 38 || s < 5) continue; const sc = s - D * 0.1 + laneSafe(T, p.x, p.z, q.x, q.z, 13) * 6; if (sc > bs) { bs = sc; best = q; } }
  if (best && bs > 6 && chance(0.75)) startKick(p, 'gthrow', 0.5, { to: best, gx: best.x + best.vx * 0.6, gz: best.z + best.vz * 0.6, face: atan2(best.x - p.x, best.z - p.z) });
  else { const f = T.players.filter((q) => !q.gk && !q.out && (q.role === 'ST' || q.role === 'W' || q.role === 'AM')), t = pick(f.length ? f : T.players.slice(1)); startKick(p, 'punt', 0.8, { to: t, gx: clamp(t.x, -P.L / 2 + 12, P.L / 2 - 12), gz: t.z, face: atan2(dir, 0) }); }
}

/* ---- Human assistance: who is this pass for, and who should defend next ---- */
function pickReceiver(p, dx, dz, power, kind) {
  const T = p.T, has = hypot(dx, dz) > 0.25, a0 = has ? atan2(dx, dz) : p.h, want = kind === 'lob' ? 14 + 42 * power : kind === 'through' ? 10 + 34 * power : 6 + 34 * power; let best = null, bs = 9;
  for (const q of T.players) {
    if (q === p || q.out) continue; const tl = 0.35, x = q.x + q.vx * tl, z = q.z + q.vz * tl, D = dist2(ball.x, ball.z, x, z); if (D < 2.5 || D > 68) continue; const da = abs(wrapPi(atan2(x - ball.x, z - ball.z) - a0)); if (da > (kind === 'ground' ? 0.95 : 1.05)) continue;
    let s = da * 1.75 + abs(D - want) / 34 + (q.gk ? 0.8 : 0) + (q.act && q.act.k === 'fall' ? 1 : 0) - sat(nearestOpp(T, x, z) / 8) * 0.14; s += max(0, D - want * 1.45 - 3) / 13; if (kind === 'ground') s += (1 - laneSafe(T, ball.x, ball.z, x, z, 13)) * (0.45 + 0.9 * DIFFS[M.diff].aid); if (kind === 'through') { s -= (q.run ? 0.35 : 0) + ((q.x - p.x) * T.dir > 0 ? 0.12 : 0); if ((q.x + q.vx * 0.3) * T.dir > T.offU + 0.4) s += 0.7 * DIFFS[M.diff].aid; } if (s < bs) { bs = s; best = q; }
  }
  return best;
}
function userPass(p, kind, power, ax, az) {
  const T = p.T, dir = T.dir, q = pickReceiver(p, ax, az, power, kind), has = hypot(ax, az) > 0.25, a0 = has ? atan2(ax, az) : p.h;
  if (kind === 'ground') { if (!q) { const D = 8 + 26 * power; return { type: 'pass', gx: ball.x + sin(a0) * D, gz: ball.z + cos(a0) * D, va: 3 + 4 * power }; } const D = dist2(ball.x, ball.z, q.x, q.z), tb = D / 13.5, [x, z] = keepIn(q.x + q.vx * tb * 0.85, q.z + q.vz * tb * 0.85, 1); return { type: 'pass', to: q, gx: x, gz: z }; }
  if (kind === 'through') {
    if (!q) { const D = 14 + 26 * power; return { type: 'through', gx: ball.x + sin(a0) * D, gz: ball.z + cos(a0) * D, va: 3.5 }; }
    const vs = hypot(q.vx, q.vz), ra = vs > 2.5 && q.vx * dir > -1 ? atan2(q.vx + dir * 3, q.vz * 0.8) : atan2(dir, clamp(-q.z * 0.02, -0.4, 0.4) + (has ? sin(0) + az * 0.5 : 0)), lead = lerp(6, 17, power) * lerp(1, P.k, 0.6); const [x, z] = keepIn(q.x + sin(ra) * lead, q.z + cos(ra) * lead, 2.4), D = dist2(ball.x, ball.z, x, z), tr = reachT(q, x, z, 0.4), need = D / max(0.5, tr), lane = laneSafe(T, ball.x, ball.z, x, z, 16);
    if (lane < 0.3 && D > 16) return { type: 'lob', to: q, gx: x, gz: z, ang: 0.66 }; return { type: 'through', to: q, gx: x, gz: z, va: clamp(need * 0.62, 3.6, 9.5) };
  }
  const bu = ball.x * dir, wide = abs(ball.z) > P.boxW / 2 - 5 * P.k && bu > P.L / 2 - 26 * P.k;                      // lob: becomes a whipped cross from wide areas
  if (wide && (!has || az * -sign(ball.z) > -0.2)) { const far = power > 0.55 ? -1 : power > 0.3 ? 0 : 1, tz = sign(ball.z) * far * 5 * P.k; let t = null, bd = 9; for (const m of T.players) { if (m === p || m.out || m.gk) continue; const x = m.x + m.vx * 0.9, z = m.z + m.vz * 0.9; if (!inBox(x, z, dir)) continue; const d = abs(z - tz) + abs(P.L / 2 - 8 * P.k - x * dir) * 0.4; if (d < bd) { bd = d; t = m; } } return { type: 'cross', to: t, gx: t ? clamp(t.x + t.vx * 0.95, -P.L / 2 + 4.5, P.L / 2 - 4.5) : dir * (P.L / 2 - 8 * P.k), gz: t ? t.z + t.vz * 0.95 : tz }; }
  if (!q) { const D = 16 + 40 * power, [x, z] = keepIn(ball.x + sin(a0) * D, ball.z + cos(a0) * D, 2); return { type: 'lob', gx: x, gz: z }; }
  const D = dist2(ball.x, ball.z, q.x, q.z), tb = 0.8 + D / 26, [x, z] = keepIn(q.x + q.vx * tb * 0.8, q.z + q.vz * tb * 0.8, 1.5); return { type: 'lob', to: q, gx: x, gz: z };
}
function rankSwitch(seat) {                                  // best placed defender by time to intercept, favouring goal-side men. A team-mate someone else is controlling is off limits
  const T = M.teams[seat.team], gx = -T.dir * P.L / 2, o = ball.owner || ball, out = [];
  for (const p of T.players) { if (p.gk || p.out || (p.act && p.act.k === 'fall')) continue; const h = seatOf(p); if (h && h !== seat) continue; const side = (p.x - o.x) * T.dir < 0.5 ? 0 : 0.55, lane = abs(wrapPi(atan2(p.x - gx, p.z) - atan2(o.x - gx, o.z))) * 0.25; out.push([p.ic + side + lane, p]); }
  return out.sort((a, b) => a[0] - b[0]).map((e) => e[1]);
}
/* ============================================================
   9. MATCH ENGINE: rules, set pieces, human control, main tick
   ============================================================ */
/* Period n starts at HALF_AT[n] and runs to HALF_LIM[n] minutes: two halves, then two periods of extra time. */
const HALF_AT = [0, 0, 45, 90, 105], HALF_LIM = [0, 45, 90, 105, 120], isET = () => M.half > 2;
const blankStats = () => ({ poss: 0, shots: 0, target: 0, pass: 0, passOk: 0, fouls: 0, corners: 0, offs: 0, tack: 0, int: 0, saves: 0, yellow: 0, red: 0 });
function mkTeam(id, club, kit, form, dir, user, n7, sq, tac = {}) {
  const T = { id, club, kit, form, dir, user, seats: [], press: tac.press === undefined ? club.press : tac.press, ment: tac.ment || 0, subs: 0, subQ: [], wins: 0, extra: 0, off: [], players: [], st: blankStats(), best: null, second: null, offU: 0, line: undefined, front: undefined, phase: 'midblock', tT: 0, press2: false, rush: false, lastPasser: null };
  const S = sq || makeSquad(club, form, n7); T.players = S.xi.map((s, i) => mkPlayer(T, i, s)); T.bench = S.bench.slice(); return T;
}
/* Kit clashes. A striped shirt reads as the mix of its two colours from the stand, so compare those mixes as well as the main colours, and shorts a little. */
const MIXK = [0, 0.5, 0.5, 0.22, 0.5, 0.3, 0.2, 0.45], blend = (a, b, t) => { const x = parseInt(a.slice(1), 16), y = parseInt(b.slice(1), 16), c = (s) => Math.round(((x >> s) & 255) * (1 - t) + ((y >> s) & 255) * t); return '#' + ((1 << 24) | (c(16) << 16) | (c(8) << 8) | c(0)).toString(16).slice(1); };
const kitGap = (p, q) => { const m = (k) => blend(k.a, k.b, MIXK[k.pat]), both = min(hexDist(p.a, q.a), p.pat === 1 || p.pat === 2 || p.pat === 4 ? hexDist(p.b, q.a) * 1.25 : 999, q.pat === 1 || q.pat === 2 || q.pat === 4 ? hexDist(p.a, q.b) * 1.25 : 999); return hexDist(m(p), m(q)) * 0.55 + both * 0.35 + hexDist(p.sh, q.sh) * 0.1 + abs(hexLum(m(p)) - hexLum(m(q))) * 60; };
const kitMemo = new Map();
function awayKit(H, A) {                                     // home colours when they stand out, the change kit when not, and a third kit as a last resort
  const key = H.code + A.code; if (kitMemo.has(key)) return kitMemo.get(key); const h = H.home, opt = [A.home, A.away], g = opt.map((k) => kitGap(h, k)); let k = g[0] > 165 ? A.home : g[1] > g[0] ? A.away : A.home;
  if (max(...g) < 150) { const third = ['#f4f4f1', '#141a2e', '#ffd21f', '#e4572e', '#27b0a6', '#c7a6f2'].map((c) => ({ a: c, b: hexDist(c, A.home.a) > 120 ? A.home.a : A.home.b, pat: 6, sh: c, so: c, nu: hexLum(c) > 0.5 ? '#141a2e' : '#ffffff' })).sort((a, b) => kitGap(h, b) - kitGap(h, a))[0]; if (kitGap(h, third) > max(...g) + 20) k = third; } kitMemo.set(key, k); return k;
}
function newMatch(c) {
  M.mode = c.mode; P = PITCHES[c.mode]; const n7 = c.mode === 7, H = CLUBS[c.home], A = CLUBS[c.away];
  const kitA = awayKit(H, A);
  const okF = (f, d) => ((n7 ? FORMATIONS7 : FORMATIONS)[f] ? f : d);
  const seats = c.seats || (c.user < 0 ? [] : [{ team: c.user }]), hum = (t) => seats.some((q) => q.team === t);
  M.teams = [mkTeam(0, H, H.home, okF(c.formH, n7 ? '2-3-1' : H.form), 1, hum(0), n7, c.sqH, c.tacH), mkTeam(1, A, kitA, okF(c.formA, n7 ? '3-2-1' : A.form), -1, hum(1), n7, c.sqA, c.tacA)]; M.knock = c.knock === true ? 'pens' : c.knock || null; M.heat = !!c.heat; M.cooled = 0; M.comp = c.comp || null; M.rain = !!c.rain; M.mgr = c.mgr; for (const T of M.teams) T.managed = T.id === c.mgr; M.pso = null; M.dv = null; M.lastGoal = null;
  M.seats = seats.map((q, i) => { const s = SEATS[i]; Object.assign(s, { team: q.team, dev: q.dev || 'any', active: null, next: null, lock: 0, mods: {} }); Object.assign(s.ctl, { x: 0, z: 0, sprint: false, close: false, fin: false, chip: false, press2: false, rush: false, contain: false, charge: null }); return s; }); for (const T of M.teams) T.seats = M.seats.filter((q) => q.team === T.id);
  M.players = [...M.teams[0].players, ...M.teams[1].players];
  const off = (r) => mkPlayer(null, 0, { role: 'REF', num: 0, last: 'Referee', pace: 70, phys: 60, drib: 0, def: 0, tall: 1.0, wide: 1, skin: '#b8866c', hair: '#2a1d14', face: 9, boots: '#101114', slot: null, ...r });
  M.ref = off({}); M.lines = [off({ skin: '#5b3827', hair: '#100d0c', face: 0 }), off({ skin: '#a8745a', hair: '#17120f', face: 3 })]; M.lines[0].z = P.W / 2 + 1.1; M.lines[1].z = -P.W / 2 - 1.1; M.lines[0].flag = M.lines[1].flag = 0;
  M.all = [...M.players, M.ref, ...M.lines]; M.all.forEach((p, i) => { p.id = i; });
  Object.assign(M, { score: [0, 0], half: 1, clock: 0, stop: 0, added: 0, mins: c.mins, diff: c.diff, goals: [], t: 0, stateT: 0, poss: 0, possT: 0, pass: null, shot: null, sp: null, pend: null, excite: 0, icT: 0, sets: 0, first: chance(0.5) ? 0 : 1 });
  setupSet({ type: 'kickoff', team: M.first, x: 0, z: 0 });
}

/* ---- Offside, fouls, goals ---- */
function markOffside(k, sp) {
  for (const q of M.players) q.off = false; if (sp === 'corner' || sp === 'throwin' || sp === 'goalkick') return;
  const T = k.T, dir = T.dir, bu = ball.x * dir; let a = -99, b = -99; for (const o of other(T).players) { if (o.out) continue; const u = o.x * dir; if (u > a) { b = a; a = u; } else if (u > b) b = u; }
  const ln = max(b, bu, 0) + 0.12; for (const q of T.players) if (q !== k && !q.out && q.x * dir > ln) { q.off = true; q.offX = q.x; q.offZ = q.z; }
}
function offside(p) { p.T.st.offs++; ball.vx *= 0.3; ball.vz *= 0.3; const L = M.lines[p.offX > 0 === (M.teams[0].dir > 0) ? 0 : 1]; L.flag = 2.4; Bus.emit('whistle', { n: 1 }); award('freekick', 1 - p.team, p.offX, clamp(p.offZ, -P.W / 2 + 1, P.W / 2 - 1), 1.5, 'OFFSIDE'); }
function foul(p, q, sev) {
  if (M.state !== 'play') return; p.T.st.fouls++; M.stop += 22; const pen = inBox(q.x, q.z, -p.T.dir); let card = null; if (chance([0.17, 0.36, 0.66, 0.6][sev]) && !(p.gk && p.cards)) card = 'yellow'; if (sev === 2 && !p.gk && chance(0.05)) card = 'red';
  if (card === 'yellow') { p.cards++; p.T.st.yellow++; p.disc = 'y'; if (p.cards > 1) { card = 'red'; p.disc = '2y'; } } else if (card === 'red') p.disc = p.cards ? 'yr' : 'r'; if (card === 'red') { p.T.st.red++; p.sent = true; } M.booked = card ? p : null; M.cardK = card;
  Bus.emit('whistle', { n: 1, hard: 1 }); award(pen ? 'penalty' : 'freekick', q.team, q.x, clamp(q.z, -P.W / 2 + 1, P.W / 2 - 1), card ? 2.8 : 1.8, pen ? 'PENALTY' : 'FOUL'); if (card) Bus.emit('card', { p, card }); if (sev === 2 && M.mode === 11 && !q.gk && chance(0.07)) headInjury(q);
}
/* Team conduct score: only the heaviest deduction counts for each man in a match. */
const CONDUCT = { y: -1, '2y': -3, r: -4, yr: -5 }, conduct = (T) => [...T.players, ...T.off].reduce((s, p) => s + (CONDUCT[p.disc] || 0), 0);
function award(type, team, x, z, delay, label) { if (M.state !== 'play') return; M.state = 'dead'; M.stateT = 0; M.deadD = delay; M.pend = { type, team, x, z }; ball.owner = null; M.pass = null; M.shot = null; for (const p of M.players) { p.off = false; p.q = null; p.run = null; } Bus.emit('award', { type, team, label }); }
function goalScored(side) {
  if (M.pso) return psoResult(true);
  const T = M.teams.find((t) => t.dir === side), sh = M.shot; let by = sh && sh.by.team === T.id ? sh.by : ball.last, og = false; if (by && by.team !== T.id) { const r = T.players.find((p) => M.t - (p.lastShot || -9) < 2.6); if (r) by = r; else og = true; }
  M.score[T.id]++; M.stop += 38; const min = floor(M.clock / 60) + 1; if (!og && by) by.goals = (by.goals || 0) + 1; const g = { team: T.id, min, by, og, assist: !og && T.lastPasser && T.lastPasser !== by ? T.lastPasser : null, D: sh ? sh.D : 0 }; M.goals.push(g);
  M.lastPassT = !og && g.assist ? M.t : 0; M.state = 'goal'; M.stateT = 0; M.pass = null; M.shot = null; ball.owner = null; M.lastGoal = g; for (const p of M.players) { p.q = null; p.run = null; p.off = false; if (p.act && p.act.k !== 'fall') p.act = null; }
  const c = og ? T.best || T.players[1] : by, st = floor(rnd() * 3); g.star = c; if (c) { c.act = { k: 'celebrate', t: 0, D: 7, style: st, cx: side * (P.L / 2 - 4), cz: (c.z >= 0 ? 1 : -1) * (P.W / 2 - 4) }; }
  Bus.emit('goal', { g, T, side }); Bus.emit('whistle', { n: 2 });
}

/* ---- Set pieces ---- */
const put = (p, x, z, face) => { p.x = clamp(x, -P.L / 2 - 1, P.L / 2 + 1); p.z = clamp(z, -P.W / 2 - 1, P.W / 2 + 1); p.vx = p.vz = p.mx = p.mz = p.vy = p.y = 0; p.act = null; p.q = null; p.run = null; p.hx = p.x; p.hz = p.z; p.sx = p.x; p.sz = p.z; p.noTouch = 0; p.task = 'home'; p.hold = 0; if (face !== undefined) p.h = face; };
function setupSet(s) {
  if (s.type !== 'penalty') for (const T of M.teams) runSubs(T);
  const { L, W, k } = P, T = M.teams[s.team], O = other(T), dir = T.dir; let { type, x, z } = s; ball.owner = null; ball.held = null; M.pass = null; M.shot = null; M.poss = T.id; M.possT = 5; M.state = 'set'; M.stateT = 0; M.pend = null;
  M.brk = false; for (const p of M.players) if (p.sent && !p.out) { p.out = true; p.x = 0; p.z = P.W / 2 + 60; }
  if (type === 'throwin') { x = clamp(x, -L / 2 + 1.5, L / 2 - 1.5); z = sign(z) * (W / 2 + 0.1); }
  if (type === 'corner') { x = dir * (L / 2 - 0.25); z = sign(z || 1) * (W / 2 - 0.25); }
  if (type === 'goalkick') { x = -dir * (L / 2 - P.six); z = (sign(z) || 1) * P.sixW * 0.3; }
  if (type === 'penalty') { x = dir * (L / 2 - P.pen); z = 0; }
  if (type === 'freekick' && inBox(x, z, -dir)) x = -dir * (L / 2 - P.six - 1);
  ball.set(x, BR, z); for (const t of M.teams) { t.line = t.front = undefined; t.tT = 0; teamThink(t); }
  const face = (p) => atan2(ball.x - p.x, ball.z - p.z), jit = () => rand(-0.8, 0.8), gd = hypot(dir * L / 2 - x, z), live = (t) => t.players.filter((p) => !p.gk && !p.out);
  if (type === 'kickoff') for (const t of M.teams) for (const p of t.players) { if (p.out) continue; if (p.gk) { put(p, -t.dir * (L / 2 - 2), 0, atan2(t.dir, 0)); continue; } let u = lerp(-L / 2 + 17 * k, -3.2 * k, p.slot[1] * 0.92), v = p.slot[2] * W * 0.36; if (t !== T && hypot(u, v) < P.circ + 0.6) u = -P.circ - 1.2; put(p, u * t.dir, v, atan2(t.dir, 0)); }
  else for (const t of M.teams) for (const p of t.players) { if (p.out) continue; if (p.gk) { const a = -t.dir * L / 2, d = dist2(x, z, a, 0); put(p, a + t.dir * (t === T ? clamp(d * 0.13, 2, 11) : clamp(d * 0.1, 0.6, 6)), clamp(z * 0.08, -2.4, 2.4), 0); continue; } put(p, p.hx + jit(), p.hz + jit(), 0); }
  let taker = null; const byD = (t, px, pz) => live(t).sort((a, b) => dist2(a.x, a.z, px, pz) - dist2(b.x, b.z, px, pz)), bestAt = (t, q) => live(t).sort((a, b) => b.info[q] - a.info[q])[0];
  if (type === 'kickoff') { const f = live(T).sort((a, b) => b.slot[1] - a.slot[1]); taker = f[0]; put(taker, -dir * 0.55, 0.1, atan2(dir, 0)); const m = f[1]; put(m, -dir * 5.5, 5.5, atan2(dir, 0)); }
  else if (type === 'throwin') {
    taker = byD(T, x, z).find((p) => p.role !== 'CB' && p.role !== 'ST') || byD(T, x, z)[0]; put(taker, x, z + sign(z) * 0.25, atan2(0, -sign(z)));
    const near = byD(T, x, z).filter((p) => p !== taker).slice(0, 3), ofs = [[7, 7], [-8, 9], [1, 13]]; near.forEach((p, i) => put(p, clamp(x + dir * ofs[i][0] * k, -L / 2 + 3, L / 2 - 3), z - sign(z) * ofs[i][1] * k)); const mk = byD(O, x, z).slice(0, 3); mk.forEach((p, i) => { const m = near[i]; if (m) put(p, m.x - dir * -1.9, m.z * 0.94 + jit() * 0.5); });
    ball.held = taker; taker.holdT = 0;
  } else if (type === 'corner') {
    taker = bestAt(T, 'pass'); put(taker, x + dir * 1.3, z + sign(z) * 1.1); const sz = sign(z), atk = live(T).filter((p) => p !== taker).sort((a, b) => b.info.phys + (b.role === 'CB' ? 14 : 0) - a.info.phys - (a.role === 'CB' ? 14 : 0)), n = M.mode === 7 ? 3 : 6;
    const spots = [[6, 3.4], [8, -0.5], [10.5, 2], [11.5, -3.6], [7, -5.6], [16.5, 1.5]]; atk.slice(0, n).forEach((p, i) => put(p, dir * (L / 2 - spots[i][0] * k) + jit() * 0.5, sz * spots[i][1] * k + jit() * 0.5)); if (atk[n]) put(atk[n], dir * (L / 2 - 9 * k), sz * (W / 2 - 8 * k)); atk.slice(n + 1).forEach((p, i) => put(p, dir * (4 - i * 7) * k, (i % 2 ? 1 : -1) * 8 * k));
    const df = live(O).sort((a, b) => b.info.def - a.info.def); [[1, 3.3], [5, 1]].slice(0, M.mode === 7 ? 1 : 2).forEach((s0) => { const p = df.shift(); if (p) put(p, dir * (L / 2 - s0[0]), sz * s0[1]); }); atk.slice(0, n).forEach((q) => { const p = df.shift(); if (p) put(p, q.x + dir * 1.1, q.z + jit() * 0.4); }); df.forEach((p, i) => put(p, dir * (i ? 2 : 19) * k, (i ? -6 : 3) * sz * k));
  } else if (type === 'goalkick') {
    taker = T.players[0]; put(taker, x - dir * 2.4, z - 0.7); for (const p of live(O)) if (inBox(p.x, p.z, -dir)) put(p, -dir * (L / 2 - P.box - 2), p.z); live(T).filter((p) => p.role === 'CB').slice(0, 2).forEach((p, i) => put(p, -dir * (L / 2 - 7 * k), (i ? 1 : -1) * (P.boxW / 2 - 3)));
  } else if (type === 'freekick') {
    const shot = gd < 32 * k; taker = shot ? bestAt(T, 'shoot') : byD(T, x, z)[0]; const a = atan2(dir * L / 2 - x, -z); put(taker, x - sin(a) * 2.5 + cos(a) * 0.9, z - cos(a) * 2.5 - sin(a) * 0.9);
    const wd = (M.mode === 7 ? 6 : 9.15); for (const p of live(O)) { const d = dist2(p.x, p.z, x, z); if (d < wd + 0.4) { const b = atan2(p.x - x, p.z - z); put(p, x + sin(b) * (wd + 1), z + cos(b) * (wd + 1)); } } for (const p of live(T)) if (p !== taker && dist2(p.x, p.z, x, z) < 3) put(p, p.x - dir * 6, p.z + 4);
    if (shot) { const n = gd < 22 * k ? 5 : gd < 27 * k ? 4 : 3, wl = byD(O, x + sin(a) * wd, z + cos(a) * wd).slice(0, M.mode === 7 ? min(n, 3) : n), near = sign(z || 1) * 0.5, wa = atan2(dir * L / 2 - x, near * P.gw * 0.5 - z); wl.forEach((p, i) => { const o = (i - (wl.length - 1) / 2) * 0.62; put(p, x + sin(wa) * wd + cos(wa) * o, z + cos(wa) * wd - sin(wa) * o); p.wall = true; });
      live(T).filter((p) => p !== taker && p.role !== 'CB').slice(0, 5).forEach((p, i) => { const u = min(L / 2 - (9 + i * 1.6) * k, max(T.offU - 0.6, 0)); put(p, dir * u, (i - 2) * 5 * k + sign(z) * -3); }); const g = O.players[0]; if (!g.out) put(g, dir * (L / 2 - 0.7), clamp(-near * 1.7 + z * 0.02, -2, 2)); }
  } else if (type === 'penalty') {
    taker = bestAt(T, 'shoot'); put(taker, x - dir * 3.4, 1.4); let i = 0; for (const p of M.players) { if (p === taker || p.gk || p.out) continue; put(p, dir * (L / 2 - P.box - 1.6 - (i % 3) * 1.8), -P.boxW * 0.42 + (i++) * P.boxW * 0.84 / (M.players.length - 3)); } put(O.players[0], dir * (L / 2 - 0.35), 0); if (!T.players[0].out) put(T.players[0], -dir * (L / 2 - 14), 0);
  }
  if (M.pso) {                                               // shoot-out: everyone else links arms on halfway
    const shots = M.pso.k[T.id].length, line = live(T).sort((a, b) => b.info.shoot - a.info.shoot); taker = line[shots % line.length]; for (const t of M.teams) live(t).forEach((p, i) => put(p, -dir * 1.5 + (i % 2) * 0.4, (t === T ? -1 : 1) * (3 + i * 0.95))); put(taker, x - dir * 3.4, 1.4); if (!T.players[0].out) put(T.players[0], dir * (L / 2 - 6), W * 0.4); M.dv = null;
  }
  for (const p of M.players) { if (!p.out && p !== taker) p.h = face(p); } if (type !== 'kickoff' && type !== 'throwin') taker.h = face(taker);
  M.sp = { type, T, taker, x, z, t: 0, wait: rand(0.9, 1.7) + (type === 'penalty' ? 1 : 0), aim: type === 'throwin' ? atan2(dir * 0.4, -sign(z)) : type === 'corner' ? atan2(-dir * 0.15, -sign(z)) : type === 'penalty' ? atan2(dir, 0) : atan2(dir * L / 2 - x, type === 'freekick' && gd < 34 * k ? -z : -z * 0.4), fire: null, gd };
  M.sets++; M.icT = 0; for (const s of M.seats) { s.active = s.next = null; s.lock = M.t + 0.5; }
  for (const U of M.teams) U.seats.forEach((s, i) => { const lead = i === M.sets % U.seats.length; s.active = lead && U === T ? taker : lead && type === 'penalty' ? U.players[0] : byD(U, x, z).find((p) => p !== taker && !seatOf(p)); });          // two on one team take turns at set pieces
  const rx = clamp(x - dir * 11, -L / 2 + 6, L / 2 - 6); Object.assign(M.ref, { x: rx, z: clamp(z * 0.7 + (z > 0 ? -9 : 9), -W / 2 + 6, W / 2 - 6), vx: 0, vz: 0 }); M.ref.h = face(M.ref);
  Bus.emit('setpiece', { type, T, taker }); if (type === 'kickoff' || type === 'penalty') Bus.emit('whistle', { n: 1, soft: 1 });
}
function setPieceTaken() { const s = M.sp; if (!s) return; M.sp = null; if (s.type === 'penalty') { const tz = s.fire && s.fire.tz !== undefined ? s.fire.tz : ball.vz; M.dv = s.dive || { z: (sign(tz) || 1) * (chance(0.47) ? 1 : -1) };          // a keeper who waits for a penalty is beaten, so everybody picks a side
    if (M.pso) M.pso.live = true; } M.state = 'play'; M.stateT = 0; ball.held = null; M.possT = 5; for (const p of M.players) { p.think = rnd() * 0.12; if (p.wall) { p.wall = false; if (M.shot) { p.vy = rand(2.2, 2.9); p.y = 0.01; } } } if (s.type === 'corner') { s.T.st.corners++; for (const p of s.T.players) if (inBox(p.x, p.z, s.T.dir) && chance(0.8)) p.run = { k: 'box', t: 0, D: 2.2, x: s.T.dir * (P.L / 2 - rand(4, 8) * P.k), z: p.z * 0.55 + rand(-2, 2) }; } }
function setStep(h) {
  const s = M.sp, t = s.taker, seat = seatOf(t), usr = !!seat, Ctl = usr ? seat.ctl : SEATS[0].ctl, gs = s.type === 'penalty' ? seatOf(other(s.T).players[0]) : null; s.t += h; if (gs && hypot(gs.ctl.x, gs.ctl.z) > 0.4) s.dive = { z: gs.ctl.z };
  for (const p of M.players) { if (p === t || p.out) continue; p.mx = p.mz = 0; faceBall(p); if (s.type === 'penalty' && p.gk && p.T !== s.T && !s.fire) p.mz = sin(M.t * 3.4) * 0.7; }
  if (s.fire) {                                             // run-up, then strike
    const f = s.fire; if (t.act) { t.mx *= 0.96; t.mz *= 0.96; return; }
    if (ball.held === t || s.type === 'kickoff') { startKick(t, f.type, f.power, { ...f, sp: s.type, face: atan2(f.gx - t.x, f.gz - t.z) }); return; }
    const d = dist2(t.x, t.z, ball.x, ball.z); go(t, ball.x, ball.z, f.type === 'shot' ? 5.6 : 4.2, 0.1); t.face = atan2(ball.x - t.x, ball.z - t.z); if (d < 1.05) startKick(t, f.type, f.power, { ...f, sp: s.type, quick: 0.1 }); return;
  }
  t.mx = t.mz = 0; if (usr) { const m = hypot(Ctl.x, Ctl.z); if (m > 0.3) { const a = atan2(Ctl.x, Ctl.z), lim = s.type === 'throwin' ? 1.35 : s.type === 'corner' ? 1.2 : PI; if (s.type === 'throwin') { const b = atan2(0, -sign(s.z)); s.aim = b + clamp(wrapPi(a - b), -lim, lim); } else s.aim = a; } if (s.type === 'throwin' || s.type === 'kickoff') t.face = s.aim; else if (s.type === 'freekick') t.face = atan2(ball.x - t.x, ball.z - t.z); if (s.t > 14) cpuSet(s); return; }
  if (s.t > s.wait) cpuSet(s);
}
function cpuSet(s) {
  const T = s.T, dir = T.dir, t = s.taker, k = P.k, gx = dir * P.L / 2;
  if (s.type === 'kickoff') { const q = T.players.filter((p) => p !== t && !p.gk && !p.out).sort((a, b) => dist2(a.x, a.z, 0, 0) - dist2(b.x, b.z, 0, 0))[0]; s.fire = { type: 'pass', power: 0.3, to: q, gx: q.x, gz: q.z }; return; }
  if (s.type === 'penalty') { const c = rnd(), sd = chance(0.5) ? 1 : -1; s.fire = { type: 'shot', power: rand(0.55, 0.78), tz: c < 0.12 ? 0 : sd * (P.gw / 2 - rand(0.45, 1.1)), ty: c < 0.12 ? 1.1 : rand(0.25, 1.5), gx, gz: 0 }; return; }
  if (s.type === 'throwin') { const b = bestPass(t, { throwIn: true, short: true }), q = b ? b.to : T.players.filter((p) => p !== t && !p.out && !p.gk).sort((a, c) => dist2(a.x, a.z, s.x, s.z) - dist2(c.x, c.z, s.x, s.z))[0]; const [x, z] = keepIn(q.x + q.vx * 0.4, q.z + q.vz * 0.4, 1); s.fire = { type: 'throwin', power: 0.4, to: q, gx: x, gz: z }; return; }
  if (s.type === 'corner') { if (chance(0.16)) { const q = bestPass(t, { short: true }); if (q && q.safe > 0.7) { s.fire = { type: 'pass', power: 0.35, to: q.to, gx: q.x, gz: q.z }; return; } } const c = T.players.filter((p) => p !== t && inBox(p.x, p.z, dir)), q = pick(c.length ? c : T.players.slice(1)); s.fire = { type: 'cross', power: 0.6, to: q, gx: dir * (P.L / 2 - rand(4.5, 9.5) * k), gz: q.z * 0.7 }; return; }
  if (s.type === 'goalkick') { const q = bestPass(t, { short: true }); if (q && q.safe > 0.85 && chance(0.62)) s.fire = { type: 'pass', power: 0.4, to: q.to, gx: q.x, gz: q.z }; else { const f = T.players.filter((p) => !p.gk && !p.out && p.slot[1] > 0.45), r = pick(f); s.fire = { type: 'lob', power: 0.8, to: r, gx: clamp(r.x, -P.L / 2 + 34 * k, P.L / 2 - 34 * k), gz: r.z, ang: 0.7 }; } return; }
  if (s.gd < 30 * k && goalAngle(s.x, s.z, dir) > 0.15) { const sd = -sign(s.z || rand(-1, 1)), far = chance(0.55); s.fire = { type: 'shot', power: clamp(0.42 + s.gd / 60, 0.4, 0.8), fin: chance(0.7), tz: sd * (far ? 1 : -1) * (P.gw / 2 - 0.5), ty: rand(1.2, P.gh - 0.35), gx, gz: 0 }; return; }
  const q = bestPass(t); if (s.gd < 46 * k && chance(0.6)) { const c = T.players.filter((p) => p !== t && !p.gk && !p.out && dist2(p.x, p.z, gx, 0) < 26 * k); if (c.length) { const r = pick(c); s.fire = { type: 'cross', power: 0.6, to: r, gx: clamp(r.x + dir * 3, -P.L / 2 + 6, P.L / 2 - 6), gz: r.z * 0.8 }; return; } } if (q) s.fire = { type: q.type, power: 0.45, to: q.to, gx: q.x, gz: q.z, va: q.va }; else s.fire = { type: 'clear', power: 0.7, gx: s.x + dir * 30, gz: s.z * 0.5 };
}

/* ---- Human control: everything below belongs to one seat ---- */
const Ctl = SEATS[0].ctl;
const dropCharges = () => { for (const s of M.seats) s.ctl.charge = null; };
/* Hand a player to whoever controls his team. With two people on one team the passer keeps following his pass, otherwise the nearer one takes over. */
function setActive(p, by) {
  if (!p || p.out || !p.T || !p.T.seats.length || seatOf(p)) return; const S = p.T.seats; let s = S[0];
  if (S.length > 1) { const from = by && seatOf(by), has = ball.owner || ball.held; if (from && from.team === p.team) s = from; else { const d = (q) => (q.active ? dist2(q.active.x, q.active.z, p.x, p.z) + (q.active === has ? 99 : 0) : -1); s = d(S[0]) <= d(S[1]) ? S[0] : S[1]; } }
  takeOver(s, p, 0.35);
}
function takeOver(s, p, lock) { if (s.active) { s.active.think = 0; s.active.q = null; } s.active = p; s.lock = M.t + lock; Bus.emit('active', { p, seat: s }); }
const userAttacks = (s) => (s ? (M.poss === s.team && (ball.owner || ball.held || M.pass || M.sp)) || (!ball.owner && !ball.held && s.active && s.active.ic <= ((other(M.teams[s.team]).best || {}).ic || 9)) : false);
function ctlDown(s, b) {
  const p = s.active, C = s.ctl; if (!p) return; const atk = M.state === 'set' ? M.sp && M.sp.T.id === s.team : userAttacks(s);
  if (M.state !== 'play' && M.state !== 'set') return;
  if (b === 'mod2') { if (!atk) switchPlayer(s); return; } if (b === 'mod1') return;
  if (atk) { C.charge = { type: b, t: 0 }; return; }
  if (M.state !== 'play') return; if (b === 'pass' || b === 'shoot') { C.contain = b === 'pass'; if (dist2(p.x, p.z, ball.x, ball.z) < 2.1 && ball.owner) startTackle(p); else if (b === 'shoot') startTackle(p); } else if (b === 'lob') startSlide(p, C.x, C.z);
}
function ctlUp(s, b) {
  const C = s.ctl; if (b === 'pass') C.contain = false; const c = C.charge; if (!c || c.type !== b) return; C.charge = null; if (!s.active) return; userAction(s, b, chargePower(c));
}
const chargePower = (c) => sat(c.type === 'shoot' ? 0.12 + c.t / 0.95 : 0.1 + c.t / 0.85);
function userAction(seat, b, pw) {
  const Ctl = seat.ctl, p = seat.active, has = hypot(Ctl.x, Ctl.z) > 0.25, ax = has ? Ctl.x : fx(p), az = has ? Ctl.z : fz(p), T = p.T, gx = T.dir * P.L / 2;
  if (M.state === 'set') { const s = M.sp; if (!s || s.taker !== p || s.fire) return; const sx = sin(s.aim), sz = cos(s.aim);
    if (s.type === 'throwin') { const u = userPass(p, 'ground', pw * 0.5, sx, sz), D = u.to ? 0 : 9; s.fire = { type: 'throwin', power: pw, to: u.to, gx: u.to ? u.gx : p.x + sx * D, gz: u.to ? u.gz : p.z + sz * D }; }
    else if (b === 'shoot' && s.type !== 'kickoff' && s.type !== 'goalkick') s.fire = { type: 'shot', power: pw, fin: Ctl.fin || s.type === 'freekick' && !Ctl.chip && pw < 0.75, aim: has, az: has ? Ctl.z : 0, gx, gz: 0, tz: s.type === 'penalty' && !has ? 0 : undefined };
    else { const u = userPass(p, b === 'lob' || (b === 'shoot' && s.type === 'goalkick') ? 'lob' : b === 'through' ? 'through' : 'ground', pw, sx, sz); s.fire = { power: pw, ...u, ang: u.ang || (s.type === 'goalkick' && u.type === 'lob' ? 0.68 : undefined) }; } return; }
  if (M.state !== 'play') return;
  if (ball.held === p) { if (p.act) return; const u = userPass(p, b === 'pass' || b === 'through' ? 'ground' : 'lob', pw, ax, az), punt = b === 'lob' || b === 'shoot', D = 26 + 30 * pw; startKick(p, punt ? 'punt' : 'gthrow', pw, punt ? { to: u.to, gx: u.to ? u.gx : clamp(p.x + ax * D, -P.L / 2 + 5, P.L / 2 - 5), gz: u.to ? u.gz : clamp(p.z + az * D, -P.W / 2 + 3, P.W / 2 - 3), face: atan2(ax, az) } : { to: u.to, gx: u.gx, gz: u.gz, face: atan2(u.gx - p.x, u.gz - p.z) }); return; }
  let o; if (b === 'shoot') o = { type: Ctl.chip ? 'chip' : 'shot', fin: Ctl.fin, aim: has, az: has ? Ctl.z : 0, gx, gz: 0 }; else o = userPass(p, b === 'lob' ? 'lob' : b === 'through' ? 'through' : 'ground', pw, ax, az);
  const u = p.x * T.dir; if (b === 'shoot' && u < P.L / 2 - 46 * P.k) o = u < -P.L * 0.1 ? { type: 'clear', gx: clamp(p.x + ax * 40, -P.L / 2 + 4, P.L / 2 - 4), gz: clamp(p.z + az * 40, -P.W / 2 + 2, P.W / 2 - 2) } : o;
  const near = dist2(p.x, p.z, ball.x, ball.z) < 1.3 && ball.y < 1.2;
  if ((ball.owner === p || near) && !p.act) { const f = b === 'shoot' ? atan2(gx - p.x, -p.z) : atan2(o.gx - p.x, o.gz - p.z); startKick(p, o.type, pw, { ...o, face: abs(wrapPi(f - p.h)) > 0.9 ? p.h + clamp(wrapPi(f - p.h), -1.3, 1.3) : undefined }); }
  else p.q = { ...o, power: pw, ax, az, aim: has, exp: M.t + 1.5 };
}
function switchPlayer(s) { const a = s.active, n = rankSwitch(s).find((p) => p !== a); if (n) { a.think = 0; s.active = n; s.lock = M.t + 1.6; Bus.emit('switch', { p: n, seat: s }); } }
function userMove(p) {
  const Ctl = seatOf(p).ctl;
  if (ball.owner === p && M.t < (p.feT || 0)) { p.face = null; p.task = 'user'; p.close = false; p.sprint = true; p.mx = p.fex * 6.3; p.mz = p.fez * 6.3; return; }                  // right-stick feint: a short, sharp cut
  const m = min(1, hypot(Ctl.x, Ctl.z)), own = ball.owner === p, top = topSpeed(p), d = dist2(p.x, p.z, ball.x, ball.z); p.face = null; p.task = 'user'; p.close = Ctl.close; p.sprint = Ctl.sprint && m > 0.3 && p.stam > 0.07;
  if (ball.held === p) { p.mx = Ctl.x * 3.4; p.mz = Ctl.z * 3.4; if (m < 0.2) p.face = atan2(p.T.dir, 0); const gx = -p.T.dir * P.L / 2; if (!inBox(p.x + p.mx * 0.2, p.z + p.mz * 0.2, -p.T.dir)) { p.mx = (gx - p.x) * 0.2; p.mz = -p.z * 0.1; } p.holdT += 0; if (p.holdT > 7 && !p.act) gkDistribute(p); return; }
  if (!own && M.pass && M.pass.to === p && !ball.owner) { chaseBall(p); if (m > 0.5 && p.ic > 0.55) { const s = hypot(p.mx, p.mz), w = 0.3; p.mx = lerp(p.mx, Ctl.x * top, w); p.mz = lerp(p.mz, Ctl.z * top, w); const n = hypot(p.mx, p.mz) || 1, v = max(s, 3.5); p.mx *= v / n; p.mz *= v / n; } return; }
  if (Ctl.contain && !own && ball.owner && ball.owner.team !== p.team) { const o = ball.owner, gx = -p.T.dir * P.L / 2, a = atan2(gx - o.x, -o.z), bx = ball.x + o.vx * 0.25 + sin(a) * 1.35, bz = ball.z + o.vz * 0.25 + cos(a) * 1.35; go(p, bx, bz, d > 3 ? top : 5.2, 0.1); if (m > 0.3) { p.mx = lerp(p.mx, Ctl.x * top, 0.35); p.mz = lerp(p.mz, Ctl.z * top, 0.35); } if (d < 4.5) faceBall(p); if (d < 1.25 && p.tackT <= 0 && dist2(o.x, o.z, ball.x, ball.z) > 0.62) startTackle(p); return; }
  let sp = own ? (p.close ? 2.9 : p.sprint ? top * 0.91 : 5.3) : p.close ? 3.8 : p.sprint ? top : 5.9; sp *= m > 0.12 ? lerp(0.5, 1, m) : 0; p.mx = m > 0.12 ? Ctl.x / m * sp : 0; p.mz = m > 0.12 ? Ctl.z / m * sp : 0;
  if (own && sp > 0) { const w = sat((d - 0.72) / 1.1) * 0.85, bx = ball.x + ball.vx * 0.2 - p.x, bz = ball.z + ball.vz * 0.2 - p.z, bl = hypot(bx, bz) || 1; const mx = lerp(p.mx / sp, bx / bl, w), mz = lerp(p.mz / sp, bz / bl, w), ml = hypot(mx, mz) || 1; p.mx = mx / ml * sp; p.mz = mz / ml * sp; }
  else if (!own && !ball.owner && !ball.held) { const bx = p.icx - p.x, bz = p.icz - p.z, bl = hypot(bx, bz) || 1; if (m < 0.15 && p === p.T.best && p.ic < 2) { chaseBall(p); return; } if (sp > 0 && bl < 9 && (bx * p.mx + bz * p.mz) / (bl * sp) > 0.55) { p.mx = lerp(p.mx, bx / bl * sp, 0.6); p.mz = lerp(p.mz, bz / bl * sp, 0.6); } }
  else if (!own && (Ctl.close || m < 0.15)) { faceBall(p); }
}
function autoSwitch() {
  if (M.state !== 'play' || M.pso) return; const o = ball.owner || ball.held;
  for (const s of M.seats) {
    const T = M.teams[s.team]; if (o && o.team === T.id) { setActive(o); s.next = null; if (s.active && s.active.gk && s.active !== o) { const r = rankSwitch(s)[0]; if (r) takeOver(s, r, 0.35); } continue; }
    if (M.pass && M.pass.from.team === T.id && M.pass.to && !M.pass.to.out) { if (!seatOf(M.pass.to) && M.t > s.lock) setActive(M.pass.to, M.pass.from); s.next = null; continue; }
    const r = rankSwitch(s), a = s.active; s.next = r.find((p) => p !== a) || null; if (!a || a.out || a.gk) { if (r[0]) takeOver(s, r[0], 0.35); continue; }
    if (M.t < s.lock || a.act) continue; const b = r[0]; if (!b || b === a) continue; const free = !o, gap = a.ic - b.ic, far = hypot(a.x - ball.x, a.z - ball.z) > 14; if (T.seats.length > 1 ? far && gap > 1.2 : free ? gap > 0.45 : gap > 1.5 && far) { a.think = 0; s.active = b; s.lock = M.t + 1.1; Bus.emit('active', { p: b, seat: s }); }
  }
}

/* ---- Celebration, officials ---- */
function celebrateStep(h) {
  const g = M.lastGoal, c = g.star; if (c && c.act && c.act.k === 'celebrate') { const a = c.act, d = dist2(c.x, c.z, a.cx, a.cz); if (a.style === 1 && a.t > 1.5) { a.slide = (a.slide || 0) + h; c.mx *= 1 - 1.3 * h; c.mz *= 1 - 1.3 * h; } else if (d > 1.5) go(c, a.cx, a.cz, 7.2, 1); else { c.mx = c.mz = 0; c.face = atan2(-c.x, sign(c.z)); } }
  for (const p of M.players) { if (p === c || p.act || p.out) continue; p.face = null; if (p.team === g.team && !p.gk && c) { const d = go(p, c.x - (c.x - p.x) * 0.1, c.z, 6.6, 1.5 + (p.i % 4) * 0.45); if (d < 3 && M.stateT > 1.8 && !p.act) p.act = { k: 'celebrate', t: 0, D: 5, style: 2, cx: p.x, cz: p.z }; } else { go(p, p.hx * 0.6, p.hz, 1.3, 1); } }
}
function officials(h) {
  const r = M.ref, d = M.teams[M.poss].dir; const tx = clamp(ball.x - d * 9, -P.L / 2 + 8, P.L / 2 - 8), tz = clamp(ball.z * 0.6 + (ball.x > 0 ? -8 : 8), -P.W / 2 + 7, P.W / 2 - 7), e = dist2(r.x, r.z, tx, tz); r.face = null; if (M.state === 'play' || M.state === 'dead') go(r, tx, tz, e > 9 ? 6.8 : e > 4 ? 4.4 : 1.8, 2.2); else r.mx = r.mz = 0; if (e < 6) r.face = atan2(ball.x - r.x, ball.z - r.z); integrate(r, h);
  M.lines.forEach((l, i) => { const s = i ? -1 : 1, T = M.teams.find((t) => t.dir === -s); let a = 99, b = 99; for (const p of T.players) { if (p.out) continue; const u = p.x * s; if (-u < a) { b = a; a = -u; } else if (-u < b) b = -u; } let x = s * clamp(max(-b, ball.x * s, 0), 0, P.L / 2); if (M.sp && M.sp.type === 'throwin' && sign(M.sp.z) === (i ? -1 : 1) && abs(x - M.sp.x) < 4) x = M.sp.x + s * 4; l.mx = clamp((x - l.x) * 2.4, -6.5, 6.5); l.mz = ((i ? -1 : 1) * (P.W / 2 + 1.1) - l.z) * 2; l.face = abs(l.mx) > 4.5 ? null : atan2(0, i ? 1 : -1); l.flag = max(0, l.flag - h); integrate(l, h); });
}

/* New shape: everyone moves to the slot that suits him best, and his ability follows the job he is doing. */
function reshape(T, f) {
  T.form = f; const S = (M.mode === 7 ? FORMATIONS7 : FORMATIONS)[f], v = (p, r) => (p.sent || p.out ? -40 : 0) + (p.info.src ? rateIn(p.info.src, r) : p.role === r ? 75 : p.gk !== (r === 'GK') ? 20 : 66); T.players = bestXI(T.players, S, v).xi; T.players.forEach((p, i) => { p.i = i; p.slot = S[i]; refit(p); }); T.line = T.front = undefined; T.tT = 0;
}
function refit(p) { p.role = p.slot[0]; if (!p.info.src) return; const n = matchInfo(p.info.src, p.slot); for (const k of ['pace', 'shoot', 'pass', 'drib', 'def', 'phys', 'gk', 'role']) p.info[k] = n[k]; p.vmax = 6.85 + (p.info.pace - 50) / 47 * 2.05; p.acc = 8.6 + (p.info.pace - 50) / 47 * 3.2; }

/* The captain: the most experienced good player on the pitch. When he goes off, the next one takes the armband. */
function captainOf(T) { const c = T.cap; if (c && T.players.includes(c) && !c.out && !c.sent) return c; const v = (p) => (p.info.src ? p.info.src.age * 0.55 + rateIn(p.info.src, p.role) * 0.4 : 20 + p.num * 0.01) - (p.gk ? 2.5 : 0) - (p.role === 'W' ? 1 : 0); return (T.cap = T.players.filter((p) => !p.out && !p.sent).sort((a, b) => v(b) - v(a))[0] || T.players[0]); }

/* ---- Substitutions: queued at any time, made at the next stoppage, and nobody comes back on ----
   Five each, in no more than three stoppages. Changes at an interval do not use one up. Extra time brings one more change and one more stoppage.
   A head injury allows a change that costs nothing, and the other side gets an extra one too. */
const subMax = (T) => 5 + (isET() || M.state === 'et' ? 1 : 0) + T.extra, winMax = () => 3 + (isET() ? 1 : 0), atBreak = () => M.brk || M.state === 'half' || M.state === 'et' || M.state === 'et2';
const subLeft = (T) => max(0, subMax(T) - T.subs - T.subQ.filter((q) => !q.con).length), winLeft = (T) => max(0, winMax() - T.wins), canSub = (T) => subLeft(T) > 0 && (atBreak() || winLeft(T) > 0);
function queueSub(T, out, inn) { if (!canSub(T) || out.out || out.sent || T.subQ.some((q) => q.out === out || q.inn === inn)) return false; T.subQ.push({ out, inn }); return true; }
function headInjury(p) { const T = p.T, b = T.bench.filter((q) => q.role !== 'GK' && !T.subQ.some((k) => k.inn === q)).sort((a, c) => (c.src ? rateIn(c.src, p.role) : 60) - (a.src ? rateIn(a.src, p.role) : 60))[0]; if (!b || T.subQ.some((k) => k.out === p)) return; T.subQ.push({ out: p, inn: b, con: true }); other(T).extra++; p.stam = min(p.stam, 0.3); Bus.emit('headinjury', { p, on: b }); }
function runSubs(T) {
  if (M.pso) return; if (!T.user && !T.managed) autoSubs(T); let used = false; while (T.subQ.length) { const { out, inn, con } = T.subQ.shift(), i = T.players.indexOf(out), k = T.bench.indexOf(inn); if (i < 0 || k < 0 || out.sent || out.out || (!con && T.subs >= subMax(T))) continue; if (!con) used = true;
    const slot = out.slot, info = inn.src ? { ...matchInfo(inn.src, slot), fit: inn.fit } : { ...inn, slot, role: slot[0] }, p = mkPlayer(T, i, info); Object.assign(p, { cell: out.cell, id: out.id, x: out.x, z: out.z, h: out.h, hx: out.hx, hz: out.hz, sx: out.sx, sz: out.sz, on: floor(M.clock / 60) });
    T.players[i] = p; M.players[M.players.indexOf(out)] = p; M.all[out.id] = p; for (const s of M.seats) { if (s.active === out) s.active = p; if (s.next === out) s.next = null; } for (const q of [T.best === out && 'best', T.second === out && 'second', T.lastPasser === out && 'lastPasser']) if (q) T[q] = q === 'lastPasser' ? null : p; out.offAt = floor(M.clock / 60); T.off.push(out); T.bench.splice(k, 1); if (!con) T.subs++; M.stop += 14; Bus.emit('sub', { T, on: p, off: out, con }); }
  if (used && !atBreak()) T.wins++;
}
function autoSubs(T) {                                      // the computer freshens up after the hour, and chases the game if it is behind
  const m = M.clock / 60; if (M.mode !== 11 || M.half < 2 || m < 57 || !canSub(T) || T.subs + T.subQ.length >= (m < 68 ? 2 : m < 79 ? 4 : 9) || m < (T.nextSub || 0)) return; T.nextSub = m + rand(8, 13); const lose = M.score[T.id] < M.score[1 - T.id];
  for (let r = 0; r < 2; r++) { let best = null, bs = r ? 4 : 2.5; for (const p of T.players) { if (p.gk || p.out || p.sent || T.subQ.some((q) => q.out === p)) continue; for (const b of T.bench) { if (b.role === 'GK' || T.subQ.some((q) => q.inn === b)) continue; const now = b.src && p.info.src ? rateIn(p.info.src, p.role) : 70, nxt = b.src ? rateIn(b.src, p.role) : 68, s = (nxt - now) + (1 - p.fit) * 34 - 5 + (p.cards ? 3 : 0) + (lose && (b.role === 'ST' || b.role === 'W' || b.role === 'AM') ? 2.5 : 0); if (s > bs) { bs = s; best = [p, b]; } } } if (best && subLeft(T) > 0) T.subQ.push({ out: best[0], inn: best[1] }); }          // often two at once, because stoppages are limited
}

/* ---- Penalty shoot-out ---- */
function turnEnds(team) { const s = M.pso.side; for (const T of M.teams) T.dir = T.id === team ? s : -s; }              // both sides shoot at the same goal
function startShootout() {
  Bus.emit('whistle', { n: 3 }); M.pso = { k: [[], []], toss: chance(0.5) ? 0 : 1, first: 0, side: chance(0.5) ? 1 : -1, live: false,          // one toss picks the goal, a second one picks who chooses the order
     t: 0, done: false, win: -1 }; M.pso.first = chance(0.72) ? M.pso.toss : 1 - M.pso.toss; dropCharges(); M.added = 0; ball.owner = ball.held = null; M.pass = M.shot = null; M.state = 'dead'; M.stateT = 0; M.deadD = 2.6; M.pend = { type: 'penalty', team: M.pso.first, x: 0, z: 0 }; Bus.emit('pso', { start: true });
}
function psoStep(h) { const S = M.pso; if (!S.live) return; S.t += h; const sp = hypot(ball.vx, ball.vy, ball.vz), away = ball.vx * S.side < -0.4 && P.L / 2 - ball.x * S.side > 0.8 && S.t > 0.25; if (ball.held || S.t > 3.2 || away || S.t > 0.9 && sp < 1.2) psoResult(false); }          // there is no second bite in a shoot-out
function psoResult(ok) {
  const S = M.pso; if (!S.live) return; S.live = false; S.t = 0; const t = M.pend && M.sp ? M.sp.T.id : S.turn === undefined ? S.first : S.turn; S.k[t].push(ok ? 1 : 0); S.turn = 1 - t; const [a, b] = S.k, sum = (l) => l.reduce((x, y) => x + y, 0), A = sum(a), B = sum(b), ra = max(0, 5 - a.length), rb = max(0, 5 - b.length); let w = -1;
  if (a.length <= 5 && b.length <= 5) { if (A > B + rb) w = 0; else if (B > A + ra) w = 1; } else if (a.length === b.length && A !== B) w = A > B ? 0 : 1;
  M.state = 'dead'; M.stateT = 0; M.deadD = w >= 0 ? 3.4 : 1.9; M.pass = M.shot = null; ball.owner = null; if (w >= 0) { S.done = true; S.win = w; for (const p of M.teams[w].players) if (!p.out) p.act = { k: 'celebrate', t: 0, D: 6, style: 2, cx: p.x, cz: p.z }; } M.pend = { type: 'penalty', team: S.turn, x: 0, z: 0 }; Bus.emit('pso', { ok, team: t, win: w, first: a.length + b.length === 1 });
}
const winner = () => (M.score[0] > M.score[1] ? 0 : M.score[1] > M.score[0] ? 1 : M.pso ? M.pso.win : -1);

/* ---- The tick ---- */
function simStep(h) {
  M.t += h; M.stateT += h; const st = M.state; if (Scene.on) { Scene.sim(h); return; } if (st === 'cool' && M.stateT > 0.6) { coolEnd(); return; } if (st === 'half' || st === 'full' || st === 'et' || st === 'et2' || st === 'idle' || st === 'replay' || st === 'cool') return;
  if (st !== 'goal' && !M.pso) { M.clock += h * 90 / M.mins; M.possT += h; if (st === 'play') M.teams[M.poss].st.poss += h; }
  if (M.pass) M.pass.t += h; if (M.shot) { M.shot.t += h; if (M.shot.t > 3) M.shot = null; }
  M.icT -= h; if (M.icT <= 0) { M.icT = 0.08; computeIntercepts(); if (st === 'play') autoSwitch(); }
  for (const s of M.seats) { const c = s.ctl.charge; if (c) { c.t += h; if (c.t > 1.25) ctlUp(s, c.type); } }
  for (const T of M.teams) { T.press2 = M.poss !== T.id && T.seats.some((s) => s.ctl.press2); T.rush = T.seats.some((s) => s.ctl.rush); if (st === 'play' || st === 'dead') { T.tT -= h; if (T.tT <= 0) { T.tT = 0.19 + rnd() * 0.03; teamThink(T); } } }
  if (st === 'set') setStep(h); else if (st === 'goal') celebrateStep(h);
  for (const p of M.players) {
    if (p.out) continue; p.noTouch -= h; p.stealT -= h; p.tackT -= h; p.runCd -= h;
    if (st === 'play' && M.pso) { if (p.gk && p.T.dir === -M.pso.side) { if (!p.act) gkThink(p, h); } else if (!p.act) { p.mx = p.mz = 0; faceBall(p); } }
    else if (st === 'play') {
      const free = !p.act || (p.act.k === 'kick' && !p.act.done && ball.owner !== p);
      if (isUser(p) && !p.gk || isUser(p) && ball.held === p) { if (free) userMove(p); }
      else if (p.gk) { if (free) gkThink(p, h); else if (ball.held === p) p.holdT += h; }
      else if (free) {
        p.think -= h; if (p.think <= 0) { p.think = 0.1 + rnd() * 0.05; playerThink(p); if (!p.T.user || M.demo) cpuFirstTime(p); }
        if (ball.owner === p) { p.dec -= h; if (p.dec <= 0) { p.dec = 0.1 + rnd() * 0.08; carrierThink(p); } } if (!p.act || p.act.k === 'kick') movePlayer(p, h);
      }
      tryHeader(p);
    } else if (st === 'dead') { if (!p.act) { p.face = null; go(p, p.hx, p.hz, dist2(p.x, p.z, p.hx, p.hz) > 12 ? 4.2 : 1.7, 1.2); if (hypot(p.vx, p.vz) < 2) faceBall(p); } }
    updateAct(p, h); integrate(p, h);
  }
  separate(); officials(h);
  if (ball.held) { const p = ball.held; ball.x = p.x + fx(p) * 0.34; ball.z = p.z + fz(p) * 0.34; ball.y = p.y + (M.sp && M.sp.type === 'throwin' ? 2.05 : p.act && p.act.k === 'dive' ? max(0.2, _gp.hy || 0.3) : 1.12); ball.vx = p.vx; ball.vz = p.vz; ball.vy = 0; }
  else { if (ball.owner) dribble(ball.owner, h); if (st !== 'set') { stepBall(h); const bx = P.L / 2 + 6.2, bz = P.W / 2 + 5.2; if (abs(ball.x) > bx && !ball.inGoal) { ball.x = sign(ball.x) * bx; ball.vx *= -0.35; ball.vz *= 0.7; } if (abs(ball.z) > bz) { ball.z = sign(ball.z) * bz; ball.vz *= -0.35; ball.vx *= 0.7; } } }
  if (st === 'play' && M.pso) psoStep(h);
  if (st === 'play' && M.state === 'play') {
    if (!M.pso) checkTouches();
    if (!ball.held) {
      const L2 = P.L / 2 + BR, W2 = P.W / 2 + BR;
      if (M.pso && (abs(ball.x) > L2 || abs(ball.z) > W2)) { if (abs(ball.x) > L2 && abs(ball.z) < P.gw / 2 && ball.y < P.gh) psoResult(true); else { Bus.emit('miss', { near: abs(ball.z) < P.gw / 2 + 1.2 && ball.y < 3.6 }); psoResult(false); } }
      else if (abs(ball.x) > L2) { const s = sign(ball.x), G = M.teams.find((t) => t.dir === -s); if (abs(ball.z) < P.gw / 2 && ball.y < P.gh) goalScored(s); else { const cn = ball.lastTeam === G.id, near = M.shot && abs(ball.z) < P.gw / 2 + 3; if (near) Bus.emit('miss', { near: abs(ball.z) < P.gw / 2 + 1.2 && ball.y < 3.6 }); award(cn ? 'corner' : 'goalkick', cn ? 1 - G.id : G.id, ball.x, ball.z, 1.25, cn ? 'CORNER' : 'GOAL KICK'); } }
      else if (abs(ball.z) > W2) award('throwin', 1 - ball.lastTeam, ball.x, ball.z, 0.9, 'THROW-IN');
      if (!ball.owner && hypot(ball.vx, ball.vz) < 0.3) { ball.still += h; if (ball.still > 5) { ball.still = 0; const b = [M.teams[0].best, M.teams[1].best].filter(Boolean).sort((a, c) => a.ic - c.ic)[0]; if (b) { b.act = null; b.noTouch = 0; b.task = 'ball'; } } } else ball.still = 0;
    }
  } else if (st === 'dead') { if (M.heat && !M.pso && M.pend && M.pend.type !== 'penalty' && M.stateT > 0.9 && M.half < 3 && M.cooled < M.half && M.clock > (M.half === 1 ? 28 : 73) * 60 && M.clock < (HALF_LIM[M.half] - 5) * 60) { M.cooled = M.half; M.state = 'cool'; M.stateT = 0; M.stop += 75; Bus.emit('cooling', {}); return; } if (M.stateT > M.deadD) { if (M.pso && M.pso.done) { M.state = 'full'; M.stateT = 0; Bus.emit('fulltime', {}); return; } Bus.emit('cut', {}); if (M.pso) turnEnds(M.pend.team); setupSet(M.pend); } }
  const bu = abs(ball.x), tg = st === 'goal' ? 1 : sat((bu - P.L * 0.22) / (P.L * 0.27)) * 0.62 + (M.shot ? 0.3 : 0); M.excite = damp(M.excite, tg, tg > M.excite ? 3 : 0.7, h);
  if (M.pso) return; const lim = HALF_LIM[M.half] * 60; if (!M.added && M.clock > lim - 60) { M.added = clamp(Math.ceil(M.stop / 60), 1, 6); Bus.emit('added', { n: M.added }); }
  if (M.added && M.clock > lim + M.added * 60 && st !== 'goal' && st !== 'set' && !(M.pend && M.pend.type === 'penalty') && (st === 'dead' || bu < P.L / 2 - 22 * P.k || M.clock > lim + M.added * 60 + 55)) endHalf();
}
/* What the final whistle of a period means: half time, extra time, a shoot-out, or the end. */
function endHalf() {
  const level = M.score[0] === M.score[1]; if (M.knock && level && (M.half === 4 || M.half === 2 && M.knock !== 'et')) return startShootout();
  const st = M.half === 1 ? 'half' : M.half === 3 ? 'et2' : M.half === 2 && M.knock && level ? 'et' : 'full'; M.state = st; M.stateT = 0; ball.owner = ball.held = null; M.pass = null; M.shot = null; M.pend = null; M.sp = null; dropCharges(); Bus.emit('whistle', { n: st === 'full' ? 3 : 2 }); Bus.emit({ half: 'halftime', full: 'fulltime', et: 'extratime', et2: 'ethalf' }[st], {});
}
/* Sides change ends every time. A fresh toss decides who kicks off extra time. Legs recover most at half time. */
function nextHalf() {
  M.half++; M.clock = HALF_AT[M.half] * 60; M.added = 0; M.stop = 0; if (M.half === 3) M.first3 = chance(0.5) ? 0 : 1; for (const T of M.teams) { T.dir *= -1; T.line = T.front = undefined; for (const p of T.players) { p.fit = min(1, p.fit + (M.half === 2 ? 0.05 : M.half === 3 ? 0.04 : 0.01)); p.stam = p.fit; } }
  M.brk = true; setupKick(M.half === 2 ? 1 - M.first : M.half === 3 ? M.first3 : 1 - M.first3);
}
const secondHalf = nextHalf;
function setupKick(team) { for (const T of M.teams) runSubs(T); setupSet({ type: 'kickoff', team, x: 0, z: 0 }); }
/* Back from a drinks break: a little energy regained, then play restarts with whatever had been given. */
function coolEnd() { for (const p of M.players) { p.fit = min(1, p.fit + 0.03); p.stam = p.fit; } setupSet(M.pend || { type: 'kickoff', team: 0, x: 0, z: 0 }); Bus.emit('coolend'); }
function afterGoal() { setupSet({ type: 'kickoff', team: 1 - M.lastGoal.team, x: 0, z: 0 }); }
/* ============================================================
   9b. SCENES: what everybody does when the ball is not in play
   Half time, full time, extra-time and drinks breaks, the toss, and the walk back out.
   Players walk, talk, celebrate or sit down on real captured motion while the camera cuts between staged shots.
   ============================================================ */
const TUN = { w: 2.3, h: 2.7, z0: () => -(P.W / 2 + 4.6), z1: -43, z2: -54 };          // the players' tunnel, opposite the main camera
/* Seconds of each captured move. Loops go on until the shot changes. */
const CD = { joy: 5.4, upset: 5.3, despair: 6.4, drink: 3.55, wave: 4.5, shake: 2.45, shakeb: 2.45, five: 1.9, pat: 3.7, hold: 4.0, talk: 1.86, clap: 0, cover: 0, sit: 0, kneel: 0, wait: 0, down1: 0 };
const Scene = {
  on: false, kind: '', shots: [], i: 0, t: 0, end: null, amb: false, cheer: 0, cast: new Set(), hero: null, cap: null, live: false,

  /* ---- One tick of everybody's behaviour ---- */
  sim(h) {
    this.t += h; for (const p of M.all) {
      if (p.out || p.gone) continue; const f = p.fit, a = p.act; p.mx = p.mz = 0; p.face = null;
      if (a && a.k === 'clip') { a.t += h; if (a.D && a.t >= a.D) this.done(p); else if (a.still) { p.vx = p.vz = 0; continue; } } else if (a) updateAct(p, h);
      const s = p.sc; if (s && !(p.act && p.act.k !== 'clip' && p.act.k !== 'celebrate')) this.walk(p, s, h); integrate(p, h); if (p.fit !== undefined) { p.fit = f; p.stam = min(1, p.stam + h * 0.05); }
    }
    this.space(); if (ball.held) { const p = ball.held; ball.x = p.x + fx(p) * 0.34; ball.z = p.z + fz(p) * 0.34; ball.y = 1.1; ball.vx = ball.vy = ball.vz = 0; } else stepBall(h);
  },
  walk(p, s, h) {
    if (s.w > 0) { s.w -= h; return; } const q = s.path && s.path[0]; if (!q) { if (s.face !== undefined) p.face = s.face; if (s.then && !p.act) { const f = s.then; s.then = null; f(p); } return; }
    const last = s.path.length === 1, d = go(p, q[0], q[1], s.v, last && !s.exit ? 0.3 : 0.9); if (!last || s.exit) { const m = hypot(p.mx, p.mz); if (m > 0.01) { p.mx *= s.v / m; p.mz *= s.v / m; } } this.round(p); if (d < (last && !s.exit ? 0.35 : 1.1)) { s.path.shift(); if (!s.path.length && s.exit) { p.gone = true; p.vx = p.vz = 0; } }
  },
  /* Step round anyone standing, or walking slower, in the way. Without this a walker would push against his back and march on the spot. */
  round(p) {
    const m = hypot(p.mx, p.mz); if (m < 0.2) return; const ux = p.mx / m, uz = p.mz / m; let n = 1.75, g = 0; for (const q of M.all) {
      if (q === p || q.out || q.gone) continue; const st = q.an && q.act && q.act.still, dx = q.x + (st ? q.an.ox : 0) - p.x, dz = q.z + (st ? q.an.oz : 0) - p.z, f = dx * ux + dz * uz, l = dz * ux - dx * uz; if (f <= 0 || f > n || abs(l) > 0.8 || q.vx * ux + q.vz * uz > m - 0.25) continue; n = f; g = l > 0.02 || l > -0.02 && p.id < q.id ? -1 : 1;
    } if (!g) return; const k = min(1.6, (1.9 - n) * 1.5) * m * g, x = p.mx - uz * k, z = p.mz + ux * k, r = m / hypot(x, z); p.mx = x * r; p.mz = z * r;
  },
  /* A finished move hands the body's real position back to the player, so nobody slides or jumps. */
  done(p) { const a = p.act, n = p.an; p.act = null; if (n) { p.x += n.ox; p.z += n.oz; n.ox = n.oz = 0; n.soft = 0.4; } p.vx = p.vz = 0; if (a.v) { p.vx = sin(p.h) * a.v; p.vz = cos(p.h) * a.v; } if (a.next) a.next(p); },
  space() {                                                  // gentle spacing, ignoring people who are meant to touch
    const a = M.all; for (let i = 0; i < a.length; i++) { const p = a[i]; if (p.out || p.gone || p.act && p.act.still) continue; for (let j = 0; j < a.length; j++) { const q = a[j]; if (q === p || q.out || q.gone) continue; const qx = q.x + (q.an && q.act && q.act.still ? q.an.ox : 0), qz = q.z + (q.an && q.act && q.act.still ? q.an.oz : 0), dx = p.x - qx, dz = p.z - qz; if (dx > 0.8 || dx < -0.8 || dz > 0.8 || dz < -0.8) continue; const d = hypot(dx, dz); if (d < 0.78 && d > 1e-3) { const k = (0.78 - d) * 0.35; p.x += dx / d * k; p.z += dz / d * k; } } }
  },

  /* ---- Directing helpers ---- */
  play(p, c, o = {}) { p.act = { k: 'clip', c, t: o.t || 0, D: o.D || CD[c], still: !o.mask, mir: !!o.mir, look: 0, ...o }; return p.act; },
  at(p, x, z, h) { Object.assign(p, { x, z, h, y: 0, vx: 0, vz: 0, vy: 0, mx: 0, mz: 0, act: null, q: null, face: null, sc: null, gait: null, mood: 0, gone: false, free: true, an: null }); this.cast.add(p); return p; },
  pair(p, q, c, x, z, h, t = 0) { for (const [m, s] of [[p, 'A'], [q, 'B']]) { this.at(m, x, z, h); this.play(m, c + s, { D: CD[c], t }); } },
  go(p, path, v, o = {}) { p.sc = { path: path.map((q) => q.slice()), v, w: o.w || 0, exit: !!o.exit, face: o.face, then: o.then }; p.free = true; if (o.sad) { p.gait = 'walkD'; p.mood = -1; } return p; },
  leave(p, v, w, sad) { const l = ((p.id * 7) % 5 - 2) * 0.62, z0 = TUN.z0(), p0 = p.z > z0 + 7 ? [[l * 2.2 + clamp(p.x * 0.06, -2, 2), z0 + 5], [l, z0 - 0.4]] : p.z > z0 ? [[l, z0 - 0.4]] : []; this.go(p, [...p0, [l, TUN.z1 - 2], [l * 0.8, TUN.z2]], v, { w, exit: true, sad }); },
  outf: (T) => T.players.filter((p) => !p.gk && !p.out && !p.sent), all: (T) => T.players.filter((p) => !p.out && !p.sent),
  /* Everyone who is not in the shot goes behind it, at a natural distance, doing something that fits the mood. */
  behind(x, z, a, list, o = {}) {
    const s = sin(a), c = cos(a); list.filter((p) => !this.cast.has(p)).forEach((p, i) => { const d = (o.from || 7) + i * (o.step || 2.1) + (p.id % 3) * 0.7, side = ((i * 0.618 + 0.21) % 1 - 0.5) * (d * 0.62 + (o.side || 3)), px = clamp(x - s * d + c * side, -P.L / 2 + 1, P.L / 2 - 1), pz = clamp(z - c * d - s * side, -P.W / 2 + 1, P.W / 2 + 1), sad = o.mood === undefined ? this.moodOf(p) : o.mood; this.at(p, px, pz, rnd() * TAU); this.cast.delete(p); this.idle(p, sad, i, o); });
  },
  moodOf(p) { return this.win < 0 || p.team > 1 ? 0 : p.team === this.win ? 1 : -1; },
  idle(p, mood, i, o = {}) {                                 // small lives in the background
    const r = (p.id * 0.377 + i * 0.29) % 1, to = (d, v, e = {}) => { const b = o.dir === undefined ? rnd() * TAU : o.dir + rand(-0.35, 0.35); this.go(p, [[clamp(p.x + sin(b) * d, -P.L / 2, P.L / 2), clamp(p.z + cos(b) * d, -P.W / 2, P.W / 2)]], v, e); p.h = b; p.vx = sin(b) * v; p.vz = cos(b) * v; };
    p.mood = mood; if (o.walk) { to(30, mood < 0 ? 0.9 : rand(1.15, 1.45), { sad: mood < 0 }); return; }
    if (mood > 0) { if (r < 0.42) p.act = { k: 'celebrate', t: rnd() * 2, D: 60, style: 2, cx: p.x, cz: p.z }; else if (r < 0.7) this.play(p, 'clap', { t: rnd() * 4 }); else if (r < 0.85) this.play(p, 'joy', { t: rnd() * 2, next: (q) => this.play(q, 'clap', { t: rnd() * 4 }) }); else to(20, 1.5); }
    else if (mood < 0) { if (r < 0.24) this.play(p, 'sit', { t: rnd() * 15 }); else if (r < 0.42) this.play(p, 'cover', { t: rnd() * 8 }); else if (r < 0.55) this.play(p, 'despair', { t: rnd() * 2, next: (q) => { q.mood = -1; } }); else if (r < 0.8) to(24, 0.88, { sad: true }); }
    else if (r < 0.45) to(22, rand(1.1, 1.4)); else if (r < 0.62) this.play(p, 'wait', { t: rnd() * 9 });
  },
  tidy() { for (const p of M.all) { Object.assign(p, { sc: null, gait: null, mood: 0, gone: false, free: false }); if (p.act && (p.act.k === 'clip' || p.act.k === 'celebrate')) p.act = null; } this.cast.clear(); this.cap = null; this.hero = null; ball.held = null; },

  /* ---- Running a sequence ---- */
  start(kind, end, short) { this.on = true; this.amb = false; this.kind = kind; this.end = end || null; this.i = -1; this.cheer = 0; this.win = kind === 'full' ? winner() : -1; this.hero = null; for (const p of M.players) { p.q = null; p.off = false; } this.shots = this[kind](); if (short) this.shots = this.shots.filter((q) => q.live); this.next(); },
  next() { this.i++; this.t = 0; const s = this.shots[this.i]; if (!s) { this.finish(); return; } this.shot = s; this.cap = null; this.live = !!s.live; if (!s.live) { this.cast.clear(); ball.held = null; } if (s.stage) s.stage(); if (s.cap) this.cap = s.cap(); Bus.emit('shot', { k: s.k, kind: this.kind, hero: this.hero, live: s.live }); },
  tick() { if (this.on && !this.amb && this.shot && this.t > this.shot.D) this.next(); },
  finish() { const e = this.end; this.end = null; this.shot = null; this.cap = null; if (e) e(); },
  stop() { this.on = false; this.amb = false; this.shot = null; this.end = null; this.tidy(); },
  /* Behind the statistics: the same evening carries on. */
  ambient(kind, fresh) {
    this.on = true; this.amb = true; this.live = false; this.kind = kind; this.t = 0; this.cap = null; if (fresh) { this.win = kind === 'full' ? winner() : -1; this.cast.clear(); for (const p of M.all) { const a = this.at(p, rand(-24, 24) * P.k, rand(-P.W * 0.35, P.W * 0.3), rnd() * TAU); if (kind === 'half') this.leave(a, rand(1.2, 1.5), rnd() * 3); else this.idle(a, this.moodOf(a), a.id); } this.cast.clear(); }
    else for (const p of M.all) { if (p.out || p.gone) continue; if (kind === 'half') { if (!p.sc || !p.sc.exit) this.leave(p, rand(1.2, 1.5), rnd() * 2.5); } }
    this.shot = { k: 'amb', D: 1e9, cam: (t) => (kind === 'half' ? [sin(t * 0.05) * 16, 7.5, P.W / 2 + 4, sin(t * 0.05) * 5, 1.5, -10, 40, 0, -8] : [sin(t * 0.045 + 0.7) * 21, 4.2 + sin(t * 0.07) * 1.2, cos(t * 0.045 + 0.7) * 21, 0, 1.4, 0, 40, 0, 0]) };
  },
  /* Camera on a circle around something: a = direction from the subject towards the camera. */
  orb: (x, z, a, r, y, ly, fov, f = 0) => [x + sin(a) * r, y, z + cos(a) * r, x, ly, z, fov, x - sin(a) * f, z - cos(a) * f],
  cap3: (p, h, s, crest) => ({ p, h, s, crest }),
  score() { const [H, A] = M.teams, g = (i) => M.goals.filter((e) => e.team === i).map((e) => `${e.by ? e.by.name : ''} ${e.min}'`).join(', '), l = [g(0), g(1)].filter(Boolean).join('  \u00b7  '); return [`${H.club.name} ${M.score[0]}-${M.score[1]} ${A.club.name}`, l]; },
  /* Who gets the interview. Goals first, then assists, saves and clean sheets. */
  best() {
    let b = null, bs = -9; const w = winner(); for (const T of M.teams) for (const p of [...T.players, ...T.off]) { if (p.sent) continue; const g = p.goals || 0, a = M.goals.filter((q) => q.assist === p).length, cs = M.score[1 - T.id] === 0, s = g * 2.2 + a * 1.3 + (p.gk ? T.st.saves * 0.34 + (cs ? 1.1 : 0) : (p.role === 'CB' || p.role === 'FB' || p.role === 'DM') && cs ? 0.9 : 0) + (T.id === w ? 1 : 0) - p.cards * 0.5 + ((p.info.cid || p.id) * 0.7548 % 1) * 0.6; if (s > bs) { bs = s; b = p; } }
    return b;
  },
  captain: (T) => { const c = captainOf(T); return c.gk ? Scene.outf(T)[0] || c : c; },

  /* ---- Half time ---- */
  half() {
    const me = M.seats.length ? M.seats[0].team : M.mgr !== undefined && M.mgr >= 0 ? M.mgr : M.score[1] > M.score[0] ? 1 : 0, T = M.teams[me], O = other(T);
    return [
      { k: 'htwhistle', D: 2.1, live: true, stage: () => { for (const p of M.all) this.leave(p, rand(1.15, 1.45), rand(0.3, 2.2)); }, cap: () => this.cap3('HALF TIME', ...this.score()) },
      { k: 'htwalk', D: 3.7, stage: () => {
        const g = M.goals.filter((e) => e.team === T.id && e.by && !e.og).map((e) => e.by).find((p) => T.players.includes(p) && !p.gk) || this.captain(T), q = this.outf(O)[(g.i * 3) % max(1, this.outf(O).length)] || O.players[0]; this.pair(g, q, 'talk', 1.5, -3, PI, 0); for (const p of [g, q]) p.act.next = (m) => { m.act = null; this.leave(m, 1.05, 0); m.vx = 0; m.vz = -1; }; for (const p of [g, q]) p.act.v = 0.95;
        this.behind(1.5, -3, PI, [...this.all(T), ...this.all(O), M.ref], { from: 3.6, step: 1.5, side: 5, dir: PI, walk: true, mood: 0 });
      }, cam: (t) => [2.4 - t * 0.1, 1.42, -8.4 - t * 0.96, 1.45, 1.36, -3.6 - t * 0.92, 34, 1.5, -3.6 - t * 0.92] },
      { k: 'httunnel', D: 3.6, dof: 0.5, stage: () => {
        const z0 = TUN.z0(), l = [...this.outf(T), ...this.outf(O), M.ref].sort((a, b) => (a.id * 7) % 11 - (b.id * 7) % 11); l.forEach((p, i) => { this.at(p, ((i % 3) - 1) * 0.95 + rand(-0.15, 0.15), z0 + 7.5 - i * 1.25 + (i > 9 ? 18 + i : 0), PI); p.vz = -1.25; this.leave(p, rand(1.2, 1.38), 0); }); for (const p of M.all) if (!l.includes(p)) this.at(p, 30, 20, 0);
      }, cam: (t) => { const z0 = TUN.z0(); return [5.2 - t * 0.35, 1.95 + t * 0.05, z0 + 13.4 - t * 0.5, 0.1, 1.75, z0 - 3, 38, 0.6, z0 + 3]; } },
    ];
  },
  /* ---- Coming back out ---- */
  resume() {
    return [{ k: 'back', D: 2.9, dof: 0.6, stage: () => {
      const z0 = TUN.z0(), run = (T, sx) => this.all(T).forEach((p, i) => { this.at(p, sx * (0.62 + rand(-0.12, 0.12)), z0 + 1.6 - i * 1.55, 0); this.go(p, [[sx * (1.2 + i * 0.05), z0 + 5], [sx * (6 + i * 1.6), z0 + 26]], rand(2.6, 3.0)); p.vz = 2.7; }); run(M.teams[0], -1); run(M.teams[1], 1); this.at(M.ref, 0, z0 + 3.6, 0); this.go(M.ref, [[0.4, z0 + 30]], 2.5); M.ref.vz = 2.5; ball.held = M.ref; for (const l of M.lines) this.at(l, 40, 0, 0);
    }, cap: () => this.cap3(M.state === 'half' ? 'SECOND HALF' : 'EXTRA TIME', ...this.score()), cam: (t) => { const z0 = TUN.z0(); return [-3.6 + t * 0.35, 1.25, z0 + 15.6 + t * 0.5, 0.2, 1.35, z0 + 0.5, 36, 0, z0 + 5]; } }];
  },

  /* ---- Full time ---- */
  full() {
    const w = this.win, W = M.teams[w < 0 ? 0 : w], L = other(W), star = this.best(), S = [];
    S.push({ k: 'ftwhistle', D: 2.3, live: true, stage: () => {
      this.cheer = w < 0 ? 0.25 : 0.8; const run = w >= 0 ? this.outf(W).sort((a, b) => dist2(a.x, a.z, ball.x, ball.z) - dist2(b.x, b.z, ball.x, ball.z))[0] : null;
      for (const p of M.players) { if (p.out) continue; const m = this.moodOf(p), r = (p.id * 0.618) % 1; p.mood = m; if (p.act && p.act.k !== 'celebrate') continue; if (m > 0) { if (p === run || p.gk) this.play(p, 'joy', { t: 0.35 }); else if (r < 0.6 && run) this.go(p, [[run.x + sin(p.id * 2.4) * 1.6, run.z + cos(p.id * 2.4) * 1.6]], 6, { then: (q) => { q.act = { k: 'celebrate', t: 0, D: 20, style: 2, cx: q.x, cz: q.z }; } }); else p.act = { k: 'celebrate', t: rnd(), D: 20, style: 2, cx: p.x, cz: p.z }; } else if (m < 0) { this.go(p, [[p.x + p.vx * 0.8, p.z + p.vz * 0.8]], 1.2, { sad: true, then: r < 0.3 ? (q) => this.play(q, 'cover') : r < 0.6 ? (q) => this.play(q, 'upset', { t: 0.3 }) : null }); } else this.go(p, [[p.x + p.vx * 0.9, p.z + p.vz * 0.9]], 1.4); }
    }, cap: () => this.cap3(M.pso ? 'AFTER PENALTIES' : isET() ? 'AFTER EXTRA TIME' : 'FULL TIME', ...this.score()) });
    if (star) S.push({ k: 'fthero', D: 4.2, stage: () => {
      const T = star.T, on = T.players.includes(star) ? star : null, p = on || this.captain(T), x = 6, z = 5, a = 0.3; this.hero = star; this.at(p, x, z, 0.18); this.play(p, w < 0 || T.id !== w ? 'clap' : 'joy', { t: w < 0 || T.id !== w ? 0.4 : 0.1 });
      const mates = this.outf(T).filter((q) => q !== p).slice(0, 3); if (w >= 0 && T.id === w) mates.forEach((q, i) => { const s = i % 2 ? 1 : -1, b = PI * 0.88 * s + i * 0.12; this.at(q, x + sin(b) * (7 + i * 2.2), z + cos(b) * (7 + i * 2.2), b + PI); this.go(q, [[x + sin(b) * (1.0 + i * 0.12), z + cos(b) * (1.0 + i * 0.12)]], 4.4, { then: (m) => { m.act = { k: 'celebrate', t: 0.2, D: 20, style: 2, cx: m.x, cz: m.z }; } }); q.vx = -sin(b) * 4; q.vz = -cos(b) * 4; });
      this.behind(x, z, a, [...this.all(W), ...this.all(L), M.ref], { from: 8.5, step: 1.7, side: 7 });
    }, cap: () => { const n = star.goals || 0, as = M.goals.filter((q) => q.assist === star).length, bits = [n ? `${n} goal${n > 1 ? 's' : ''}` : '', as ? `${as} assist${as > 1 ? 's' : ''}` : '', !n && !as && star.gk ? `${star.T.st.saves} saves` : '', star.T.club.name].filter(Boolean); return this.cap3('MAN OF THE MATCH', `${star.info.first}. ${star.name}`, bits.join('  \u00b7  '), star.T.club); },
      cam: (t) => this.orb(6.05, 5, 0.42 - t * 0.07, 4.7 - t * 0.2, 1.18 + t * 0.03, 1.22, 36, 0) });
    if (w >= 0) S.push({ k: 'ftsad', D: 3.8, stage: () => {
      const l = this.outf(L), x = -14, z = 2, a = -0.5; const n = l.length; if (n > 0) { this.at(l[0], x, z, a + 0.42); this.play(l[0], 'sit', { t: 1 }); } if (n > 2) this.pair(l[1], l[2], 'pat', x + 1.75, z - 2.5, a + 0.5, 0.35); if (n > 3) { this.at(l[3], x - 2.3, z - 3.4, a + 1.3); this.go(l[3], [[x + 10, z - 5.5]], 0.9, { sad: true }); l[3].vx = 0.7; }
      this.behind(x, z, a, [...l, ...this.outf(W), M.ref], { from: 9, step: 2, side: 8 });
    }, cam: (t) => this.orb(-13.6 + t * 0.1, 1.5, -0.62 + t * 0.055, 4.6, 0.95 + t * 0.05, 0.82, 38, 0.4) });
    S.push({ k: 'fthands', D: w < 0 ? 3.0 : 2.45, stage: () => {
      const A = this.outf(M.teams[0]), B = this.outf(M.teams[1]), x = 0, z = 10, a = 0.5; if (A[0] && B[0]) this.pair(this.captain(M.teams[0]), this.captain(M.teams[1]), 'shake', x, z, a, 0); const A2 = A.filter((p) => !this.cast.has(p)), B2 = B.filter((p) => !this.cast.has(p)); if (A2[0] && B2[0]) this.pair(A2[0], B2[0], 'hold', x - 2.4, z - 3.2, a - 0.4, 0.3); if (A2[1] && B2[1]) this.pair(B2[1], A2[1], 'shakeb', x + 3, z - 4.4, a + 0.8, 0); this.at(M.ref, x + 1.35, z - 1.5, a + 0.35); this.behind(x, z, a, [...A, ...B], { from: 8, step: 2, side: 7 });
    }, cam: (t) => this.orb(0, 10, 0.5 + 0.16 - t * 0.07, 3.9, 1.42, 1.2, 36, 0) });
    S.push({ k: 'ftfans', D: 4.0, dof: 0.3, stage: () => {
      const l = (w < 0 ? [...this.outf(M.teams[0]).slice(0, 7)] : this.outf(W)).slice(0, 8), z = P.W / 2 - 4; l.forEach((p, i) => { this.at(p, (i - (l.length - 1) / 2) * 1.35 + rand(-0.15, 0.15), z + (i % 2) * 0.8 + rand(-0.2, 0.2), rand(-0.2, 0.2)); if (i % 4 === 2) this.play(p, 'wave', { t: 0.4, next: (q) => this.play(q, 'clap') }); else if (i % 4 === 1 && w >= 0) p.act = { k: 'celebrate', t: rnd() * 2, D: 60, style: 2, cx: p.x, cz: p.z }; else this.play(p, 'clap', { t: rnd() * 4 }); });
      for (const p of M.all) if (!this.cast.has(p)) { this.at(p, rand(-30, 30), -12 - rnd() * 14, 0); this.idle(p, this.moodOf(p), p.id); }
    }, cam: (t) => { const z = P.W / 2 - 4; return [-3.2 + t * 0.55, 1.15 + t * 0.06, z - 6.4, -0.6 + t * 0.35, 2.15, z + 6, 44, 0, z + 0.4]; } });
    return S;
  },

  /* ---- Breaks on the pitch: before extra time, between its halves, and for a drink on a warm night ---- */
  huddle(k, D, title, sub) {
    const me = M.seats.length ? M.seats[0].team : 0, T = M.teams[me], z = -P.W / 2 + 7, x = -9;
    return { k, D, stage: () => { const l = this.outf(T); const spots = [[0, 0, 0.35, 'drink', 0.1], [1.5, -0.9, -0.3, 'wait', 5], [-1.5, -0.7, 0.8, 'drink', 0.9], [0.5, -2.3, 0.1, 'wait', 1], [-2.7, 0.5, 1.0, 'sit', 4], [2.6, -2.4, -0.7, 'drink', 0.5]]; l.slice(0, 6).forEach((p, i) => { const s = spots[i]; this.at(p, x + s[0], z + s[1], s[2]); this.play(p, s[3], { t: s[4], next: s[3] === 'drink' ? (q) => this.play(q, 'wait', { t: 6 }) : null }); }); this.behind(x, z, 0.25, [...l, ...this.outf(other(T)), M.ref], { from: 8, step: 2, side: 9, mood: 0 }); }, cap: () => this.cap3(title, ...(sub ? [this.score()[0], sub] : this.score())), cam: (t) => this.orb(x + 0.1, z - 0.3, 0.52 - t * 0.075, 5.2 - t * 0.12, 1.45, 1.05, 38, 0.3) };
  },
  et() { return [{ k: 'etwhistle', D: 1.8, live: true, stage: () => { for (const p of M.players) this.go(p, [[p.x + p.vx * 0.9, p.z + p.vz * 0.9]], 1.3); }, cap: () => this.cap3('LEVEL AFTER NINETY MINUTES', ...this.score()) }, this.huddle('etbreak', 4.4, 'EXTRA TIME', 'Two periods of 15 minutes. If it is still level, penalties.')]; },
  et2() { return [{ k: 'et2', D: 2.0, stage: () => { const T = M.teams[M.seats.length ? M.seats[0].team : 0], l = this.outf(T), x = 4, z = -2; if (l.length > 1) { this.pair(l[0], l[1], 'five', x, z, 0.35, 0); } this.behind(x, z, 0.5, [...l, ...this.outf(other(T)), M.ref], { from: 6, step: 1.9, side: 8, walk: true, mood: 0 }); }, cap: () => this.cap3('CHANGING ENDS', ...this.score()), cam: (t) => this.orb(4, -2, 0.85 - t * 0.05, 4.8, 1.45, 1.25, 38, 0) }]; },
  cool() { return [this.huddle('cool', 4.4, 'COOLING BREAK', 'A warm night. The referee allows a drink.')]; },
  toss() {
    const S = M.pso; return [{ k: 'psowhistle', D: 1.7, live: true, stage: () => { for (const p of M.players) this.go(p, [[p.x + p.vx * 0.9, p.z + p.vz * 0.9]], 1.3); }, cap: () => this.cap3('PENALTIES', ...this.score()) }, { k: 'toss', D: 3.4, stage: () => { const x = 0, z = 4, a = 0; this.pair(this.captain(M.teams[0]), this.captain(M.teams[1]), 'shake', x, z, a, 0); this.at(M.ref, x, z - 1.05, a); ball.held = null; this.behind(x, z, a, [...this.all(M.teams[0]), ...this.all(M.teams[1])], { from: 9, step: 1.1, side: 12, mood: 0 }); }, cap: () => { const W = M.teams[S.toss], F = M.teams[S.first]; return this.cap3('THE TOSS', `${W.club.name} win the toss`, S.first === S.toss ? 'They choose to go first' : `They let ${F.club.name} go first`, W.club); }, cam: (t) => this.orb(0, 4, 0.32 - t * 0.06, 4.1, 1.5, 1.22, 38, 0) }];
  },
};
/* ============================================================
   10. PLAYERS: real scanned-style characters, motion-captured animation
   Body: the CC0 footballer mesh, re-posed and skinned to 29 bones. Heads: 12 faces on one shared lattice.
   Motion: CMU motion capture retargeted offline. Every player is drawn from shared instanced geometry.
   ============================================================ */
const Assets = { ch: null, mo: null, heads: null };
const IS_FILE = location.protocol === 'file:';
async function fetchBin(name, onP) {
  if (IS_FILE) {                                             // double-clicked file: browsers block fetch, so packs also ship as scripts
    await new Promise((ok, no) => { const s = document.createElement('script'); s.src = `assets/offline/${name}.js`; s.onload = ok; s.onerror = () => no(new Error('Missing assets/offline/' + name + '.js')); document.head.append(s); }); const b = window.FL_PACK[name]; delete window.FL_PACK[name]; const r = atob(b), u = new Uint8Array(r.length); for (let i = 0; i < r.length; i++) u[i] = r.charCodeAt(i); return u.buffer;
  }
  /* The published site keeps files under names that change with their contents, so browsers can store them for good. Some are packed as well. */
  const map = window.FL_ASSETS, un = typeof DecompressionStream === 'function', url = map ? (un && map[name + '.z']) || map[name] : `assets/${name}`; let err; for (let k = 0; k < 4; k++) {
    if (k) await new Promise((r) => setTimeout(r, [0, 600, 1800, 4000][k])); try {
      const early = window.FL_EARLY && window.FL_EARLY[name]; if (early) delete window.FL_EARLY[name]; const r = await (early || fetch(url)); if (!r.ok) { err = new Error(`${url} (${r.status})`); if (r.status === 404 && map) { toast('The game has been updated. Please reload the page.'); break; } if (r.status < 500 && r.status !== 429 && r.status !== 408) break; continue; }
      const n = +r.headers.get('content-length') || 0, enc = r.headers.get('content-encoding'), rd = r.body && r.body.getReader(); let o; if (rd) { const ch = []; let g = 0; for (;;) { const { done, value } = await rd.read(); if (done) break; ch.push(value); g += value.length; if (n && onP) onP(min(1, g / n)); } if (n && !enc && g < n) { err = new Error(`${url} stopped half way`); continue; } o = new Uint8Array(g); let q = 0; for (const c of ch) { o.set(c, q); q += c.length; } } else o = new Uint8Array(await r.arrayBuffer());
      return o[0] === 0x1f && o[1] === 0x8b ? await new Response(new Blob([o]).stream().pipeThrough(new DecompressionStream('gzip'))).arrayBuffer() : o.buffer;
    } catch (e) { err = e; }
  } throw err;
}
async function fileImage(name) { return URL.createObjectURL(new Blob([await fetchBin(name)], { type: 'image/webp' })); }
function openPack(buf) { const d = new DataView(buf), n = d.getUint32(4, true), m = JSON.parse(new TextDecoder().decode(new Uint8Array(buf, 8, n))); return { m, buf, base: 8 + n }; }
async function loadCharacters(onP) {
  if (Assets.ch) return; const [a, b] = await Promise.all([fetchBin('players.bin', onP), fetchBin('motion.bin')]); const P0 = openPack(a), Mo = openPack(b), T = { '<u2': Uint16Array, 'uint16': Uint16Array, 'int8': Int8Array, 'uint8': Uint8Array, 'int16': Int16Array };
  const get = (k) => { const e = P0.m.data[k]; const C = T[e.t]; return C ? new C(P0.buf, P0.base + e.o, e.n / C.BYTES_PER_ELEMENT) : new Uint8Array(P0.buf, P0.base + e.o, e.n); }; Assets.ch = { m: P0.m, get }; initRig(P0.m, Mo);
}

/* ---- Skeleton tables ---- */
const DG = PI / 180;
const NJ = 21, NB = 29, NQ = NJ * 4, ROW = 128, RIGS = 32, BONES = NB, SX = 96;
let REST = null, PARJ = null, MIDJ = null, SOLE = null, CLIP = {};
const J = { pel: 0, sp: 1, ch: 2, nk: 3, hd: 4, cL: 5, uL: 6, fL: 7, hL: 8, cR: 9, uR: 10, fR: 11, hR: 12, tL: 13, sL: 14, aL: 15, oL: 16, tR: 17, sR: 18, aR: 19, oR: 20 };
const MIRJ = [0, 1, 2, 3, 4, 9, 10, 11, 12, 5, 6, 7, 8, 17, 18, 19, 20, 13, 14, 15, 16];
function initRig(m, mo) {
  REST = new Float32Array(m.rest.flat()); PARJ = m.par; MIDJ = m.mid; SOLE = [...mo.m.sole.L, ...mo.m.sole.R].flatMap(([b, pts]) => pts.map((p) => [b, p[0] - REST[b * 3], p[1] - REST[b * 3 + 1], p[2] - REST[b * 3 + 2]]));
  for (const c of mo.m.clips) { const q = new Int16Array(mo.buf, mo.base + c.o, c.n * NQ), y = new Int16Array(mo.buf, mo.base + c.oy, c.n), Q = new Float32Array(c.n * NQ), Y = new Float32Array(c.n); for (let i = 0; i < Q.length; i++) Q[i] = q[i] / 32767; for (let i = 0; i < c.n; i++) Y[i] = y[i] / 10000; const X = c.g ? Float32Array.from(new Int16Array(mo.buf, mo.base + c.oy + c.n * 2, c.n * 2), (v) => v / 10000) : null; CLIP[c.name] = { ...c, Q, Y, X, dur: c.n / c.fps }; }          // X = the captured path over the ground
  /* Full sprint: the fastest captured run is about 5 m/s, so widen each joint's swing around its mean and lean in further. */
  const s = CLIP.sprint, n = s.n, X = { ...s, Q: new Float32Array(s.Q), Y: new Float32Array(s.Y), len: 4.55 }, k = new Float32Array(NJ).fill(1.06); k[J.tL] = k[J.tR] = 1.3; k[J.sL] = k[J.sR] = 1.16; k[J.uL] = k[J.uR] = 1.22; k[J.aL] = k[J.aR] = 1.1; const mean = new Float32Array(4), d = new Float32Array(4), e = new Float32Array(4);
  for (let j = 0; j < NJ; j++) { mean.fill(0); for (let i = 0; i < n; i++) for (let c = 0; c < 4; c++) mean[c] += s.Q[(i * NJ + j) * 4 + c]; qNorm(mean, 0); for (let i = 0; i < n; i++) { const o = (i * NJ + j) * 4; e[0] = -mean[0]; e[1] = -mean[1]; e[2] = -mean[2]; e[3] = mean[3]; qMul(d, 0, e, 0, s.Q, o); if (d[3] < 0) for (let c = 0; c < 4; c++) d[c] = -d[c]; const a = Math.acos(min(1, d[3])), sn = sin(a) || 1, b = a * k[j]; const f = sin(b) / sn; d[0] *= f; d[1] *= f; d[2] *= f; d[3] = cos(b); qMul(X.Q, o, mean, 0, d, 0); if (j === 0) { qAxis(e, 0, 1, 0, 0, 0.1); d.set(X.Q.subarray(o, o + 4)); qMul(X.Q, o, e, 0, d, 0); } } } CLIP.sprintX = X;
  const F = mkFK(); for (let i = 0; i < n; i++) { fk(X.Q.subarray(i * NQ, (i + 1) * NQ), F, 0); X.Y[i] = 0; const lo = lowest(F); X.Y[i] = -lo; } let mn = 0; for (let i = 0; i < n; i++) mn += (s.Y[i] - 0) / n; for (let i = 0; i < n; i++) X.Y[i] = max(X.Y[i], mn - 0.015 + 0.055 * abs(sin((i / n * 2 + 0.18) * PI)));
}

/* ---- Quaternion helpers on flat arrays (x, y, z, w) ---- */
function qMul(o, i, a, j, b, k) { const ax = a[j], ay = a[j + 1], az = a[j + 2], aw = a[j + 3], bx = b[k], by = b[k + 1], bz = b[k + 2], bw = b[k + 3]; o[i] = aw * bx + ax * bw + ay * bz - az * by; o[i + 1] = aw * by - ax * bz + ay * bw + az * bx; o[i + 2] = aw * bz + ax * by - ay * bx + az * bw; o[i + 3] = aw * bw - ax * bx - ay * by - az * bz; }
function qNorm(q, i) { const l = 1 / (hypot(q[i], q[i + 1], q[i + 2], q[i + 3]) || 1); q[i] *= l; q[i + 1] *= l; q[i + 2] *= l; q[i + 3] *= l; }
function qAxis(o, i, x, y, z, a) { const s = sin(a / 2); o[i] = x * s; o[i + 1] = y * s; o[i + 2] = z * s; o[i + 3] = cos(a / 2); }
function qEul(o, i, x, y, z) { const cx = cos(x / 2), sx = sin(x / 2), cy = cos(y / 2), sy = sin(y / 2), cz = cos(z / 2), sz = sin(z / 2); o[i] = sx * cy * cz - cx * sy * sz; o[i + 1] = cx * sy * cz + sx * cy * sz; o[i + 2] = cx * cy * sz + sx * sy * cz; o[i + 3] = cx * cy * cz - sx * sy * sz; }   // z * x * y order
/* Weighted accumulation of one clip sample. Mirrored playback swaps sides and reflects across the body's centre plane. */
const ACC = { q: new Float32Array(NQ), y: 0, w: 0 };
const accReset = () => { ACC.q.fill(0); ACC.y = 0; ACC.w = 0; };
function accClip(c, t, w, mir) {
  if (w <= 0.001) return; let f = t * c.fps; if (c.loop) { f %= c.n; if (f < 0) f += c.n; } else f = clamp(f, 0, c.n - 1.001); const i0 = floor(f), u = f - i0, i1 = c.loop ? (i0 + 1) % c.n : min(i0 + 1, c.n - 1), Q = c.Q, A = ACC.q, a = i0 * NQ, b = i1 * NQ;
  for (let j = 0; j < NJ; j++) { const s = (mir ? MIRJ[j] : j) * 4, o = j * 4, p = a + s, q = b + s, d = Q[p] * Q[q] + Q[p + 1] * Q[q + 1] + Q[p + 2] * Q[q + 2] + Q[p + 3] * Q[q + 3], v = d < 0 ? -u : u, k = 1 - u; let x = Q[p] * k + Q[q] * v, y = Q[p + 1] * k + Q[q + 1] * v, z = Q[p + 2] * k + Q[q + 2] * v; const e = Q[p + 3] * k + Q[q + 3] * v; if (mir) { y = -y; z = -z; } const g = A[o] * x + A[o + 1] * y + A[o + 2] * z + A[o + 3] * e < 0 ? -w : w; A[o] += x * g; A[o + 1] += y * g; A[o + 2] += z * g; A[o + 3] += e * g; }
  ACC.y += (c.Y[i0] * (1 - u) + c.Y[i1] * u) * w; ACC.w += w;
}
function accEnd(P0) { for (let o = 0; o < NQ; o += 4) { qNorm(ACC.q, o); } P0.q.set(ACC.q); P0.y = ACC.y / (ACC.w || 1); }
function mixPose(D0, S0, w, mask) { if (w <= 0) return; const D = D0.q, S = S0.q; for (let j = 0; j < NJ; j++) { const k = mask ? w * mask[j] : w; if (k <= 0) continue; const o = j * 4, d = D[o] * S[o] + D[o + 1] * S[o + 1] + D[o + 2] * S[o + 2] + D[o + 3] * S[o + 3], b = d < 0 ? -k : k, a = 1 - k; D[o] = D[o] * a + S[o] * b; D[o + 1] = D[o + 1] * a + S[o + 1] * b; D[o + 2] = D[o + 2] * a + S[o + 2] * b; D[o + 3] = D[o + 3] * a + S[o + 3] * b; qNorm(D, o); } D0.y += (S0.y - D0.y) * w * (mask ? mask[0] : 1); }
const _xz = [0, 0];
function clipXZ(c, t) { let f = t * c.fps; if (c.loop) { f %= c.n; if (f < 0) f += c.n; } else f = clamp(f, 0, c.n - 1.001); const i = floor(f), j = c.loop ? (i + 1) % c.n : min(i + 1, c.n - 1), u = f - i; _xz[0] = lerp(c.X[i * 2], c.X[j * 2], u); _xz[1] = lerp(c.X[i * 2 + 1], c.X[j * 2 + 1], u); return _xz; }
const mkPose = () => ({ q: new Float32Array(NQ), y: 0.97 });

/* ---- Forward kinematics ---- */
const mkFK = () => ({ g: new Float32Array(NQ), p: new Float32Array(NJ * 3) });
const rotV = (g, i, x, y, z, o) => { const a = g[i], b = g[i + 1], c = g[i + 2], w = g[i + 3], tx = 2 * (b * z - c * y), ty = 2 * (c * x - a * z), tz = 2 * (a * y - b * x); o[0] = x + w * tx + b * tz - c * ty; o[1] = y + w * ty + c * tx - a * tz; o[2] = z + w * tz + a * ty - b * tx; };
const _rv = [0, 0, 0];
function fk(q, F, y, from = 0) { const g = F.g, p = F.p; if (!from) { g[0] = q[0]; g[1] = q[1]; g[2] = q[2]; g[3] = q[3]; p[0] = 0; p[1] = y; p[2] = 0; from = 1; } for (let j = from; j < NJ; j++) fkOne(q, F, j); }
function fkOne(q, F, j) { const g = F.g, p = F.p, r = PARJ[j], a = r * 3, b = j * 3; qMul(g, j * 4, g, r * 4, q, j * 4); rotV(g, r * 4, REST[b] - REST[a], REST[b + 1] - REST[a + 1], REST[b + 2] - REST[a + 2], _rv); p[b] = p[a] + _rv[0]; p[b + 1] = p[a + 1] + _rv[1]; p[b + 2] = p[a + 2] + _rv[2]; }
function lowest(F) { let lo = 9; for (const [b, x, y, z] of SOLE) { rotV(F.g, b * 4, x, y, z, _rv); const h = F.p[b * 3 + 1] + _rv[1]; if (h < lo) lo = h; } return lo; }

/* ---- Hand-keyed poses, for the moves no capture session covers (keeper dives, slides, throw-ins) ---- */
const A = { pit: 0, yaw: 1, rol: 2, sx: 3, sy: 4, sz: 5, hx: 6, hy: 7, hz: 8, lsx: 9, lsy: 10, lsz: 11, le: 12, rsx: 13, rsy: 14, rsz: 15, re: 16, lhx: 17, lhy: 18, lhz: 19, lk: 20, la: 21, rhx: 22, rhy: 23, rhz: 24, rk: 25, ra: 26, N: 27 };
function keyed(T, P0) {
  const q = P0.q, up = (x, z) => smooth(1.0, 2.7, max(x, abs(z))) * 0.42; qEul(q, 0, T[A.pit], T[A.yaw], T[A.rol]); qEul(q, 4, T[A.sx] * 0.45, T[A.sy] * 0.45, T[A.sz] * 0.5); qEul(q, 8, T[A.sx] * 0.55, T[A.sy] * 0.55, T[A.sz] * 0.5); qEul(q, 12, T[A.hx] * 0.45, T[A.hy] * 0.45, T[A.hz] * 0.45); qEul(q, 16, T[A.hx] * 0.55, T[A.hy] * 0.55, T[A.hz] * 0.55);
  qEul(q, 20, 0, 0, up(T[A.lsx], T[A.lsz])); qEul(q, 24, -T[A.lsx], T[A.lsy], T[A.lsz]); qEul(q, 28, -T[A.le], 0, 0); qEul(q, 32, -0.1, 0, 0); qEul(q, 36, 0, 0, -up(T[A.rsx], T[A.rsz])); qEul(q, 40, -T[A.rsx], -T[A.rsy], -T[A.rsz]); qEul(q, 44, -T[A.re], 0, 0); qEul(q, 48, -0.1, 0, 0);
  qEul(q, 52, -T[A.lhx], T[A.lhy], T[A.lhz]); qEul(q, 56, T[A.lk], 0, 0); qEul(q, 60, -T[A.la], 0, 0); qEul(q, 64, max(0, -T[A.la] - 0.3) * -0.5, 0, 0); qEul(q, 68, -T[A.rhx], -T[A.rhy], -T[A.rhz]); qEul(q, 72, T[A.rk], 0, 0); qEul(q, 76, -T[A.ra], 0, 0); qEul(q, 80, max(0, -T[A.ra] - 0.3) * -0.5, 0, 0);
}
/* Poses described by where each limb points, with two-bone IK for hands. Player frame: x = his left, y = up, z = forward, origin at the pelvis. */
const GG = new Float32Array(NQ), PP = new Float32Array(NJ * 3), v3 = (x, y, z) => { const l = 1 / (hypot(x, y, z) || 1); return [x * l, y * l, z * l]; }, crs = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]], dot3 = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
function setG(j, X, Y) {                                    // orientation from an exact y axis and an approximate x axis
  const y = v3(...Y), d = dot3(X, y), x = v3(X[0] - y[0] * d, X[1] - y[1] * d, X[2] - y[2] * d), z = crs(x, y), i = j * 4, t = x[0] + y[1] + z[2]; let q;
  if (t > 0) { const s = sqrt(t + 1) * 2; q = [(y[2] - z[1]) / s, (z[0] - x[2]) / s, (x[1] - y[0]) / s, s / 4]; } else if (x[0] > y[1] && x[0] > z[2]) { const s = sqrt(1 + x[0] - y[1] - z[2]) * 2; q = [s / 4, (y[0] + x[1]) / s, (z[0] + x[2]) / s, (y[2] - z[1]) / s]; } else if (y[1] > z[2]) { const s = sqrt(1 + y[1] - x[0] - z[2]) * 2; q = [(y[0] + x[1]) / s, s / 4, (z[1] + y[2]) / s, (z[0] - x[2]) / s]; } else { const s = sqrt(1 + z[2] - x[0] - y[1]) * 2; q = [(z[0] + x[2]) / s, (z[1] + y[2]) / s, s / 4, (x[1] - y[0]) / s]; }
  GG[i] = q[0]; GG[i + 1] = q[1]; GG[i + 2] = q[2]; GG[i + 3] = q[3]; qNorm(GG, i);
}
const jp = (j) => { const r = PARJ[j], a = r * 3, b = j * 3; rotV(GG, r * 4, REST[b] - REST[a], REST[b + 1] - REST[a + 1], REST[b + 2] - REST[a + 2], _rv); PP[b] = PP[a] + _rv[0]; PP[b + 1] = PP[a + 1] + _rv[1]; PP[b + 2] = PP[a + 2] + _rv[2]; };
const nlerpG = (o, a, b, k) => { const i = o * 4, x = a * 4, y = b * 4, s = GG[x] * GG[y] + GG[x + 1] * GG[y + 1] + GG[x + 2] * GG[y + 2] + GG[x + 3] * GG[y + 3] < 0 ? -k : k; for (let e = 0; e < 4; e++) GG[i + e] = GG[x + e] * (1 - k) + GG[y + e] * s; qNorm(GG, i); };
/* s = { y, pel: [up, fwd], ch: [up, fwd], hd: [up, fwd], legL/legR: [thigh, shin, foot], armL/armR: [upper, fore] or { t: hand target, pole } }. mir swaps left and right. */
function aimPose(P0, s, mir) {
  const m = mir ? -1 : 1, V = (a) => [a[0] * m, a[1], a[2]], S = (k) => s[mir ? k.slice(0, -1) + (k.slice(-1) === 'L' ? 'R' : 'L') : k], body = (j, u, f) => { const U = V(u), F = V(f); setG(j, crs(U, F), U); }; PP[0] = PP[1] = PP[2] = 0; body(0, ...s.pel); body(2, ...s.ch); nlerpG(1, 0, 2, 0.5); body(4, ...s.hd); nlerpG(3, 2, 4, 0.5); jp(1); jp(2); jp(3); jp(4);
  for (const [sd, x, th, sh, an, to] of [['L', 1, 13, 14, 15, 16], ['R', -1, 17, 18, 19, 20]]) { const [a, b, f] = S('leg' + sd).map(V), A0 = v3(...a), B0 = v3(...b); let h = crs(A0, B0); if (hypot(...h) < 0.12) h = [1, 0, 0]; h = v3(...h); if (h[0] < -0.3) h = [-h[0], -h[1], -h[2]]; setG(th, h, [-A0[0], -A0[1], -A0[2]]); setG(sh, h, [-B0[0], -B0[1], -B0[2]]); const F = v3(...f), X = h; setG(an, X, crs(F, X)); GG.copyWithin(to * 4, an * 4, an * 4 + 4); jp(th); jp(sh); jp(an); jp(to); void x; }
  for (const [sd, x, cl, ua, fa, ha] of [['L', 1, 5, 6, 7, 8], ['R', -1, 9, 10, 11, 12]]) {
    const w = S('arm' + sd); let A0, B0, up = 0; if (w.t) up = sat((w.t[1] * 1 - PP[7] - 0.05) / 0.5); else { const u = V(w[0]); up = sat(dot3(v3(...u), [0, 1, 0])); } nlerpG(cl, 2, 2, 0); qEul(_q, 0, 0, 0, x * 0.45 * up); qMul(_q, 4, GG, 8, _q, 0); GG.set(_q.subarray(4), cl * 4); jp(cl); jp(ua);
    if (w.t) { const t = V(w.t), o = ua * 3, l1 = 0.282, l2 = 0.222 + 0.075; let d = [t[0] - PP[o], t[1] - PP[o + 1], t[2] - PP[o + 2]]; const D = min(hypot(...d), (l1 + l2) * 0.992); d = v3(...d); const a = Math.acos(clamp((l1 * l1 + D * D - l2 * l2) / (2 * l1 * D), -1, 1)), p0 = w.pole ? V(w.pole) : [x * 0.8, -0.7, -0.4], k = dot3(p0, d), p1 = v3(p0[0] - d[0] * k, p0[1] - d[1] * k, p0[2] - d[2] * k), c = cos(a) * l1, e = sin(a) * l1, E = [d[0] * c + p1[0] * e, d[1] * c + p1[1] * e, d[2] * c + p1[2] * e]; A0 = v3(...E); B0 = v3(d[0] * D - E[0], d[1] * D - E[1], d[2] * D - E[2]); } else { A0 = v3(...V(w[0])); B0 = v3(...V(w[1])); }
    let h = crs(B0, A0); if (hypot(...h) < 0.1) h = [1, 0, 0]; h = v3(...h); setG(ua, h, [-A0[0], -A0[1], -A0[2]]); setG(fa, h, [-B0[0], -B0[1], -B0[2]]); GG.copyWithin(ha * 4, fa * 4, fa * 4 + 4); jp(fa); jp(ha);
  }
  const q = P0.q; for (let e = 0; e < 4; e++) q[e] = GG[e]; for (let j = 1; j < NJ; j++) { const r = PARJ[j] * 4; _q[0] = -GG[r]; _q[1] = -GG[r + 1]; _q[2] = -GG[r + 2]; _q[3] = GG[r + 3]; qMul(q, j * 4, _q, 0, GG, j * 4); } P0.y = s.y;
}
/* Only the arms of a pose, reaching for a point in the world; the body keeps doing what it was doing. */
function reachBall(p, D0, x, y, z, w, sep = 0.105) {
  const n = p.an, s = p.info.tall, c = cos(p.h), k = sin(p.h), dx = (x - p.x) / s, dz = (z - p.z) / s, lx = dx * c - dz * k, lz = dx * k + dz * c, ly = (y - p.y) / s - n.H; fk(D0.q, FKS, 0); GG.set(FKS.g); PP.set(FKS.p); const q = D0.q;
  for (const [x0, cl, ua, fa, ha] of [[1, 5, 6, 7, 8], [-1, 9, 10, 11, 12]]) { const t = [lx + x0 * sep, ly, lz - 0.03], o = ua * 3, l1 = 0.282, l2 = 0.297; let d = [t[0] - PP[o], t[1] - PP[o + 1], t[2] - PP[o + 2]]; const D = min(hypot(...d), 0.574); d = v3(...d); const a = Math.acos(clamp((l1 * l1 + D * D - l2 * l2) / (2 * l1 * D), -1, 1)), p0 = [x0 * 0.75, -0.75, -0.25], b = dot3(p0, d), p1 = v3(p0[0] - d[0] * b, p0[1] - d[1] * b, p0[2] - d[2] * b), e = cos(a) * l1, g = sin(a) * l1, E = [d[0] * e + p1[0] * g, d[1] * e + p1[1] * g, d[2] * e + p1[2] * g], A0 = v3(...E), B0 = v3(d[0] * D - E[0], d[1] * D - E[1], d[2] * D - E[2]); let h = crs(B0, A0); if (hypot(...h) < 0.1) h = [1, 0, 0]; h = v3(...h); setG(ua, h, [-A0[0], -A0[1], -A0[2]]); setG(fa, h, [-B0[0], -B0[1], -B0[2]]); for (const j of [ua, fa]) { const r = PARJ[j] * 4; _q[0] = -GG[r]; _q[1] = -GG[r + 1]; _q[2] = -GG[r + 2]; _q[3] = GG[r + 3]; qMul(_q, 4, _q, 0, GG, j * 4); mix4(q, j * 4, _q.subarray(4), w); } _q[0] = _q[1] = _q[2] = 0; _q[3] = 1; mix4(q, ha * 4, _q, w); void cl; }
}
const SLIDE = { y: 0.155, pel: [[-0.5, 0.66, -0.56], [0.3, 0.6, 0.75]], ch: [[-0.24, 0.8, -0.55], [0.12, 0.5, 0.86]], hd: [[-0.08, 0.97, -0.2], [0.02, 0.1, 1]], legL: [[0.1, 0.03, 1], [0.0, -0.07, 1], [0.12, 0.62, 0.78]], legR: [[-0.62, -0.1, 0.78], [0.52, -0.02, -0.82], [0.5, -0.12, -0.86]], armR: { t: [-0.44, -0.13, -0.4], pole: [-0.8, 0.5, -0.4] }, armL: [[0.78, 0.2, 0.38], [0.5, 0.42, 0.7]] };
const KNEES = { y: 0.47, pel: [[0, 0.93, -0.36], [0, 0.36, 0.93]], ch: [[0, 0.8, -0.6], [0, 0.6, 0.8]], hd: [[0, 0.72, -0.7], [0, 0.7, 0.72]], legL: [[0.2, -0.93, 0.3], [0.1, -0.12, -1], [0.05, -0.1, -1]], legR: [[-0.2, -0.93, 0.3], [-0.1, -0.12, -1], [-0.05, -0.1, -1]], armL: [[0.95, 0.1, -0.15], [0.55, 0.8, 0.2]], armR: [[-0.95, 0.1, -0.15], [-0.55, 0.8, 0.2]] };
const MK = (f) => Float32Array.from({ length: NJ }, (_, j) => f(j)), UPPER = MK((j) => (j >= 1 && j <= 12 ? 1 : 0)), ARMS = MK((j) => (j >= 5 && j <= 12 ? 1 : 0)), LOWER = MK((j) => (j === 0 || j > 12 ? 1 : 0)), TORSO = MK((j) => (j === 1 || j === 2 ? 1 : 0)), ALL1 = MK(() => 1);
const key = (t, ks) => { if (t <= ks[0]) return ks[1]; for (let i = 2; i < ks.length; i += 2) if (t < ks[i]) { const f = (t - ks[i - 2]) / (ks[i] - ks[i - 2]), u = f * f * (3 - 2 * f); return lerp(ks[i - 1], ks[i + 1], u); } return ks[ks.length - 1]; };

/* ---- Per-player animation state ---- */
const GAITS = [[1.2, 'walk'], [2.85, 'jog'], [4.1, 'run'], [5.6, 'sprint'], [8.6, 'sprintX']], SLEN = [[0.3, 0.95], [1.2, 1.33], [2.85, 2.13], [4.1, 2.95], [5.6, 3.45], [8.6, 4.55], [10, 4.9]];
const STROLL = ['walk', 'walkC', 'walk'];                    // not everybody walks the same way
const strideLen = (v) => { let i = 1; while (i < SLEN.length - 1 && v > SLEN[i][0]) i++; const a = SLEN[i - 1], b = SLEN[i]; return lerp(a[1], b[1], sat((v - a[0]) / (b[0] - a[0]))); };
const newAnim = () => ({ ph: rnd(), pose: mkPose(), init: false, sp: 0, yaw: 0, lean: 0, bank: 0, pvx: 0, pvz: 0, touch: 0, trap: 0, cut: 0, stumble: 0, wet: 0, k: null, kw: 0, ox: 0, oz: 0, back: 0, idT: rnd() * 6, idA: 'idle', idB: 'idle', idW: 1, crouch: 0, H: 1, yv: 0, tq: 0, lw: 0, hold: 0 });
const LOOK = { on: false, x: 0, y: 1.7, z: 40 };             // overrides the ball as the thing everyone watches
const PB = mkPose(), PK = mkPose(), PC = mkPose(), T0 = new Float32Array(A.N), FKS = mkFK(), _q = new Float32Array(8), _gp2 = {};

function locomotion(p, n, dt) {
  const vx = p.vx, vz = p.vz, sp = hypot(vx, vz), h = p.h, idt = 1 / max(dt, 1e-3), own = ball.owner === p; n.sp = damp(n.sp, sp, 13, dt); const v = n.sp, f = vx * sin(h) + vz * cos(h), s = vx * cos(h) - vz * sin(h);
  const acf = ((vx - n.pvx) * sin(h) + (vz - n.pvz) * cos(h)) * idt, acs = ((vx - n.pvx) * cos(h) - (vz - n.pvz) * sin(h)) * idt; n.pvx = vx; n.pvz = vz; n.lean = damp(n.lean, clamp(acf * 0.02, -0.24, 0.24), 6, dt); n.bank = damp(n.bank, clamp(acs * 0.033, -0.4, 0.4), 6, dt);
  /* Hips follow the direction of travel while the chest keeps facing play: side-on running, and true backpedalling. */
  const th = v > 0.5 ? atan2(s, f) : 0; const bk = abs(th) > (n.back ? 1.75 : 2.05) && v < 4.8 ? 1 : 0; n.back = v < 0.4 ? 0 : bk; let hy = bk ? wrapPi(th - PI) : th; hy = clamp(hy, -1.25, 1.25) * smooth(0.5, 1.5, v); n.yaw = damp(n.yaw, hy, 9, dt);
  let rate = v / strideLen(v) * (own ? 1.12 : 1); if (own && p.touchT > 0.02 && p.touchT < 0.6 && v > 2) { const nxt = (n.ph + rate * p.touchT) * 2, e = Math.round(nxt) - nxt; rate *= clamp(1 + e * 0.5 / (rate * p.touchT + 0.05) * 0.5, 0.82, 1.22); } n.ph += rate * dt * (bk ? -1 : 1); n.ph -= floor(n.ph);
  let i = 0; while (i < GAITS.length - 2 && v > GAITS[i + 1][0]) i++; const a = GAITS[i], b = GAITS[i + 1], w = v < a[0] ? 0 : sat((v - a[0]) / (b[0] - a[0])), mv = smooth(0.12, 0.85, v); accReset(); if (mv > 0) { const ca = CLIP[i ? a[1] : p.gait || STROLL[p.id % 3]], cb = CLIP[b[1]]; accClip(ca, n.ph * ca.dur, mv * (1 - w), false); accClip(cb, n.ph * cb.dur, mv * w, false); }
  if (mv < 1) {
    n.idT += dt; const live = M.state === 'play', near = p.gk ? 1 : sat(1.2 - dist2(p.x, p.z, ball.x, ball.z) / 34), want = p.team === 2 || LOOK.on || Scene.on ? 0 : live ? (p.gk ? 0.62 : 0.3 * near) : M.state === 'set' ? (p.gk ? 0.55 : 0.16) : 0; n.crouch = damp(n.crouch, want, 3, dt); if (p.mood < 0 && n.idB !== 'down1' && n.idB !== 'hips') n.idT = 99; if (n.idW >= 1 && n.idT > 9 + p.id % 7) { n.idT = 0; n.idA = n.idB; const c = live ? ['idle', 'idle2'] : p.team === 2 ? ['idle', 'idle', 'hips'] : p.mood < 0 ? ['down1', 'hips', 'down1'] : ['idle', 'idle2', 'hips', 'wait']; n.idB = c[floor(rnd() * c.length)]; n.idW = 0; } n.idW = min(1, n.idW + dt * 1.4); const iw = n.idW * n.idW * (3 - 2 * n.idW), r = (1 - mv), tt = M.t * 0.92 + p.id * 1.37, m = p.id % 2 === 1; accClip(CLIP[n.idA], tt, r * (1 - iw) * (1 - n.crouch), m); accClip(CLIP[n.idB], tt, r * iw * (1 - n.crouch), m); accClip(CLIP.ready, tt * 0.8, r * n.crouch, m);
  }
  accEnd(PB); const q = PB.q, tw = -n.yaw; if (abs(n.yaw) > 0.01) { qAxis(_q, 0, 0, 1, 0, n.yaw); qMul(_q, 4, _q, 0, q, 0); q.set(_q.subarray(4), 0); for (const j of [1, 2]) { qAxis(_q, 0, 0, 1, 0, tw * 0.42); qMul(_q, 4, _q, 0, q, j * 4); q.set(_q.subarray(4), j * 4); } }
  if (p.close && own) { PB.y -= 0.03; }
  return v;
}
function pre(q, j, x, y, z, a) { qAxis(_q, 0, x, y, z, a); qMul(_q, 4, _q, 0, q, j * 4); q.set(_q.subarray(4), j * 4); }

function animate(p, dt) {
  const n = p.an || (p.an = newAnim()); if (p.out) return; const v = locomotion(p, n, dt), q = PB.q, own = ball.owner === p, a = p.act, held = ball.held === p, throwH = held && M.sp && M.sp.type === 'throwin'; let H = null, rate = 26, ox = 0, oz = 0, yawB = 0, look = Scene.on && !LOOK.on ? 0 : 1, pin = v < 1.2 ? 1 : 0, snap = false;
  pre(q, 0, 1, 0, 0, n.lean * 0.62); pre(q, 0, 0, 0, 1, -n.bank * 0.8); pre(q, 1, 1, 0, 0, n.lean * 0.35);
  if (n.touch > 0) { const k = sin(n.touch * PI) * 0.34, j = n.ph % 1 > 0.5 ? J.tR : J.tL; pre(q, j, 1, 0, 0, -k); pre(q, j + 1, 1, 0, 0, -k * 0.5); n.touch = max(0, n.touch - dt * 5); }
  if (n.cut) { const s = sign(n.cut), k = sin(min(1, abs(n.cut)) * PI); pre(q, 0, 0, 0, 1, s * k * 0.26); pre(q, 1, 0, 1, 0, -s * k * 0.4); PB.y -= k * 0.05; const r = abs(n.cut) - dt * 3.2; n.cut = r > 0 ? s * r : 0; }
  if (n.trap > 0) { const k = sin(sat(n.trap > 1 ? n.trap - 1 : n.trap) * PI); if (n.trap > 1) { pre(q, 1, 1, 0, 0, -0.34 * k); for (const [j, s] of [[J.uL, 1], [J.uR, -1]]) pre(q, j, 0, 0, 1, s * 0.6 * k); } else { pre(q, J.tR, 1, 0, 0, -0.6 * k); pre(q, J.tR, 0, 1, 0, -0.5 * k); pre(q, J.sR, 1, 0, 0, 0.35 * k); } const r = n.trap - dt * 3.4; n.trap = r <= 0 || (n.trap > 1 && r <= 1) ? 0 : r; }
  if (n.stumble > 0) { pre(q, 0, 1, 0, 0, 0.36 * n.stumble); pre(q, J.uL, 1, 0, 0, -1.0 * n.stumble); pre(q, J.uR, 1, 0, 0, -0.7 * n.stumble); n.stumble = max(0, n.stumble - dt * 1.8); }

  /* Kicks play a captured strike, timed so the boot meets the ball exactly when physics releases it. */
  if (a && a.k === 'kick' && a !== n.kA && a.type !== 'throwin' && a.type !== 'gthrow') { n.kA = a; const big = { shot: 0.7 + 0.3 * a.power, pass: 0.52, through: 0.58, lob: 0.82, cross: 0.9, clear: 1, punt: 1, chip: 0.62 }[a.type] || 0.6; n.k = { c: CLIP[(a.type === 'shot' && a.power > 0.45) || a.type === 'cross' || a.type === 'clear' || a.type === 'punt' ? 'kick1' : p.id % 2 ? 'kick0' : 'kick2'], mir: a.foot > 0, t: 0, W: a.W, amp: big, out: a.type === 'shot' || big > 0.8 ? 0.66 : 0.4, kd: null, a }; }
  if (n.k) {
    const k = n.k, c = k.c; k.t += dt; const live = a === k.a; if (!live && a) k.t += dt * 3; const e = k.t - k.W, w = smooth(0, 0.7 * k.W + 0.02, k.t) * (1 - smooth(k.out * 0.45, k.out, e)) * k.amp; if (!k.done && k.a.gx !== undefined) { const tx = ball.x, tz = ball.z; k.kd = atan2(k.a.gx - tx, k.a.gz - tz); k.bx = tx; k.bz = tz; if (k.a.done) k.done = true; }
    if (e > k.out) n.k = null; else { accReset(); accClip(c, c.contact + (e < 0 ? e * clamp(0.36 / k.W, 1, 2) : e * 0.95), 1, k.mir); accEnd(PK); const ow = smooth(0, k.W, k.t) * (1 - smooth(0.12, k.out, e)) * k.amp; if (k.kd !== null) { yawB = clamp(wrapPi(k.kd - p.h), -1.1, 1.1) * ow; const s = p.info.tall, fx0 = c.foot[0] * (k.mir ? -1 : 1) * s, fz0 = (c.foot[2] + 0.03) * s, ck = cos(k.kd), sk = sin(k.kd), dx = k.bx - (fx0 * ck + fz0 * sk) - (e > 0 ? k.px : p.x), dz = k.bz - (-fx0 * sk + fz0 * ck) - (e > 0 ? k.pz : p.z), m = hypot(dx, dz), g = m > 0.8 ? 0.8 / m : 1; if (e <= 0) { k.px = p.x; k.pz = p.z; } ox = dx * g * ow; oz = dz * g * ow; } mixPose(PB, PK, w); rate = 48; look = 1 - 0.75 * w; pin = max(pin, w > 0.4 ? 1 : 0); }
  }
  /* Everything else */
  const T = T0; T.fill(0);
  if (held && !throwH && !(a && (a.k === 'dive' || a.k === 'catch'))) { n.hold = damp(n.hold, 1, 12, dt); }
  else n.hold = damp(n.hold, 0, 12, dt);
  if (p.team === 2 && p.flag > 0) { T[A.rsx] = 0.25; T[A.rsz] = 2.75; T[A.re] = 0.05; T[A.lsx] = 0.1; T[A.lsz] = 0.1; T[A.le] = 0.2; keyed(T, PC); mixPose(PB, PC, 1, ARMS); }
  if (throwH || (a && a.k === 'kick' && a.type === 'throwin')) {
    const u = a ? sat(a.t / a.W) : 0, rl = a && a.done ? sat((a.t - a.W) / 0.2) : 0, bk = u * (1 - rl), hy = lerp(lerp(0.93, 0.80, bk), 0.52, rl), hz = lerp(lerp(0.1, -0.24, bk), 0.5, rl), ln = lerp(-0.08 - 0.34 * bk, 0.36, rl), st = max(u, rl);
    aimPose(PC, { y: lerp(0.95, 0.9, st), pel: [[0, 1, ln * 0.35], [0, -ln * 0.35, 1]], ch: [[0, 1, ln], [0, -ln, 1]], hd: [[0, 1, 0.05], [0, -0.1, 1]], legL: [[0.07, -0.95, 0.32 * st], [0.02, -1, 0.05], [0.1, 0, 1]], legR: [[-0.07, -0.95, -0.3 * st], [-0.02, -0.92, -0.38 * st], [-0.05, -0.5 * st, 1]], armL: { t: [0.1, hy, hz], pole: [0.9, 0.1, 0.5] }, armR: { t: [-0.1, hy, hz], pole: [-0.9, 0.1, 0.5] } }, false); mixPose(PB, PC, a && a.done ? 1 - smooth(0.5, 1, rl) * 0.6 : 1); rate = 34; pin = 1; look = 0.5;
  }
  if (a) switch (a.k) {
    case 'kick': if (a.type === 'gthrow') { const u = sat(a.t / a.W), r = a.done ? sat((a.t - a.W) / 0.22) : 0; T[A.rsx] = a.done ? lerp(2.4, 0.6, r) : lerp(0.4, 2.7, u); T[A.re] = a.done ? 0.2 : lerp(1.4, 0.9, u); T[A.rsz] = 0.35; T[A.lsx] = 1.1; T[A.le] = 0.4; T[A.lsz] = 0.35; T[A.sy] = a.done ? lerp(-0.1, 0.5, r) : -0.55 * u; T[A.lhx] = 0.55; T[A.lk] = 0.35; T[A.rhx] = -0.4; T[A.rk] = 0.4; T[A.ra] = -0.4; T[A.sx] = a.done ? 0.3 * r : -0.1; keyed(T, PC); PC.y = 0.9; mixPose(PB, PC, 1); rate = 30; pin = 1; } break;
    case 'header': { const ta = max(0.12, (a.D - 0.2) / 2), up = p.vy > 0 || p.y > 0 || a.t < 0.05, c = CLIP.jump, tt = a.D > 0.52 ? c.air0 - 0.08 + a.t / (2 * ta) * (c.air1 - c.air0 + 0.08) : 0; if (tt) { accReset(); accClip(c, tt, 1, p.id % 2); accEnd(PK); mixPose(PB, PK, smooth(0, 0.07, a.t) * (1 - smooth(a.D - 0.16, a.D, a.t))); } if (a.done && a.ct === undefined) a.ct = a.t; const nd = a.done ? lerp(-0.42, 0.52, sat((a.t - a.ct) / 0.11)) * (1 - smooth(0.16, 0.4, a.t - a.ct)) : -0.42 * smooth(0, 0.12, a.t); pre(q, 1, 1, 0, 0, nd * 0.6); pre(q, 2, 1, 0, 0, nd * 0.5); pre(q, 3, 1, 0, 0, nd * 0.5); for (const [j, s] of [[J.uL, 1], [J.uR, -1]]) { pre(q, j, 0, 0, 1, s * 0.75); pre(q, j + 1, 1, 0, 0, -0.7); } look = a.done ? 0.2 : 0.9; rate = 34; pin = up ? 0 : pin; break; }
    case 'tackle': { const w = key(a.t / a.D, [0, 0, 0.22, 1, 0.6, 1, 1, 0]), lf = a.foot > 0, i = lf ? A.lhx : A.rhx, j = lf ? A.rhx : A.lhx; T[i] = 1.05; T[i + 1] = 0.35; T[i + 3] = 0.12; T[i + 4] = 0.12; T[i + 2] = 0.08; T[j] = 0.12; T[j + 3] = 1.0; T[j + 4] = 0.15; T[A.sx] = 0.34; T[A.pit] = -0.1; T[A.sy] = lf ? -0.25 : 0.25; T[lf ? A.rsx : A.lsx] = 0.9; T[lf ? A.lsx : A.rsx] = -0.7; T[A.lsz] = T[A.rsz] = 0.75; T[A.le] = T[A.re] = 0.6; keyed(T, PC); PC.y = 0.8; mixPose(PB, PC, w); rate = 32; pin = 1; look = 0.7; break; }
    case 'slide': { const w = key(a.t, [0, 0, 0.15, 1, 0.8, 1, 1.12, 0]); aimPose(PC, SLIDE, a.foot < 0); mixPose(PB, PC, w); H = w > 0.35 ? 0 : null; rate = 24; look = 0.5; n.wet = min(1, n.wet + dt * 0.7); pin = w < 0.35 ? 1 : 0; break; }
    case 'fall': { const hard = a.D > 1.5, c = hard ? CLIP.roll : CLIP.fallf, w = smooth(0, 0.1, a.t) * (1 - smooth(a.D - 0.22, a.D, a.t)); accReset(); accClip(c, a.t / a.D * c.dur, 1, a.dir > 0); accEnd(PK); mixPose(PB, PK, w); rate = 30; look = 1 - w; n.wet = min(1, n.wet + dt * 0.5); H = w > 0.5 ? 0 : null; pin = 0; break; }
    case 'dive': {                                          // full-stretch save: the gloves are solved onto the ball itself
      const g = gkPose(p, a, _gp2), sd = a.s * (sin(p.h) > 0 ? -1 : 1), up = a.t > a.T + 0.55 ? smooth(a.T + 0.55, a.D, a.t) : 0, st = sat(a.t / a.T), ld = smooth(0, 0.22, a.t - a.T), ph = g.ph, S = sin(ph), C = cos(ph), f = 1 - st, sc = p.info.tall; let hx = S * 1.24 * lerp(0.62, 1, st), hy = C * 1.24 * lerp(0.62, 1, st), hz = lerp(0.42, 0.24, st);
      { const c = cos(p.h), k = sin(p.h), dx = (ball.x - p.x) / sc, dz = (ball.z - p.z) / sc, bx = (dx * c - dz * k) * sd, bz = dx * k + dz * c, by = (ball.y - p.y) / sc - g.py, e = hypot(bx - hx, by - hy), k2 = held ? 0 : sat(1.25 - e * 1.6) * sat(1.6 - abs(bz) * 1.1); hx = lerp(hx, bx, k2); hy = lerp(hy, by, k2); hz = lerp(hz, clamp(bz, 0.05, 0.6), k2); } if (a.caught && ld > 0) { hx = lerp(hx, S * 0.72, ld); hy = lerp(hy, C * 0.72 + 0.02, ld); hz = lerp(hz, 0.34, ld); }
      const px = -C, py = S, sep = 0.1; aimPose(PC, { y: max(0.17, g.py), pel: [[S * 0.94, C + 0.06, -0.12 * st], [-0.1, 0.16 * S, 1]], ch: [[S, C + 0.02, 0.06], [-0.2, 0.1 * S, 1]], hd: [[S * 0.75, C + 0.35, 0.05], [0.25, 0.05, 1]], legL: [[-S * 0.9 + 0.1 * f, -C - 0.25 * f - 0.05, 0.34 + 0.3 * f], [-S - 0.05, -C - 0.3 * f, -0.3 - 0.35 * f], [-S * 0.6, -C - 0.2, 0.6]], legR: [[-S * 0.62 - 0.12, -C * 0.8 + 0.12 * S, 0.66], [-S * 0.8, -C - 0.12 * S, -0.62], [-S * 0.5, -C * 0.7 - 0.1, 0.6]], armL: { t: [hx - px * sep, hy - py * sep, hz], pole: [0.2, -1, 0.35] }, armR: { t: [hx + px * sep, hy + py * sep, hz], pole: [-0.6, 0.6, 0.5] } }, sd < 0);
      mixPose(PB, PC, (1 - up) * smooth(0, 0.07, a.t)); H = up < 0.6 ? 0 : null; pin = up < 0.6 ? 0 : 1; rate = 40; look = up; n.wet = min(1, n.wet + dt * 0.4); break;
    }
    case 'catch': { const jump = p.y > 0.05; if (a.low) { aimPose(PC, { y: 0.52, pel: [[0, 0.93, 0.36], [0, -0.36, 0.93]], ch: [[0, 0.72, 0.7], [0, -0.7, 0.72]], hd: [[0, 0.95, 0.3], [0, -0.35, 0.94]], legL: [[0.25, -0.12, 0.95], [0.02, -0.97, -0.25], [0.1, 0, 1]], legR: [[-0.3, -0.9, 0.3], [-0.05, -0.3, -0.95], [0, -0.95, 0.3]], armL: [[0.1, -0.85, 0.5], [0, -0.7, 0.7]], armR: [[-0.1, -0.85, 0.5], [0, -0.7, 0.7]] }, p.id % 2 === 0); mixPose(PB, PC, key(a.t / a.D, [0, 0.55, 0.2, 1, 0.75, 1, 1, 0])); } else if (jump) { T[A.rhx] = 1.15; T[A.rk] = 1.5; T[A.lk] = 0.2; T[A.la] = T[A.ra] = -0.6; keyed(T, PC); mixPose(PB, PC, 1, LOWER); } n.rch = 1; rate = 34; pin = jump ? 0 : 1; break; }
    case 'clip': {                                          // a captured scene, with the performer's own steps over the grass
      const c = CLIP[a.c]; if (!c) break; if (a.w0 === undefined) a.w0 = n.init ? a.t : a.t - 1; accReset(); accClip(c, a.t, 1, a.mir); accEnd(PK); mixPose(PB, PK, smooth(0, 0.3, a.t - a.w0) * (a.D && !a.next ? 1 - smooth(a.D - 0.35, a.D, a.t) : 1), a.mask); if (c.X && !a.mask) { const [x0, z0] = clipXZ(c, a.t), x = a.mir ? -x0 : x0, C = cos(p.h), S = sin(p.h); ox = x * C + z0 * S; oz = z0 * C - x * S; snap = true; } rate = n.init && a.t - a.w0 < 0.4 ? 14 : 40; look = a.look || 0; if (!a.mask) pin = 0; break;
    }
    case 'celebrate': {
      const t = a.t; if (a.style === 0) { T[A.lsz] = T[A.rsz] = 1.5; T[A.le] = T[A.re] = 0.08; T[A.lsx] = T[A.rsx] = 0.12; keyed(T, PC); mixPose(PB, PC, smooth(0, 0.3, t), ARMS); pre(q, 0, 0, 0, 1, sin(t * 2.3) * 0.2); look = 0; }
      else if (a.style === 1) { if (a.slide) { const w = smooth(0, 0.22, a.slide); aimPose(PC, KNEES, false); mixPose(PB, PC, w); H = w > 0.5 ? 0 : null; n.wet = min(1, n.wet + dt * 0.5); pin = 0; } else { T[A.lsz] = T[A.rsz] = 0.95; T[A.le] = T[A.re] = 0.7; keyed(T, PC); mixPose(PB, PC, 0.7, ARMS); } look = 0; }
      else { accReset(); accClip(CLIP.jacks, t * 1.25 + p.id * 0.31, 1, p.id % 2); accEnd(PK); mixPose(PB, PK, smooth(0, 0.25, t)); look = 0.2; pin = 0; } rate = 22; break;
    }
  }
  /* Settle the pose, then aim the head and ground the feet. */
  { const inD = held && !throwH && !(a && a.k === 'dive') ? n.hold : 0, rc = n.rch && !held ? sat(2.2 - hypot(ball.x - p.x, ball.z - p.z) * 1.5) : 0; n.rch = 0; if (inD > 0.02) reachBall(p, PB, p.x + sin(p.h) * 0.33, p.y + n.H * p.info.tall + 0.24, p.z + cos(p.h) * 0.33, inD); else if (rc > 0) reachBall(p, PB, ball.x, ball.y, ball.z, rc); }
  const N0 = n.pose; if (!n.init) { N0.q.set(PB.q); N0.y = PB.y; n.init = true; n.ox = ox; n.oz = oz; } else { if (n.soft > 0) { n.soft -= dt; rate = min(rate, 8); } mixPose(N0, PB, 1 - exp(-rate * dt)); } if (snap) { n.ox = ox; n.oz = oz; } else { n.ox = damp(n.ox, ox, 40, dt); n.oz = damp(n.oz, oz, 40, dt); } n.kw = damp(n.kw, yawB, 30, dt); n.lw = damp(n.lw, look, 9, dt); n.wet = max(0, n.wet - dt * 0.004); n.pin = pin; n.Hk = H;
}
/* Pose to skin matrices (3x4 rows), written straight into the bone texture. */
const _m9 = new Float32Array(9), LQ = new Float32Array(NQ), GM = new Float32Array(NB * 4), GP = new Float32Array(NB * 3);
function skeleton(p, D, row) {
  const off = row * ROW * 4; if (p.out || p.gone) { D.fill(0, off, off + NB * 12); return; } const n = p.an, s = p.info.tall, F = FKS, q = LQ; q.set(n.pose.q); fk(q, F, n.pose.y, 0);
  /* look-at: split a clamped yaw and pitch between neck and head, relative to where the chest points */
  if (n.lw > 0.02) { const L = LOOK.on ? LOOK : ball, dx = L.x - p.x, dz = L.z - p.z, d = hypot(dx, dz); if (d > 0.25) { const hb = p.h + n.kw, lx = dx * cos(hb) - dz * sin(hb), lz = dx * sin(hb) + dz * cos(hb), ly = L.y - (1.62 * s + p.y); const g = F.g, i = J.ch * 4; _q[0] = -g[i]; _q[1] = -g[i + 1]; _q[2] = -g[i + 2]; _q[3] = g[i + 3]; rotV(_q, 0, lx, ly, lz, _rv); let yw = clamp(atan2(_rv[0], _rv[2]), -1.2, 1.2), pt = clamp(-atan2(_rv[1], hypot(_rv[0], _rv[2])), -0.75, 0.62); if (_rv[2] < 0 && abs(_rv[0]) < 0.4 * -_rv[2]) yw *= 0.4; const k = n.lw * (d > 60 ? 0.4 : 0.86); n.ly = damp(n.ly || 0, yw, 9, 1 / 60); n.lp = damp(n.lp || 0, pt, 9, 1 / 60); qEul(_q, 0, n.lp * 0.4, n.ly * 0.42, 0); mix4(q, J.nk * 4, _q, k); qEul(_q, 0, n.lp * 0.6, n.ly * 0.58, 0); mix4(q, J.hd * 4, _q, k); fkOne(q, F, 3); fkOne(q, F, 4); } }
  let H = n.pose.y; if (n.Hk === null) { const lo = lowest(F); H -= n.pin ? lo : min(0, lo); } else { let lo = 9; for (const [b, r] of [[0, 0.13], [2, 0.13], [4, 0.0], [6, 0.05], [10, 0.05], [8, 0.03], [12, 0.03], [14, 0.07], [18, 0.07]]) lo = min(lo, F.p[b * 3 + 1] - r); H -= min(0, min(lo, lowest(F))); } n.H = damp(n.H, H, 24, 1 / 60);
  const hy = p.h + n.kw, ch = cos(hy / 2), sh = sin(hy / 2), px = p.x + n.ox, pz = p.z + n.oz, py = n.H * s + p.y; n.py = py; _q[0] = 0; _q[1] = sh; _q[2] = 0; _q[3] = ch; for (let b = 0; b < NJ; b++) { qMul(GM, b * 4, _q, 0, F.g, b * 4); rotV(_q, 0, F.p[b * 3] * s, (F.p[b * 3 + 1] - n.pose.y) * s, F.p[b * 3 + 2] * s, _rv); GP[b * 3] = px + _rv[0]; GP[b * 3 + 1] = py + _rv[1]; GP[b * 3 + 2] = pz + _rv[2]; }
  if (ball.held === p) { const f = 0.085; let x = 0, y = 0, z = 0; for (const j of [8, 12]) { rotV(GM, j * 4, 0, -f * s, 0, _rv); x += GP[j * 3] + _rv[0]; y += GP[j * 3 + 1] + _rv[1]; z += GP[j * 3 + 2] + _rv[2]; } n.hx = x / 2; n.hy = y / 2; n.hz = z / 2; }
  if (p.act && p.act.c === 'drink') { const j = p.act.mir ? J.hL : J.hR; rotV(GM, j * 4, 0, -0.085 * s, 0.015, _rv); n.bt = n.bt || new Float32Array(7); n.bt[0] = GP[j * 3] + _rv[0]; n.bt[1] = GP[j * 3 + 1] + _rv[1]; n.bt[2] = GP[j * 3 + 2] + _rv[2]; n.bt.set(GM.subarray(j * 4, j * 4 + 4), 3); }
  for (let k = 0; k < MIDJ.length; k++) { const [a, c] = MIDJ[k], i = (NJ + k) * 4, x = a * 4, y = c * 4, d = GM[x] * GM[y] + GM[x + 1] * GM[y + 1] + GM[x + 2] * GM[y + 2] + GM[x + 3] * GM[y + 3] < 0 ? -1 : 1; for (let e = 0; e < 4; e++) GM[i + e] = GM[x + e] + GM[y + e] * d; qNorm(GM, i); for (let e = 0; e < 3; e++) GP[(NJ + k) * 3 + e] = GP[c * 3 + e]; }
  for (let b = 0; b < NB; b++) { const i = b * 4, x = GM[i], y = GM[i + 1], z = GM[i + 2], w = GM[i + 3], r = b < NJ ? b : MIDJ[b - NJ][1], rx = REST[r * 3], ry = REST[r * 3 + 1], rz = REST[r * 3 + 2], k = b === 4 ? lerp(1, s, 0.6) : s, m = _m9; m[0] = (1 - 2 * (y * y + z * z)) * k; m[1] = 2 * (x * y - z * w) * k; m[2] = 2 * (x * z + y * w) * k; m[3] = 2 * (x * y + z * w) * k; m[4] = (1 - 2 * (x * x + z * z)) * k; m[5] = 2 * (y * z - x * w) * k; m[6] = 2 * (x * z - y * w) * k; m[7] = 2 * (y * z + x * w) * k; m[8] = (1 - 2 * (x * x + y * y)) * k; const o = off + b * 12; for (let e = 0; e < 3; e++) { const a0 = m[e * 3], a1 = m[e * 3 + 1], a2 = m[e * 3 + 2]; D[o + e * 4] = a0; D[o + e * 4 + 1] = a1; D[o + e * 4 + 2] = a2; D[o + e * 4 + 3] = GP[b * 3 + e] - a0 * rx - a1 * ry - a2 * rz; } }
}
function mix4(q, i, s, k) { const d = q[i] * s[0] + q[i + 1] * s[1] + q[i + 2] * s[2] + q[i + 3] * s[3] < 0 ? -k : k; for (let e = 0; e < 4; e++) q[i + e] = q[i + e] * (1 - k) + s[e] * d; qNorm(q, i); }

/* ---- Per-player look, stored after the bones in the same texture row ---- */
function writeRigStatics(D, list = M.all) {
  const set = (row, x, r, g, b, a) => { const o = (row * ROW + SX + x) * 4; D[o] = r; D[o + 1] = g; D[o + 2] = b; D[o + 3] = a; };
  for (const p of list) { const i = p.id, I = p.info, T = p.T, K = T ? T.kit : null, gk = p.gk, ref = !T, sa = lin(ref ? '#e6f23c' : gk ? T.club.gk : K.a), sb = lin(ref ? '#14161b' : gk ? '#15171c' : K.b), sh = lin(ref ? '#121318' : gk ? '#1b1d24' : K.sh), so = lin(ref ? '#121318' : gk ? T.club.gk : K.so), sk = lin(I.skin), ha = lin(I.hair), bo = lin(I.boots); set(i, 0, ...sa, ref ? 0 : gk ? 6 : K.pat); set(i, 1, ...sb, p.cell); set(i, 2, ...sh, ref ? 24 : p.front || SA.front[p.team]); set(i, 3, ...so, gk ? 1 : 0); set(i, 4, ...sk, 0); set(i, 5, ...ha, I.face); set(i, 6, ...bo, (I.wide - 1) * 0.12); const gl = lin(gk ? (hexLum(T.club.gk) > 0.5 ? '#16181d' : '#eef1f4') : '#ffffff'); set(i, 7, ...gl, i * 1.7); set(i, 9, ...headMix(I)); }
}

/* ---- Geometry ---- */
function bodyGeometry(l) {
  const c = Assets.ch, m = c.m, P0 = c.get(`b${l}p`), n = P0.length / 3, p = new Float32Array(P0.length); for (let i = 0; i < P0.length; i++) p[i] = m.mn[i % 3] + P0[i] / 65535 * m.sz[i % 3]; const g = new THREE.InstancedBufferGeometry(), R = c.get(`b${l}r`), r4 = new Uint8Array(n * 4), ao = new Uint8Array(n); for (let i = 0; i < n; i++) { for (let k = 0; k < 4; k++) r4[i * 4 + k] = R[i * 5 + k]; ao[i] = R[i * 5 + 4]; }
  g.setAttribute('position', new THREE.BufferAttribute(p, 3)); const nn = c.get(`b${l}n`), n4 = new Int8Array(n * 4); for (let i = 0; i < n; i++) { n4[i * 4] = nn[i * 3]; n4[i * 4 + 1] = nn[i * 3 + 1]; n4[i * 4 + 2] = nn[i * 3 + 2]; } g.setAttribute('normal', new THREE.InterleavedBufferAttribute(new THREE.InterleavedBuffer(n4, 4), 3, 0, true)); g.setAttribute('aJ', new THREE.BufferAttribute(c.get(`b${l}j`), 4)); g.setAttribute('aW', new THREE.BufferAttribute(c.get(`b${l}w`), 4, true)); g.setAttribute('aR', new THREE.BufferAttribute(r4, 4, true)); g.setAttribute('aAO', new THREE.BufferAttribute(ao, 1, true)); g.setIndex(new THREE.BufferAttribute(c.get(`b${l}i`), 1)); return lodInst(g);
}
function headGeometry(st) {                                  // subsampled lattice; positions come from the head texture
  const c = Assets.ch, { gu, gv } = c.m, J0 = c.get('hj'), W0 = c.get('hw'), us = [], vs = []; for (let u = 0; u <= gu; u += st) us.push(u); for (let v = 0; v <= gv; v += v < 20 || v > 74 ? st * 2 > 4 ? 4 : st * 2 : st) vs.push(v); if (vs[vs.length - 1] !== gv) vs.push(gv); const n = us.length * vs.length, a = new Float32Array(n * 3), j = new Uint8Array(n * 4), w = new Uint8Array(n * 4), ix = []; let k = 0; for (const v of vs) for (const u of us) { a[k * 3] = u; a[k * 3 + 1] = v; const s = (v * (gu + 1) + u) * 4; for (let e = 0; e < 4; e++) { j[k * 4 + e] = J0[s + e]; w[k * 4 + e] = W0[s + e]; } k++; } const U = us.length; for (let y = 0; y < vs.length - 1; y++) for (let x = 0; x < U - 1; x++) { const q = y * U + x; ix.push(q, q + 1, q + U, q + 1, q + U + 1, q + U); }
  const g = new THREE.InstancedBufferGeometry(); g.setAttribute('position', new THREE.BufferAttribute(a, 3)); g.setAttribute('aJ', new THREE.BufferAttribute(j, 4)); g.setAttribute('aW', new THREE.BufferAttribute(w, 4, true)); g.setIndex(ix); return lodInst(g);
}
function lodInst(g) { const a = new THREE.InstancedBufferAttribute(new Float32Array(RIGS), 1); a.setUsage(THREE.DynamicDrawUsage); g.setAttribute('iId', a); g.instanceCount = 0; g.boundingSphere = new THREE.Sphere(new THREE.Vector3(), 1e4); return g; }
function headPosTexture() { const c = Assets.ch, { gu, gv, h0, hs, heads } = c.m, P0 = c.get('hp'), w = gu + 1, h = (gv + 1) * heads.length, d = new Float32Array(w * h * 4); for (let i = 0, n = w * h; i < n; i++) for (let k = 0; k < 3; k++) d[i * 4 + k] = h0[k] + P0[i * 3 + k] / 65535 * hs[k]; const t = new THREE.DataTexture(d, w, h, THREE.RGBAFormat, THREE.FloatType); t.needsUpdate = true; return t; }
async function headTextures(S, aniso, onP) {                 // two array textures: colour detail + hair, and normals + cavity + eye mask
  const pk = openPack(await fetchBin(S > 512 ? 'heads_hi.bin' : 'heads_lo.bin', onP)), n = pk.m.n, A0 = new Uint8Array(S * S * 4 * n), B0 = new Uint8Array(S * S * 4 * n), cv = document.createElement('canvas'), g = cv.getContext('2d', { willReadFrequently: true }); const img = async (k) => { const e = pk.m.data[k], b = new Blob([new Uint8Array(pk.buf, pk.base + e.o, e.n)], { type: 'image/webp' }); if (window.createImageBitmap) { try { return await createImageBitmap(b, { colorSpaceConversion: 'none', premultiplyAlpha: 'none' }); } catch (x) { /* fall through to <img> */ } } const u = URL.createObjectURL(b), i = new Image(); i.src = u; await i.decode(); URL.revokeObjectURL(u); return i; };
  const px = (im, w, h) => { cv.width = w; cv.height = h; g.drawImage(im, 0, 0, w, h); if (im.close) im.close(); return g.getImageData(0, 0, w, h).data; }, ey = px(await img('eye'), S, S);
  for (let i = 0; i < n; i++) { const c = px(await img(`h${i}c`), S, S), q = px(await img(`h${i}g`), S * 2, S * 2), o = i * S * S * 4; for (let y = 0; y < S; y++) { const fy = S - 1 - y; for (let x = 0; x < S; x++) { const s = (y * S + x) * 4, d = o + (fy * S + x) * 4, a = (y * 2 * S + x) * 4, b = a + S * 4, e = ((y + S) * 2 * S + x) * 4, h = e + S * 4; A0[d] = c[s]; A0[d + 1] = c[s + 1]; A0[d + 2] = c[s + 2]; A0[d + 3] = q[h]; B0[d] = q[a]; B0[d + 1] = q[b]; B0[d + 2] = q[e]; B0[d + 3] = ey[s]; } } if (i % 3 === 2) await new Promise((r) => setTimeout(r, 0)); }
  return [A0, B0].map((d) => { const t = new THREE.DataArrayTexture(d, S, S, n); t.format = THREE.RGBAFormat; t.type = THREE.UnsignedByteType; t.minFilter = THREE.LinearMipmapLinearFilter; t.magFilter = THREE.LinearFilter; t.generateMipmaps = true; t.wrapS = THREE.RepeatWrapping; t.wrapT = THREE.ClampToEdgeWrapping; t.anisotropy = min(aniso, 8); t.needsUpdate = true; return t; });
}
/* Tileable cloth folds and knit: domain-warped ridged noise, stored as a normal map with a weave in the alpha channel. */
function makeCloth(S, aniso) {
  const H = new Float32Array(S * S), N0 = new Simplex(88), tn = (u, v, f) => { const a = u * TAU, b = v * TAU, r = f / TAU; return N0.n3(cos(a) * r + 9, sin(a) * r + cos(b) * r * 0.5, sin(b) * r); }; for (let y = 0; y < S; y++) for (let x = 0; x < S; x++) { const u = x / S, v = y / S, wx = tn(u, v, 1.6) * 0.09, wy = tn(v + 0.3, u, 1.6) * 0.09; const r1 = 1 - abs(tn(u + wx + v * 1, v * 1 + wy, 2.6)), r2 = 1 - abs(tn(u * 1 - v * 1 + wy, v + wx + 0.4, 3.6)); H[y * S + x] = r1 * r1 * r1 * 0.6 + r2 * r2 * 0.34 + tn(u, v, 5) * 0.1; }
  const o = new Uint8Array(S * S * 4), m = S - 1, at = (x, y) => H[(y & m) * S + (x & m)]; for (let y = 0; y < S; y++) for (let x = 0; x < S; x++) { const gx = (at(x + 1, y) - at(x - 1, y)) * S * 0.011, gy = (at(x, y + 1) - at(x, y - 1)) * S * 0.011, l = 1 / hypot(gx, gy, 1), i = (y * S + x) * 4; o[i] = (0.5 - gx * l * 0.5) * 255; o[i + 1] = (0.5 - gy * l * 0.5) * 255; o[i + 2] = clamp(at(x, y) * 0.9, 0, 1) * 255; o[i + 3] = 255; } return dataTex(o, S, S, { aniso });
}

/* ---- Shaders ---- */
const RIG_VERT = /* glsl */`
uniform highp sampler2D tBones; uniform float uTime; attribute vec4 aJ, aW; attribute float iId;
vec4 bt(int x){ return texelFetch(tBones, ivec2(x, int(iId + 0.5)), 0); }
void skinM(out vec4 a, out vec4 b, out vec4 c){ ivec4 j = ivec4(aJ + 0.5) * 3; a = bt(j.x) * aW.x + bt(j.y) * aW.y; b = bt(j.x + 1) * aW.x + bt(j.y + 1) * aW.y; c = bt(j.x + 2) * aW.x + bt(j.y + 2) * aW.y; if (aW.z > 0.001) { a += bt(j.z) * aW.z + bt(j.w) * aW.w; b += bt(j.z + 1) * aW.z + bt(j.w + 1) * aW.w; c += bt(j.z + 2) * aW.z + bt(j.w + 2) * aW.w; } }`;
const BODY_VERT = /* glsl */`
attribute vec4 aR; attribute float aAO; varying vec3 vRest; varying vec4 vReg; varying vec3 vMix; flat varying int vId;
float armOf(float j){ return ((j > 5.5 && j < 8.5) || (j > 9.5 && j < 12.5) || (j > 20.5 && j < 24.5)) ? 1.0 : 0.0; } float handOf(float j){ return (j > 7.5 && j < 8.5) || (j > 11.5 && j < 12.5) ? 1.0 : 0.0; }
vec3 bodyRest(out float arm, out float hand){
  arm = armOf(aJ.x) * aW.x + armOf(aJ.y) * aW.y + armOf(aJ.z) * aW.z + armOf(aJ.w) * aW.w; hand = handOf(aJ.x) * aW.x + handOf(aJ.y) * aW.y; vec3 p = position; vec4 s3 = bt(${SX + 3}), s6 = bt(${SX + 6}), s7 = bt(${SX + 7}); float gk = s3.w, sp = bt(${SX + 4}).w, bare = 1.0 - clamp(dot(aR, vec4(1.0)), 0.0, 1.0);
  p += normal * s6.w * (1.0 - hand) * (1.0 - aR.w); p += normal * gk * arm * bare * mix(0.007, 0.011, hand);
  float hem = aR.x * smoothstep(1.16, 0.95, p.y) * (1.0 - arm) + aR.y * smoothstep(0.80, 0.55, p.y) * 0.8 + aR.x * arm * smoothstep(1.36, 1.22, p.y) * 0.7, t = uTime * (8.0 + sp) + s7.w * 3.0; vec2 sw = normal.xz * (sin(p.y * 21.0 + t) * cos(p.x * 17.0 + t * 0.61) * 0.0105 + sin(p.y * 37.0 - t * 1.3 + p.x * 11.0) * 0.004); p.xz += sw * hem * clamp(sp * 0.16, 0.05, 1.0); p.z -= hem * clamp(sp, 0.0, 9.0) * 0.0019; return p; }`;
const HEAD_VERT = /* glsl */`
uniform highp sampler2D tHead; varying vec2 vHu; varying vec3 vTg, vNg; flat varying int vId; flat varying float vFace;
vec3 hq(float u, float v, float f){ return texelFetch(tHead, ivec2(int(u + 0.5), int(v + 0.5) + int(f + 0.5) * 85), 0).xyz; }
/* Columns run round the head with the nose at 48, rows run up it: chin 17, nose 39, brow 56, hairline 63. Only the face itself is blended, so hair, ears and skull keep their shape. */
vec3 hp(float u, float v, float f, vec4 m){
  vec3 p = hq(u, v, f); if (m.y < 0.01 || v < 8.5) return p; float a = abs(u - 48.0), w = (1.0 - smoothstep(13.0, 25.0, a)) * smoothstep(9.0, 17.0, v) * (1.0 - smoothstep(53.0, 62.0, v)); if (w > 0.0) p = mix(p, hq(u, v, floor(m.x)), w * m.y);
  float cut = fract(m.x) * 2.08 * smoothstep(55.0, 63.0, v); if (cut > 0.0) p = mix(p, hq(u, v, 6.0), cut);
  float jaw = smoothstep(9.0, 18.0, v) * (1.0 - smoothstep(26.0, 42.0, v)), nose = exp(-pow((a) / 3.2, 2.0) - pow((v - 39.0) / 5.0, 2.0)); p.x *= 1.0 + 0.055 * m.z * jaw + 0.022 * m.w; p.y -= 0.0035 * m.w * (1.0 - smoothstep(14.0, 30.0, v)) * smoothstep(9.0, 15.0, v); p.z += 0.0028 * m.z * nose; return p; }
void headAt(out vec3 p, out vec3 n){ float f = bt(${SX + 5}).w, u = position.x, v = position.y; vec4 m = bt(${SX + 9}); p = hp(u, v, f, m); float u0 = u < 0.5 ? 95.0 : u - 1.0, u1 = u > 95.5 ? 1.0 : u + 1.0; vec3 du = hp(u1, v, f, m) - hp(u0, v, f, m), dv = hp(u, min(v + 1.0, 84.0), f, m) - hp(u, max(v - 1.0, 0.0), f, m); n = v > 83.5 ? vec3(0.0, 1.0, 0.0) : normalize(cross(du, dv)); }`;
const RIG_LIGHT = /* glsl */`#include <lights_fragment_end>
        { vec3 Vd = normalize(vViewPosition); float nv = saturate(dot(normal, Vd)), fres = pow(1.0 - nv, 3.5); vec3 sss = mix(vec3(0.13), vec3(0.58, 0.2, 0.11), rigSkin), acc = vec3(0.0);
          #if NUM_DIR_LIGHTS > 0
          for (int i = 0; i < NUM_DIR_LIGHTS; i++) { vec3 L = directionalLights[i].direction; float nl = dot(normal, L); acc += directionalLights[i].color * (max(0.0, (nl + 0.45) / 1.45) - max(0.0, nl)) * sss + directionalLights[i].color * fres * saturate(0.5 - 0.5 * dot(Vd, L)) * mix(0.34, 0.2, rigSkin); }
          #endif
          reflectedLight.directDiffuse += acc * diffuseColor.rgb * RECIPROCAL_PI * rigAO + acc * fres * 0.012; reflectedLight.indirectDiffuse *= rigAO; reflectedLight.directDiffuse *= mix(1.0, rigAO, 0.45); reflectedLight.indirectSpecular *= rigAO; }`;
const VG = (j) => `vec3(${[0, 1, 2].map((k) => REST[j * 3 + k].toFixed(4)).join(', ')})`;
function bodyMaterial(Q, atlas, cloth, U) {
  const m = Q.tier > 0 ? new THREE.MeshStandardMaterial({ roughness: 0.75, metalness: 0, envMapIntensity: 0.6 }) : new THREE.MeshLambertMaterial(); m.defines = { ...(m.defines || {}), RIG_T: Q.tier };
  m.onBeforeCompile = (s) => {
    Object.assign(s.uniforms, U, { tShirt: { value: atlas }, tCloth: { value: cloth } }); s.vertexShader = s.vertexShader.replace('#include <common>', `#include <common>\n${RIG_VERT}\n${BODY_VERT}`).replace('#include <beginnormal_vertex>', 'vec4 r0, r1, r2; skinM(r0, r1, r2); float arm, hand; vec4 rp = vec4(bodyRest(arm, hand), 1.0); vec3 objectNormal = vec3(dot(r0.xyz, normal), dot(r1.xyz, normal), dot(r2.xyz, normal)); vRest = rp.xyz; vReg = aR; vMix = vec3(aAO, arm, hand); vId = int(iId + 0.5);').replace('#include <begin_vertex>', 'vec3 transformed = vec3(dot(r0, rp), dot(r1, rp), dot(r2, rp));');
    s.fragmentShader = s.fragmentShader.replace('#include <common>', `#include <common>
      uniform highp sampler2D tBones; uniform sampler2D tShirt, tCloth; varying vec3 vRest; varying vec4 vReg; varying vec3 vMix; flat varying int vId; float rigRough = 0.75, rigSkin = 0.0, rigAO = 1.0, rigFold = 0.0; vec2 rigN = vec2(0.0);
      vec4 st(int x){ return texelFetch(tBones, ivec2(${SX} + x, vId), 0); }
      float bandy(float v, float a, float b){ float w = fwidth(v) + 1e-4; return smoothstep(a - w, a + w, v) * (1.0 - smoothstep(b - w, b + w, v)); }
      float hz(vec3 p){ return sin(p.x * 61.0 + sin(p.y * 47.0) * 1.7) * sin(p.y * 53.0 + sin(p.z * 71.0) * 1.3) * sin(p.z * 67.0 + p.x * 23.0); }
      float edge(float a, float b){ float d = a - b, w = fwidth(d) * 0.75 + 1e-4; return smoothstep(-w, w, d); }
      vec2 gDx, gDy; vec4 cell(float id, vec2 u, float sc){ vec2 c = vec2(mod(id, ${SA.cols}.0), ${SA.rows - 1}.0 - floor(id / ${SA.cols}.0)), n = vec2(${SA.cols}.0, ${SA.rows}.0); return textureGrad(tShirt, (c + clamp(u, 0.01, 0.99)) / n, gDx * sc / n, gDy * sc / n); }
      vec3 kit(){ gDx = dFdx(vRest.xy); gDy = dFdy(vRest.xy);
        vec3 p = vRest; vec4 k0 = st(0), k1 = st(1), k2 = st(2), k3 = st(3), sk = st(4), k6 = st(6); float bare = 1.0 - clamp(dot(vReg, vec4(1.0)), 0.0, 1.0), gk = k3.w, arm = vMix.y, hand = vMix.z; bool back = p.z < 0.0;
        /* shirt */
        vec3 cs = k0.rgb; float pat = k0.w, m = 0.0, x = p.x, w, slv = smoothstep(0.45, 0.7, arm);
        if (pat < 0.5) m = 0.0; else if (pat < 1.5) { float f = abs(fract(x / 0.092) - 0.5) * 2.0; w = fwidth(x) / 0.092 * 2.0 + 1e-3; m = smoothstep(0.5 - w, 0.5 + w, f) * (1.0 - slv) * (back ? step(0.13, abs(x)) : 1.0); } else if (pat < 2.5) { float f = abs(fract((p.y - 0.02) / 0.13) - 0.5) * 2.0; w = fwidth(p.y) / 0.13 * 2.0 + 1e-3; m = smoothstep(0.5 - w, 0.5 + w, f) * (back ? step(0.145, abs(x)) + slv : 1.0); } else if (pat < 3.5) m = bandy(x * (back ? -1.0 : 1.0) + (p.y - 1.22) * 0.72, -0.05, 0.05) * (1.0 - slv); else if (pat < 4.5) { w = fwidth(x) + 1e-4; m = smoothstep(-w, w, x); } else if (pat < 5.5) m = slv; else if (pat < 6.5) m = bandy(p.y, 1.2, 1.3) * (1.0 - slv * 0.0); else m = smoothstep(1.42, 0.95, p.y) * 0.9;
        float rim = vReg.x - bare, trim = (1.0 - smoothstep(0.34, 0.40, rim)) * (step(1.40, p.y) + step(0.6, arm)); cs = mix(cs, k1.rgb, clamp(m, 0.0, 1.0)); cs = mix(cs, pat > 4.5 && pat < 5.5 ? k0.rgb : k1.rgb, clamp(trim, 0.0, 1.0));
        if (slv < 0.5) { vec4 t = vec4(0.0); if (back) { vec2 u = vec2(0.5 - p.x / 0.32, (p.y - 1.075) / 0.36); if (u.y > 0.0 && u.y < 1.0 && abs(u.x - 0.5) < 0.5) t = cell(k1.w, u, 3.1) * smoothstep(0.0, 0.02, min(min(u.x, 1.0 - u.x), min(u.y, 1.0 - u.y))); } else { vec2 u = vec2(0.5 + p.x / 0.31, (p.y - 1.075) / 0.36); if (u.y > 0.0 && u.y < 1.0 && abs(u.x - 0.5) < 0.5) t = cell(k2.w, u, 3.1) * smoothstep(0.0, 0.02, min(min(u.x, 1.0 - u.x), min(u.y, 1.0 - u.y))); } cs = mix(cs, t.rgb / max(t.a, 0.02), t.a); }
        /* captain's armband: left upper arm, light on a dark sleeve and dark on a light one */
        if (st(8).z > 0.5 && p.x > 0.0 && arm > 0.4) { vec3 q = p - ${VG(J.uL)}, d = ${VG(J.fL)} - ${VG(J.uL)}; float t = dot(q, d) / dot(d, d), lum = dot(cs, vec3(0.3, 0.6, 0.1)); vec3 ab = lum > 0.22 ? vec3(0.012, 0.02, 0.09) : vec3(0.86, 0.66, 0.05); cs = mix(cs, ab, bandy(t, 0.30, 0.50)); cs = mix(cs, lum > 0.22 ? vec3(0.75) : vec3(0.02), bandy(t, 0.385, 0.415)); }
        /* shorts, socks, boots, skin */
        vec3 ch = mix(k2.rgb, mix(k0.rgb, k1.rgb, step(0.6, dot(k2.rgb, vec3(0.33)))), bandy(p.z, -0.014, 0.014) * smoothstep(0.12, 0.14, abs(p.x)) * 0.9); if (!back && abs(p.x + 0.105) < 0.043 && p.y > 0.625 && p.y < 0.72) { vec4 t = cell(k1.w, vec2(0.5 + (p.x + 0.105) / 0.086 * 0.8, 0.03 + (p.y - 0.625) / 0.095 * 0.72), 9.0); ch = mix(ch, mix(vec3(0.95), vec3(0.04), step(0.4, dot(k2.rgb, vec3(0.33)))), t.a); }
        vec3 co = mix(k3.rgb, k1.rgb, bandy(p.y, 0.385, 0.397) + bandy(p.y, 0.362, 0.372)); vec3 cb = k6.rgb; cb = mix(cb, vec3(0.92), bandy(p.y - (p.z - 0.05) * 0.16, 0.034, 0.041) * step(0.028, abs(abs(p.x) - 0.09)) * 0.85); float la = bandy(p.z, 0.05, 0.13) * step(abs(abs(p.x) - 0.088), 0.013) * step(0.05, p.y) * step(0.5, fract(p.z * 78.0)); cb = mix(cb, vec3(0.88), la * 0.75); cb = mix(cb, vec3(0.045), 1.0 - smoothstep(0.012, 0.017, p.y));
        vec3 c4 = sk.rgb * (0.94 + 0.09 * hz(p * 0.7)) * mix(vec3(1.0), vec3(1.05, 0.93, 0.9), smoothstep(0.05, 0.0, abs(p.y - 0.505)) * 0.6); float glv = smoothstep(0.35, 0.6, hand) * gk, lng = gk * smoothstep(0.35, 0.6, arm) * (1.0 - glv); c4 = mix(c4, mix(k0.rgb, k1.rgb, step(0.5, fract(p.y * 3.1)) * 0.0), lng); c4 = mix(c4, st(7).rgb * (0.86 + 0.14 * step(0.2, sin(p.y * 150.0))), glv);
        float m1 = max(max(vReg.y, vReg.z), max(vReg.w, bare)), wS = edge(vReg.x, m1), wH = edge(vReg.y, max(max(vReg.x, vReg.z), max(vReg.w, bare))), wK = edge(vReg.z, max(max(vReg.x, vReg.y), max(vReg.w, bare))), wB = edge(vReg.w, max(max(vReg.x, vReg.y), max(vReg.z, bare))), wN = clamp(1.0 - wS - wH - wK - wB, 0.0, 1.0); vec3 c = cs * wS + ch * wH + co * wK + cb * wB + c4 * wN;
        float fab = wS + wH + wN * lng; rigSkin = wN * (1.0 - glv) * (1.0 - lng); rigRough = mix(0.8, 0.5, rigSkin); rigRough = mix(rigRough, 0.3, wB); rigRough = mix(rigRough, 0.55, wN * glv); rigFold = fab + wK * 0.3; float lip = 1.0 - (1.0 - smoothstep(0.0, 0.30, abs(rim))) * step(rim, 0.0) * step(0.2, vReg.x) * 0.5; rigAO = mix(0.3, 1.0, vMix.x) * lip;
        #if RIG_T > 0
          vec2 q = abs(vRest.x) * 1.0 < 0.02 ? vRest.xy : vRest.xy; vec3 f = texture2D(tCloth, vec2(p.x + p.z * 0.7, p.y) * vec2(2.3, 1.7) + (back ? 0.37 : 0.0)).rgb; rigN = (f.rg - 0.5) * 2.0 * rigFold * (0.55 + 0.45 * smoothstep(1.35, 1.0, p.y)); c *= mix(1.0, 0.78 + 0.34 * f.b, rigFold * 0.75);
        #endif
        float wet = sk.w * 0.0 + st(8).x; if (wet > 0.01) { float d = smoothstep(0.85, 0.1, p.y) * wet * (0.45 + 0.75 * hz(p * 0.55 + 3.0)); c = mix(c, vec3(0.05, 0.037, 0.02), clamp(d, 0.0, 0.8)); }
        return c; }`)
      .replace('#include <map_fragment>', 'diffuseColor.rgb = kit();').replace('#include <roughnessmap_fragment>', 'float roughnessFactor = rigRough;')
      .replace('#include <normal_fragment_maps>', `#if RIG_T > 0
        { vec3 dpx = dFdx(-vViewPosition), dpy = dFdy(-vViewPosition); vec2 dux = dFdx(vRest.xy), duy = dFdy(vRest.xy); float det = dux.x * duy.y - duy.x * dux.y; if (abs(det) > 1e-14) { vec3 tu = (dpx * duy.y - dpy * dux.y) / det, tv = (dpy * dux.x - dpx * duy.x) / det; float lu = length(tu), lv = length(tv); if (lu < 6.0 && lv < 6.0) { tu /= lu; tv /= lv; vec2 k = rigN * 0.62; float wv = smoothstep(7.0, 2.5, vViewPosition.z) * rigFold; k += vec2(sin(vRest.x * 1900.0), sin(vRest.y * 1900.0)) * 0.06 * wv; normal = normalize(normal + tu * k.x + tv * k.y); } } }
      #endif`).replace('#include <lights_fragment_end>', RIG_LIGHT);
  }; m.customProgramCacheKey = () => 'body3' + Q.tier; return m;
}
function headMaterial(Q, tex, U) {
  const m = Q.tier > 0 ? new THREE.MeshStandardMaterial({ roughness: 0.5, metalness: 0, envMapIntensity: 0.6 }) : new THREE.MeshLambertMaterial(); m.defines = { ...(m.defines || {}), RIG_T: Q.tier };
  m.onBeforeCompile = (s) => {
    Object.assign(s.uniforms, U, { tHC: { value: tex[0] }, tHN: { value: tex[1] } }); s.vertexShader = s.vertexShader.replace('#include <common>', `#include <common>\n${RIG_VERT}\n${HEAD_VERT}`).replace('#include <beginnormal_vertex>', 'vec4 r0, r1, r2; skinM(r0, r1, r2); vec3 hP, hN; headAt(hP, hN); vec4 rp = vec4(hP, 1.0); vec3 objectNormal = vec3(dot(r0.xyz, hN), dot(r1.xyz, hN), dot(r2.xyz, hN)); vHu = position.xy / vec2(96.0, 84.0); vId = int(iId + 0.5); vFace = bt(' + (SX + 5) + ').w; { vec3 tg = normalize(vec3(hN.z, 0.0001, -hN.x)); vTg = normalize((modelViewMatrix * vec4(dot(r0.xyz, tg), dot(r1.xyz, tg), dot(r2.xyz, tg), 0.0)).xyz); }').replace('#include <begin_vertex>', 'vec3 transformed = vec3(dot(r0, rp), dot(r1, rp), dot(r2, rp));');
    s.fragmentShader = s.fragmentShader.replace('#include <common>', `#include <common>
      precision highp sampler2DArray; uniform highp sampler2D tBones; uniform sampler2DArray tHC, tHN; varying vec2 vHu; varying vec3 vTg; flat varying int vId; flat varying float vFace; float rigSkin = 1.0, rigAO = 1.0, rigRough = 0.5; vec4 gHN;
      vec4 st(int x){ return texelFetch(tBones, ivec2(${SX} + x, vId), 0); }`)
      .replace('#include <map_fragment>', `{ vec3 uv = vec3(vHu, vFace); vec4 t = texture(tHC, uv), mx = st(9); gHN = texture(tHN, uv); { vec2 q = vHu * vec2(96.0, 84.0); float w = mx.y * (1.0 - smoothstep(13.0, 24.0, abs(q.x - 48.0))) * smoothstep(9.0, 16.0, q.y) * (1.0 - smoothstep(55.0, 62.0, q.y)); vec3 u2 = vec3(vHu, floor(mx.x)); t = mix(t, texture(tHC, u2), w);
        #if RIG_T > 1
        gHN.rgb = mix(gHN.rgb, texture(tHN, u2).rgb, w);
        #endif
      } vec3 d = pow(t.rgb, vec3(2.2)) * 2.0, sk = st(4).rgb, ha = st(5).rgb; float hr = t.a, ey = gHN.a; vec3 c = d * mix(sk, ha, hr); c = mix(c, d * 0.5, ey); diffuseColor.rgb = c; rigSkin = (1.0 - hr) * (1.0 - ey); rigAO = gHN.b * mix(0.62, 1.0, smoothstep(0.02, 0.2, vHu.y)); rigRough = mix(mix(0.47, 0.6, hr), 0.12, ey); float sw = st(8).y; rigRough -= sw * 0.12 * rigSkin; }`)
      .replace('#include <roughnessmap_fragment>', 'float roughnessFactor = rigRough;').replace('#include <normal_fragment_maps>', `{ vec2 k = (gHN.rg - 0.50196) * 2.0; vec3 T = normalize(vTg - normal * dot(vTg, normal)), B = cross(normal, T); normal = normalize(T * k.x + B * k.y + normal * sqrt(max(0.04, 1.0 - dot(k, k)))); }`).replace('#include <lights_fragment_end>', RIG_LIGHT);
  }; m.customProgramCacheKey = () => 'head4' + Q.tier; return m;
}
function rigDepth(U, head) { const m = new THREE.MeshDepthMaterial({ depthPacking: THREE.RGBADepthPacking }); m.onBeforeCompile = (s) => { Object.assign(s.uniforms, U); s.vertexShader = s.vertexShader.replace('#include <common>', `#include <common>\n${RIG_VERT}\n${head ? '' : 'attribute vec4 aR;'}\n${head ? HEAD_VERT.replace('varying vec2 vHu; varying vec3 vTg, vNg; flat varying int vId; flat varying float vFace;', '') : ''}`).replace('#include <begin_vertex>', `vec4 r0, r1, r2; skinM(r0, r1, r2); ${head ? 'vec3 hP, hN; headAt(hP, hN); vec4 rp = vec4(hP, 1.0);' : 'vec4 rp = vec4(position + normal * (min(bt(' + (SX + 6) + ').w, 0.0) - 0.0015) * (1.0 - aR.w), 1.0);'} vec3 transformed = vec3(dot(r0, rp), dot(r1, rp), dot(r2, rp));`); }; m.customProgramCacheKey = () => 'rd3' + (head ? 'h' : 'b'); return m; }

/* The squad as drawable objects: three detail levels, re-sorted every frame by on-screen size. */
class Squad {
  constructor(sc, Q, atlas, tex, U) {
    U.tHead = { value: this.hp = headPosTexture() }; this.cloth = makeCloth(256, Q.aniso); this.lv = Q.lodSet; const bm = bodyMaterial(Q, atlas, this.cloth, U), hm = headMaterial(Q, tex, U), bd = rigDepth(U, false), hd = rigDepth(U, true); this.b = this.lv.map((l) => this.mk(sc, bodyGeometry(l), bm, bd)); this.h = this.lv.map((l) => this.mk(sc, headGeometry([1, 2, 4][l]), hm, hd)); this.n = new Int32Array(3);
  }
  mk(sc, g, m, d) { const o = new THREE.Mesh(g, m); o.customDepthMaterial = d; o.castShadow = o.receiveShadow = true; o.frustumCulled = false; sc.add(o); return o; }
  sort(cam, D, h) { const n = this.n; n.fill(0); const f = h / (2 * Math.tan(cam.fov * PI / 360)), L = this.lv.length; for (const p of M.all) { if (p.out || p.gone) continue; const o = p.id * ROW * 4, x = D[o + 1] + D[o + 3] - cam.position.x, y = D[o + 5] + D[o + 7] - cam.position.y, z = D[o + 9] + D[o + 11] - cam.position.z, px = 1.8 * f / max(0.5, hypot(x, y, z)); let l = px > 230 ? 0 : px > 88 ? 1 : 2; l = clamp(l - (3 - L), 0, L - 1); if (L === 2 && px > 88) l = 0; this.b[l].geometry.attributes.iId.array[n[l]] = this.h[l].geometry.attributes.iId.array[n[l]] = p.id; n[l]++; } for (let l = 0; l < L; l++) for (const m of [this.b[l], this.h[l]]) { m.geometry.instanceCount = n[l]; m.visible = n[l] > 0; m.geometry.attributes.iId.needsUpdate = true; } }
}
/* ============================================================
   11. RENDERER: device tiers, materials, shadows, particles, post-processing
   ============================================================ */
const IS_TOUCH = matchMedia('(pointer: coarse)').matches || /[?&]touch/.test(location.search);
const TIER = ['low', 'medium', 'high', 'ultra'];
const store = { get(k, d) { try { const v = localStorage.getItem('fl90_' + k); return v === null ? d : JSON.parse(v); } catch (e) { return d; } }, set(k, v) { try { localStorage.setItem('fl90_' + k, JSON.stringify(v)); } catch (e) { /* private mode */ } } };
const QBASE = [
  { tier: 0, lodSet: [2], headS: 512, blades: 0, dof: 0, dpr: 1.25, shadow: 1024, sb: 0, sf: 4, post: false, beams: 0, crowd: 0.6, macro: 1536, detail: 256, lod: 0, lodNear: 0, parts: 240, aniso: 2, lights: 1, atlas: 96, msaa: 0 },
  { tier: 1, lodSet: [1, 2], headS: 512, blades: 0, dof: 0, dpr: 1.35, shadow: 1024, sb: 0, sf: 7, post: true, beams: 2, crowd: 0.78, macro: 2048, detail: 512, lod: 0, lodNear: 1, parts: 420, aniso: 4, lights: 2, atlas: 128, msaa: 2 },
  { tier: 2, lodSet: [0, 1, 2], headS: 1024, blades: 12000, dof: 1, dpr: 1.6, shadow: 2048, sb: 7, sf: 9, post: true, beams: 2, crowd: 0.92, macro: 2048, detail: 512, lod: 1, lodNear: 1, parts: 700, aniso: 8, lights: 4, atlas: 192, msaa: 4 },
  { tier: 3, lodSet: [0, 1, 2], headS: 1024, blades: 34000, dof: 1, dpr: 2, shadow: 3072, sb: 12, sf: 18, post: true, beams: 2, crowd: 1, macro: 3072, detail: 1024, lod: 1, lodNear: 2, parts: 1100, aniso: 16, lights: 4, atlas: 256, msaa: 4 },
];
/* Default tier: GPU name first, then a short shader benchmark for unknown chips, then memory and core limits. */
function tierFromGPU(n) {
  const s = n.toLowerCase(); let m; if (/swiftshader|llvmpipe|software|basic render/.test(s)) return 0;
  if ((m = s.match(/adreno[^0-9]*(\d{3})/))) { const v = +m[1]; return v >= 800 ? (v >= 825 ? 2 : 1) : v >= 700 ? (v >= 725 ? 2 : v >= 710 ? 1 : 0) : v >= 640 ? 2 : v >= 616 ? 1 : 0; } if ((m = s.match(/mali-g(\d+)/))) { const v = +m[1]; return v >= 710 || (v >= 77 && v < 100) ? 2 : v >= 600 || (v >= 68 && v < 100) ? 1 : 0; }
  if (/mali-t|mali-4|powervr|sgx|vivante|videocore/.test(s)) return 0; if (/xclipse|immortalis/.test(s)) return 2; if (/apple m\d/.test(s)) return 3; if (/apple/.test(s)) return 2;
  if (/rtx|gtx 1[06-9]|radeon rx|radeon pro|arc a/.test(s)) return 3; if (/geforce|radeon|nvidia/.test(s)) return 2; if (/iris|intel/.test(s)) return 1; return -1;
}
function probeHardware() {
  const c0 = store.get('hw3', null); if (c0 && c0.ua === navigator.userAgent) return c0; const out = { ua: navigator.userAgent, gpu: 'unknown', score: 0, hf: 2 };
  try {
    const cv = document.createElement('canvas'); cv.width = cv.height = 8; const gl = cv.getContext('webgl2', { antialias: false, powerPreference: 'high-performance' }); if (!gl) return out; const x = gl.getExtension('WEBGL_debug_renderer_info'); out.gpu = String((x && gl.getParameter(x.UNMASKED_RENDERER_WEBGL)) || gl.getParameter(gl.RENDERER));
    const sh = (t, s) => { const o = gl.createShader(t); gl.shaderSource(o, s); gl.compileShader(o); return o; }, pr = gl.createProgram(); gl.attachShader(pr, sh(gl.VERTEX_SHADER, '#version 300 es\nin vec2 p; void main(){ gl_Position = vec4(p, 0.0, 1.0); }')); gl.attachShader(pr, sh(gl.FRAGMENT_SHADER, '#version 300 es\nprecision highp float; out vec4 o; uniform float u; void main(){ vec2 q = gl_FragCoord.xy * 0.01 + u; float a = 0.0; for (int i = 0; i < 64; i++) { q = fract(q * 1.731 + vec2(0.123, 0.456)) + sin(q.yx * 3.1 + a); a += dot(q, q) * 0.01; } o = vec4(fract(a), q, 1.0); }')); gl.bindAttribLocation(pr, 0, 'p'); gl.linkProgram(pr); gl.useProgram(pr);
    gl.bindBuffer(gl.ARRAY_BUFFER, gl.createBuffer()); gl.bufferData(gl.ARRAY_BUFFER, new Float32Array([-1, -1, 3, -1, -1, 3]), gl.STATIC_DRAW); gl.enableVertexAttribArray(0); gl.vertexAttribPointer(0, 2, gl.FLOAT, false, 0, 0); const S = 1024, tx = gl.createTexture(); gl.bindTexture(gl.TEXTURE_2D, tx); gl.texStorage2D(gl.TEXTURE_2D, 1, gl.RGBA8, S, S); gl.bindFramebuffer(gl.FRAMEBUFFER, gl.createFramebuffer()); gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.TEXTURE_2D, tx, 0); gl.viewport(0, 0, S, S);
    const px = new Uint8Array(4), ul = gl.getUniformLocation(pr, 'u'), run = (n) => { for (let i = 0; i < n; i++) { gl.uniform1f(ul, i * 0.37); gl.drawArrays(gl.TRIANGLES, 0, 3); } gl.readPixels(0, 0, 1, 1, gl.RGBA, gl.UNSIGNED_BYTE, px); }; run(2); let best = 1e9; for (let k = 0; k < 5; k++) { const t = performance.now(); run(8); best = min(best, performance.now() - t); if (best > 40) break; } out.score = Math.round(S * S * 8 / max(best, 0.05) / 1000); /* HDR buffers: 2 = usable with antialiasing, 1 = without, 0 = not at all. Some older phone GPUs report WebGL 2 but cannot draw into half-float targets. */
    { const e1 = gl.getExtension('EXT_color_buffer_float'), e2 = gl.getExtension('EXT_color_buffer_half_float'); const fb = gl.createFramebuffer(), good = () => gl.checkFramebufferStatus(gl.FRAMEBUFFER) === gl.FRAMEBUFFER_COMPLETE; gl.bindFramebuffer(gl.FRAMEBUFFER, fb); const t2 = gl.createTexture(); gl.bindTexture(gl.TEXTURE_2D, t2); gl.texStorage2D(gl.TEXTURE_2D, 1, gl.RGBA16F, 16, 16); gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.TEXTURE_2D, t2, 0); out.hf = (e1 || e2) && good() ? 1 : 0;
      if (out.hf) { while (gl.getError()); const rb = gl.createRenderbuffer(), db = gl.createRenderbuffer(); gl.bindRenderbuffer(gl.RENDERBUFFER, rb); gl.renderbufferStorageMultisample(gl.RENDERBUFFER, 2, gl.RGBA16F, 16, 16); gl.framebufferRenderbuffer(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.RENDERBUFFER, rb); gl.bindRenderbuffer(gl.RENDERBUFFER, db); gl.renderbufferStorageMultisample(gl.RENDERBUFFER, 2, gl.DEPTH_COMPONENT24, 16, 16); gl.framebufferRenderbuffer(gl.FRAMEBUFFER, gl.DEPTH_ATTACHMENT, gl.RENDERBUFFER, db); if (good() && !gl.getError()) out.hf = 2; } }
    const le = gl.getExtension('WEBGL_lose_context'); if (le) le.loseContext();
  } catch (e) { console.warn('[hw] probe failed', e); }
  store.set('hw3', out); return out;
}
const HW = probeHardware();
const HW_TIER = (() => { const mem = navigator.deviceMemory || (IS_TOUCH ? 4 : 8), cores = navigator.hardwareConcurrency || 4, nm = tierFromGPU(HW.gpu), be = HW.score <= 0 ? -1 : HW.score >= 7000 ? 3 : HW.score >= 1800 ? 2 : HW.score >= 350 ? 1 : 0; let t = nm >= 0 ? (be >= 0 ? min(nm, be + 1) : nm) : be >= 0 ? be : 1; if (mem <= 2 || cores <= 2 || HW.hf === 0) t = 0; else if (mem <= 3 || cores <= 4) t = min(t, 1); if (IS_TOUCH) t = min(t, 2); return t; })();
const CFG = Object.assign({ quality: 'auto', fps: 'auto', bloom: true, dof: 1, mblur: true, beams: true, shadows: true, crowd: true, parts: true, drs: true, showFps: false, vol: 0.8, mute: false, comm: true, cvol: 1, capt: false, ends: 'draw', keys: 'auto', pad: 'fifa', home: 0, away: 1, diff: 1, mins: 6, formH: '4-3-3', formA: '4-2-3-1', cam: 0, mode: 11, side: 0, rain: false, vib: true, scenes: true, music: true, mvol: 0.6, crv: 1 }, store.get('cfg', {}));
CFG.dof = CFG.dof === true ? 1 : +CFG.dof || 0;                                    // it used to be on or off
{ const m = location.search.match(/[?&]q=(low|medium|high|ultra)/); if (m) CFG.quality = m[1]; }
const saveCfg = () => store.set('cfg', CFG);
const resolveQ = () => { const i = HW.hf === 0 ? 0 : CFG.quality === 'auto' ? HW_TIER : TIER.indexOf(CFG.quality), q = { ...QBASE[clamp(i, 0, 3)] }; if (HW.hf === 1) q.msaa = 0; if (IS_TOUCH) { q.macro = min(q.macro, 2048); q.dpr = [1.35, 1.65, 2, 2.2][q.tier]; q.msaa = min(q.msaa, 2); q.headS = 512; } return q; };

const SHADOW_SRC = THREE.ShaderChunk.shadowmap_pars_fragment, SHADOW_RANGE = 170;
/* Percentage-closer soft shadows: blocker search, then a Poisson-disk filter whose width follows blocker distance.
   shadowRadius carries penumbra texels per metre so the softness stays physical when the shadow frustum is resized. */
function installPCSS(sb, sf) {
  const D = [[-.326, -.406], [-.84, -.074], [-.696, .457], [-.203, .621], [.962, -.195], [.473, -.48], [.519, .767], [.185, -.893], [.507, .064], [.896, .412], [-.322, -.933], [-.792, -.598], [.02, .14], [-.45, .08], [.3, -.2], [-.12, -.62], [.66, -.72], [-.55, .82]].slice(0, max(sb, sf));
  const f = `
  const vec2 PD[${D.length}] = vec2[${D.length}](${D.map((d) => `vec2(${d[0].toFixed(3)}, ${d[1].toFixed(3)})`).join(', ')});
  float softShadow(sampler2D m, vec2 sz, float ppm, vec4 c) {
    vec2 tx = 1.0 / sz; float a = fract(52.9829189 * fract(dot(gl_FragCoord.xy, vec2(0.06711056, 0.00583715)))) * 6.2831853, s = sin(a), q = cos(a); mat2 R = mat2(q, s, -s, q); float pen = max(ppm * 0.09, 1.0);
    ${sb ? `float bs = 0.0, bn = 0.0; float sr = clamp(ppm * 0.2, 1.5, 9.0); for (int i = 0; i < ${sb}; i++) { float d = unpackRGBAToDepth(texture2D(m, c.xy + R * PD[i] * tx * sr)); if (d < c.z) { bs += d; bn += 1.0; } } if (bn < 0.5) return 1.0; pen = clamp((c.z - bs / bn) * ${SHADOW_RANGE.toFixed(1)} * 0.075 * ppm, 1.0, 11.0);` : ''}
    float r = 0.0; for (int i = 0; i < ${sf}; i++) r += texture2DCompare(m, c.xy + R * PD[i] * tx * pen, c.z); return r / ${sf}.0;
  }
  float getShadow(`;
  THREE.ShaderChunk.shadowmap_pars_fragment = SHADOW_SRC.replace('float getShadow(', f).replace('#if defined( SHADOWMAP_TYPE_PCF )', '#if defined( SHADOWMAP_TYPE_PCF )\n return softShadow(shadowMap, shadowMapSize, shadowRadius, shadowCoord);\n');
}

/* A substitute borrows the shirt cell and the skeleton of the man he replaces, so only those two need refreshing. */
function reskin(p) { if (!Gfx.atlas) return; drawShirt(Gfx.atlas.image.getContext('2d'), p, Gfx.Q.atlas); Gfx.atlas.needsUpdate = true; writeRigStatics(Gfx.D, [p]); p.an = null; }
const Gfx = { ready: false, r: null, bones: null, q: null, scale: 1, near: false, rad: 0, radC: null, shake: 0, fade: 0 };

function pitchMaterial(Q, macro, turf, led) {
  const U = Gfx.pU = { uMacro: { value: macro }, uDet: { value: turf.det }, uCol: { value: turf.col }, uSpan: { value: new THREE.Vector2(macro.userData.sx, macro.userData.sz) }, uLed: { value: led.tex }, uLedO: { value: led.off }, uWet: { value: 1 }, uBd: { value: new THREE.Vector2(P.L / 2 + BOARD.x, P.W / 2 + BOARD.z) }, uTm: { value: 0 }, uRain: { value: 0 } };
  const m = Q.tier > 0 ? new THREE.MeshStandardMaterial({ roughness: 1, metalness: 0, envMapIntensity: 0.6 }) : new THREE.MeshLambertMaterial(); m.defines = { ...(m.defines || {}), PT: Q.tier };
  m.onBeforeCompile = (s) => {
    Object.assign(s.uniforms, U); s.vertexShader = s.vertexShader.replace('#include <common>', '#include <common>\nvarying vec3 vWp;').replace('#include <begin_vertex>', '#include <begin_vertex>\nvWp = (modelMatrix * vec4(position, 1.0)).xyz;');
    s.fragmentShader = s.fragmentShader.replace('#include <common>', `#include <common>
      uniform sampler2D uMacro, uDet, uCol, uLed; uniform vec2 uSpan, uBd; uniform vec3 uLedO; uniform float uWet, uTm, uRain; varying vec3 vWp; vec4 gMac, gDet; float gLine, gRough, gStr; vec2 gN;
      float cov(float d, float hw, float f){ float w = max(hw, f * 0.34); return clamp((w - abs(d)) / f + 0.5, 0.0, 1.0) * min(1.0, 0.25 + 0.75 * hw / w); }
      float marks(vec2 w, float j){                              // every line on the pitch as an exact distance, so chalk stays unbroken from any camera
        vec2 a = abs(w), f = max(fwidth(w), vec2(0.004)); float fr = length(f) * 0.75, H = 0.06 + j, m = 0.0; const float HL = ${(P.L / 2 - 0.06).toFixed(3)}, HW = ${(P.W / 2 - 0.06).toFixed(3)}, BX = ${(P.L / 2 - P.box + 0.06).toFixed(3)}, BW = ${(P.boxW / 2 - 0.06).toFixed(3)}, SX = ${(P.L / 2 - P.six + 0.06).toFixed(3)}, SW = ${(P.sixW / 2 - 0.06).toFixed(3)}, R = ${(P.circ - 0.06).toFixed(3)}, PX = ${(P.L / 2 - P.pen).toFixed(3)};
        float ix = 1.0 - clamp((a.x - HL - 0.06) / f.x + 0.5, 0.0, 1.0), iz = 1.0 - clamp((a.y - HW - 0.06) / f.y + 0.5, 0.0, 1.0);
        m = max(m, cov(a.y - HW, H, f.y) * ix); m = max(m, cov(a.x - HL, H, f.x) * iz); m = max(m, cov(w.x, H, f.x) * iz); float r = length(w); m = max(m, cov(r - R, H, fr)); m = max(m, cov(r, 0.11 + j, fr));
        if (a.x > BX - 7.0) { float gx = step(BX - 0.06, a.x) * ix, gz = step(a.y, BW + 0.06), hx = step(SX - 0.06, a.x) * ix, hz = step(a.y, SW + 0.06); m = max(m, cov(a.y - BW, H, f.y) * gx); m = max(m, cov(a.x - BX, H, f.x) * gz); m = max(m, cov(a.y - SW, H, f.y) * hx); m = max(m, cov(a.x - SX, H, f.x) * hz); float rp = length(vec2(a.x - PX, w.y)); m = max(m, cov(rp, 0.1 + j, fr)); m = max(m, cov(rp - R, H, fr) * step(a.x, BX)); m = max(m, cov(length(a - vec2(HL, HW)) - 0.94, H, fr) * step(a.x, HL) * step(a.y, HW)); }
        return m;
      }
      void turf(inout vec3 c){
        vec2 w = vWp.xz; gMac = texture2D(uMacro, w / uSpan + 0.5); vec3 V = cameraPosition - vWp; float dist = length(V); V /= dist; float fade = smoothstep(62.0, 7.0, dist);
        vec3 ph = texture2D(uCol, w * 0.71).rgb * 4.0, pm = texture2D(uCol, w.yx * 0.093 + 0.31).rgb * 4.0;      // the lawn photo twice: blades close up, clumps from the stand
        #if PT > 0
          gDet = texture2D(uDet, w * 0.71);
        #else
          gDet = vec4(0.5, 0.5, dot(ph, vec3(0.1, 0.12, 0.02)), 0.72);
        #endif
        #if PT > 1
          ph = mix(ph, texture2D(uCol, w.yx * 0.263 + 0.17).rgb * 4.0, 0.3); gDet.rg = mix(gDet.rg, texture2D(uDet, w.yx * 0.263 + 0.17).rg, 0.3);
        #endif
        gStr = (gMac.b - 0.5) * 2.0; float mow = gStr * (0.7 + 0.45 * V.z * V.z + 0.2 * V.x), tone = gMac.a - 0.5, bl = clamp(gDet.b, 0.0, 1.0);
        c = vec3(0.0640, 0.1330, 0.0265) * mix(vec3(0.84, 0.905, 0.90), vec3(1.16, 1.095, 1.06), clamp(0.5 + 0.5 * mow, 0.0, 1.0)); c *= 1.0 + tone * 0.34; c = mix(c, c * vec3(1.3, 1.03, 0.72), clamp(tone * 1.2, 0.0, 0.45));
        c *= mix(vec3(1.0), ph, 0.94) * mix(vec3(1.0), pm, 0.52 - 0.3 * fade);
        float mud = clamp(gMac.g * 1.25 - 0.06 + (bl - 0.5) * 0.6 * gMac.g, 0.0, 1.0); mud = smoothstep(0.12, 0.85, mud); vec3 mc = mix(vec3(0.05, 0.038, 0.018), vec3(0.115, 0.094, 0.044), bl) * mix(vec3(1.0), pm, 0.4); c = mix(c, mc, mud * 0.8);
        gLine = marks(w, (bl - 0.5) * -0.05 * fade - (gMac.a - 0.5) * 0.012) * (1.0 - mud * 0.5); c = mix(c, vec3(0.66, 0.68, 0.64) * mix(1.0, 0.45 + 0.6 * ph.g, 0.75), gLine * 0.95);
        gN = (gDet.rg - 0.5) * 2.0 * mix(0.25, 1.0, fade); gRough = mix(0.84, 0.5, uWet * (0.72 + 0.28 * smoothstep(-0.25, 0.35, tone))) + (gDet.a - 0.7) * 0.35; gRough = mix(gRough, 0.66, mud); gRough = mix(gRough, 0.62, gLine * 0.6); c *= mix(1.0, 0.93, uWet);
        vec2 od = abs(w) - uBd - 0.2; float out1 = smoothstep(-0.03, 0.03, max(od.x, od.y)); if (out1 > 0.0) { vec3 tar = vec3(0.034, 0.037, 0.043) * mix(vec3(1.0), vec3(pm.g * 0.6 + ph.g * 0.4), 0.55); c = mix(c, tar, out1); gN *= 1.0 - 0.6 * out1; gRough = mix(gRough, 0.7, out1); }   // tarmac apron behind the boards
        #if PT > 1
          if (uRain > 0.5) { vec2 rp = w * 3.1; vec2 ic = floor(rp), fc = fract(rp) - 0.5; float h = fract(sin(dot(ic, vec2(12.9898, 78.233))) * 43758.5453), t = fract(uTm * 1.3 + h); float rr = length(fc), rg = smoothstep(0.03, 0.0, abs(rr - t * 0.42)) * (1.0 - t) * step(0.62, h); gN += fc / max(rr, 0.05) * rg * 0.9 * fade; gRough = mix(gRough, 0.2, rg * 0.7); }
        #endif
      }`)
      .replace('#include <map_fragment>', 'turf(diffuseColor.rgb);').replace('#include <roughnessmap_fragment>', 'float roughnessFactor = clamp(gRough, 0.16, 1.0);')
      .replace('#include <normal_fragment_maps>', '{ vec3 nW = normalize(vec3(gN.x * 0.62 + gStr * 0.05, 1.0, gN.y * 0.62 + gStr * 0.09)); normal = normalize((viewMatrix * vec4(nW, 0.0)).xyz); }')
      .replace('#include <lights_physical_fragment>', '#include <lights_physical_fragment>\nmaterial.specularColor = vec3(0.02); material.specularF90 = 0.3;').replace('#include <lights_fragment_end>', `#include <lights_fragment_end>
        #if PT > 1
          { vec3 Vw = normalize(cameraPosition - vWp); float fr = pow(1.0 - max(Vw.y, 0.0), 4.0); vec2 e = uBd - abs(vWp.xz); vec2 k = exp(-max(e, 0.0) / vec2(2.6)); vec4 a = textureLod(uLed, vec2((vWp.x * sign(-vWp.z) + uBd.x) / 46.0 + uLedO.x, 0.835 + uLedO.y), 6.6), b = textureLod(uLed, vec2((vWp.z * sign(vWp.x) + uBd.y) / 46.0 + uLedO.x, 0.835 + uLedO.y), 6.6); reflectedLight.indirectSpecular += (a.rgb * k.y + b.rgb * k.x) * (0.04 + 0.36 * fr) * clamp(0.7 + (gN.x + gN.y) * 0.7, 0.0, 1.5) * uWet * uLedO.z; }
        #elif PT == 0
          { vec3 Vw = normalize(cameraPosition - vWp); float sp = pow(max(0.0, 1.0 - Vw.y), 3.0); reflectedLight.indirectDiffuse += vec3(0.05, 0.062, 0.08) * sp * uWet * 0.6; }
        #endif`);
  }; m.customProgramCacheKey = () => 'pitch3' + Q.tier + P.n; return m;
}
function ballMaterial(Q) {
  const phi = (1 + sqrt(5)) / 2, ico = [], dod = []; for (const a of [-1, 1]) for (const b of [-1, 1]) { ico.push([0, a, b * phi], [a, b * phi, 0], [a * phi, 0, b]); dod.push([0, a / phi, b * phi], [a / phi, b * phi, 0], [a * phi, 0, b / phi]); for (const c of [-1, 1]) dod.push([a, b, c]); }
  const arr = (l) => l.map((v) => { const n = hypot(...v); return `vec3(${v.map((x) => (x / n).toFixed(5)).join(',')})`; }).join(','), m = Q.tier > 0 ? new THREE.MeshStandardMaterial({ roughness: 0.32, envMapIntensity: 0.9 }) : new THREE.MeshLambertMaterial();
  m.onBeforeCompile = (s) => {
    s.vertexShader = s.vertexShader.replace('#include <common>', '#include <common>\nvarying vec3 vOb;').replace('#include <begin_vertex>', '#include <begin_vertex>\nvOb = position;');
    s.fragmentShader = s.fragmentShader.replace('#include <common>', `#include <common>\nvarying vec3 vOb; const vec3 PV[12] = vec3[12](${arr(ico)}); const vec3 HV[20] = vec3[20](${arr(dod)}); float bSeam;`).replace('#include <map_fragment>', `{ vec3 p = normalize(vOb); float a = -9.0, b = -9.0, pent = 0.0, nr = -9.0; for (int i = 0; i < 12; i++) { float d = dot(p, PV[i]) / 2.3274; nr = max(nr, d); if (d > a) { b = a; a = d; pent = 1.0; } else if (d > b) b = d; } for (int i = 0; i < 20; i++) { float d = dot(p, HV[i]) / 2.2673; if (d > a) { b = a; a = d; pent = 0.0; } else if (d > b) b = d; }
        float g = (a - b) * 7.0, w = fwidth(g) + 0.004; bSeam = 1.0 - smoothstep(0.03, 0.03 + w * 1.5, g); vec3 c = mix(vec3(0.9, 0.91, 0.93), vec3(0.018, 0.026, 0.075), pent * smoothstep(0.03, 0.03 + w, g)); float rg = smoothstep(0.402, 0.405, nr) * (1.0 - smoothstep(0.4085, 0.4115, nr)); c = mix(c, vec3(0.95, 0.25, 0.04), rg * pent); diffuseColor.rgb = mix(c, c * 0.3, bSeam * 0.75); }`);
  }; return m;
}

/* Ground decals drawn on a quad: contact shadows, player ring, aim arrow, landing marker. */
/* Water bottles for the breaks. They follow the drinking hand and tip towards the mouth. */
function buildBottles(sc) {
  const g = new THREE.LatheGeometry([[0, 0], [0.034, 0], [0.036, 0.01], [0.036, 0.13], [0.03, 0.15], [0.017, 0.165], [0.017, 0.18], [0.01, 0.185], [0.009, 0.205], [0, 0.206]].map(([x, y]) => new THREE.Vector2(x, y - 0.09)), 14), c = new Float32Array(g.attributes.position.count * 3); for (let i = 0; i < c.length / 3; i++) { const y = g.attributes.position.getY(i), k = y > 0.07 ? [0.9, 0.35, 0.05] : y > -0.03 && y < 0.03 ? [0.05, 0.22, 0.5] : [0.72, 0.8, 0.86]; c.set(k, i * 3); } g.setAttribute('color', new THREE.BufferAttribute(c, 3));
  const m = new THREE.InstancedMesh(g, new THREE.MeshStandardMaterial({ vertexColors: true, roughness: 0.28, metalness: 0, envMapIntensity: 0.6 }), 8); m.frustumCulled = false; m.castShadow = true; m.count = 0; m.visible = false; sc.add(m); return m;
}
const _bm = new THREE.Matrix4(), _bq = new THREE.Quaternion(), _ba = new THREE.Vector3(), _bu = new THREE.Vector3(0, 1, 0), _bs1 = new THREE.Vector3(1, 1, 1);
function updateBottles() {
  const m = Gfx.bottle; let n = 0; for (const p of M.all) { if (n >= 8 || !p.act || p.act.c !== 'drink' || !p.an || !p.an.bt || p.gone || p.out) continue; const b = p.an.bt, o = (p.id * ROW + 4 * 3) * 4; _ba.set(sin(p.h) * 0.12, 0, cos(p.h) * 0.12); const hx = p.x + p.an.ox + _ba.x, hy = 1.58 * p.info.tall, hz = p.z + p.an.oz + _ba.z; _ba.set(hx - b[0], hy - b[1], hz - b[2]); const d = _ba.length() || 1, k = sat((0.5 - d) / 0.25); _ba.multiplyScalar(k / d); _ba.y += (1 - k); _ba.normalize(); _bq.setFromUnitVectors(_bu, _ba); _v.set(b[0], b[1], b[2]); _bm.compose(_v, _bq, _bs1); m.setMatrixAt(n++, _bm); }
  m.count = n; m.visible = n > 0; if (n) m.instanceMatrix.needsUpdate = true;
}
function buildDecals(scene) {
  const N = (22 + 3 + 1) * 5, g = new THREE.InstancedBufferGeometry(), q = new THREE.PlaneGeometry(1, 1); q.rotateX(-PI / 2); g.index = q.index; g.setAttribute('position', q.attributes.position); const a = new Float32Array(N * 4), b = new Float32Array(N * 4), ia = new THREE.InstancedBufferAttribute(a, 4), ib = new THREE.InstancedBufferAttribute(b, 4); ia.setUsage(THREE.DynamicDrawUsage); ib.setUsage(THREE.DynamicDrawUsage); g.setAttribute('iA', ia); g.setAttribute('iB', ib);
  /* iA = foot x, foot z, direction x, z. iB = length, width, strength, start offset. */
  const m = new THREE.Mesh(g, new THREE.ShaderMaterial({ transparent: true, depthWrite: false, blending: THREE.CustomBlending, blendSrc: THREE.ZeroFactor, blendDst: THREE.SrcColorFactor, polygonOffset: true, polygonOffsetFactor: -2, polygonOffsetUnits: -2, uniforms: { uY: { value: 0.012 } }, vertexShader: 'uniform float uY; attribute vec4 iA, iB; varying vec2 vQ; varying vec3 vK; void main(){ vec2 d = iA.zw, n = vec2(-d.y, d.x), q = position.xz; float r = iB.y, l = iB.x + r * 2.0; vQ = vec2((q.x + 0.5) * l - r, q.y * r * 2.0); vK = vec3(iB.x, r, iB.z); vec2 w = iA.xy + d * (iB.w + vQ.x) + n * vQ.y; gl_Position = projectionMatrix * viewMatrix * vec4(w.x, uY, w.y, 1.0); }', fragmentShader: 'varying vec2 vQ; varying vec3 vK; void main(){ float x = clamp(vQ.x, 0.0, max(vK.x, 0.001)), t = x / max(vK.x, 0.001), w = vK.y * mix(0.62, 1.0, t), d = length(vec2(vQ.x - x, vQ.y)) / w; float a = 1.0 - smoothstep(0.0, 1.0, d); a = a * a * vK.z * mix(1.0, 0.22, t); gl_FragColor = vec4(vec3(1.0 - a) + vec3(0.0, 0.0, a * 0.06), 1.0); }' })); m.frustumCulled = false; m.renderOrder = 1; scene.add(m);
  const deco = (body, u, add) => { const geo = new THREE.PlaneGeometry(1, 1); geo.rotateX(-PI / 2); const x = new THREE.Mesh(geo, new THREE.ShaderMaterial({ transparent: true, depthWrite: false, depthTest: true, polygonOffset: true, polygonOffsetFactor: -4, polygonOffsetUnits: -4, uniforms: u, blending: add ? THREE.AdditiveBlending : THREE.NormalBlending, vertexShader: 'varying vec2 q; void main(){ q = uv * 2.0 - 1.0; gl_Position = projectionMatrix * modelViewMatrix * vec4(position, 1.0); }', fragmentShader: `varying vec2 q; ${body}` })); x.renderOrder = 2; x.position.y = 0.02; x.visible = false; x.frustumCulled = false; scene.add(x); return x; };
  const ring = deco(`uniform float uP, uS, uC; uniform vec3 uK; float arc(float a, float c, float w){ float d = abs(mod(a - c + 3.14159265, 6.2831853) - 3.14159265); return 1.0 - smoothstep(w - 0.05, w, d); }
    void main(){ float r = length(q), a = atan(q.x, -q.y), w = fwidth(r) * 1.2; vec4 o = vec4(uK, 0.0); float base = smoothstep(0.52 - w, 0.52, r) * (1.0 - smoothstep(0.58, 0.58 + w, r)); o.a = base * 0.9; float band = smoothstep(0.70 - w, 0.70, r) * (1.0 - smoothstep(0.86, 0.86 + w, r));
      float bk = band * arc(a, 3.14159265, 1.12), t = clamp((a > 0.0 ? 3.14159265 - a : -3.14159265 - a) / 2.2 + 0.5, 0.0, 1.0); t = 1.0 - t; if (uC > 0.5) { vec3 pc = mix(vec3(0.25, 1.0, 0.35), mix(vec3(1.0, 0.85, 0.1), vec3(1.0, 0.16, 0.08), smoothstep(0.55, 0.95, t)), smoothstep(0.2, 0.55, t)); float on = step(t, uP); o = mix(o, vec4(mix(vec3(0.02), pc, on), 0.55 + 0.45 * on), bk); }
      float sb = smoothstep(0.60 - w, 0.60, r) * (1.0 - smoothstep(0.66, 0.66 + w, r)) * arc(a, 3.14159265, 1.05), st = 1.0 - clamp((a > 0.0 ? 3.14159265 - a : -3.14159265 - a) / 2.1 + 0.5, 0.0, 1.0); o = mix(o, vec4(mix(vec3(0.03), mix(vec3(1.0, 0.3, 0.1), vec3(0.3, 0.85, 1.0), smoothstep(0.1, 0.45, uS)), step(st, uS)), 0.85), sb); gl_FragColor = o;
      #include <colorspace_fragment>
    }`, { uP: { value: 0 }, uS: { value: 1 }, uC: { value: 0 }, uK: { value: new THREE.Color('#ffffff') } });
  const arrow = deco('uniform float uP; void main(){ float x = q.x * 0.5 + 0.5, y = abs(q.y), w = 0.02; float sh = (1.0 - smoothstep(0.16, 0.16 + w, y)) * step(x, 0.72), hd = step(0.72, x) * (1.0 - smoothstep((1.0 - x) * 2.1 - w, (1.0 - x) * 2.1, y)); float a = max(sh, hd) * smoothstep(0.02, 0.3, x); vec3 c = mix(vec3(1.0), vec3(1.0, 0.72, 0.1), step(x, uP)); gl_FragColor = vec4(c, a * 0.75);\n#include <colorspace_fragment>\n}', { uP: { value: 0 } });
  const land = deco('uniform float uP; void main(){ float r = length(q), w = fwidth(r) * 1.3, k = 0.35 + 0.6 * uP; float a = smoothstep(k - 0.09 - w, k - 0.09, r) * (1.0 - smoothstep(k, k + w, r)); a = max(a, (1.0 - smoothstep(0.1, 0.1 + w, r)) * 0.9); gl_FragColor = vec4(1.0, 0.86, 0.25, a * 0.85);\n#include <colorspace_fragment>\n}', { uP: { value: 0 } });
  const rings = [ring, 0].map((r) => { if (r) return r; const q = new THREE.Mesh(ring.geometry, ring.material.clone()); q.renderOrder = 2; q.visible = false; q.frustumCulled = false; scene.add(q); return q; }); return { sh: m, a, b, ia, ib, N, rings, arrow, land };
}
/* Overhead cursor for the active player and a translucent one for the next switch. */
function buildCursors(scene) { const g = new THREE.ConeGeometry(0.2, 0.3, 4, 1); g.rotateX(PI); g.rotateY(PI / 4); const mk = (o) => { const m = new THREE.Mesh(g, new THREE.MeshBasicMaterial({ transparent: true, opacity: o, depthTest: false, toneMapped: false, fog: false })); m.renderOrder = 9; m.visible = false; m.frustumCulled = false; scene.add(m); return m; }; const tag = (n, col) => { const m = new THREE.Sprite(new THREE.SpriteMaterial({ map: canvasTex(96, 64, (c) => { c.font = '900 46px "Arial Narrow",Arial,sans-serif'; c.textAlign = 'center'; c.textBaseline = 'middle'; c.lineWidth = 9; c.strokeStyle = 'rgba(4,8,16,.9)'; c.strokeText(n, 48, 34); c.fillStyle = col; c.fillText(n, 48, 34); }), transparent: true, depthTest: false, toneMapped: false, fog: false })); m.renderOrder = 9; m.visible = false; scene.add(m); return m; };
  return SEATC.map((col, i) => { const a = mk(1), b = mk(0.42); a.material.color.set(col); b.material.color.set(col); return { a, b, tag: tag('P' + (i + 1), col) }; }); }

/* ---- GPU particles: turf blades, chalk dust, water spray. The CPU only writes birth data into a ring buffer. ---- */
function buildParticles(scene, n) {
  const g = new THREE.BufferGeometry(), p = new Float32Array(n * 3), v = new Float32Array(n * 3), k = new Float32Array(n * 4).fill(-99), at = (a, s) => { const b = new THREE.BufferAttribute(a, s); b.setUsage(THREE.DynamicDrawUsage); return b; }; g.setAttribute('position', at(p, 3)); g.setAttribute('aV', at(v, 3)); g.setAttribute('aK', at(k, 4));
  const U = { uT: { value: 0 }, uH: { value: 600 } }, m = new THREE.Points(g, new THREE.ShaderMaterial({ uniforms: U, transparent: true, depthWrite: false, vertexShader: 'attribute vec3 aV; attribute vec4 aK; uniform float uT, uH; varying float vA, vT, vR; void main(){ float t = uT - aK.x, l = t / aK.y; vT = aK.w; vA = (t < 0.0 || l > 1.0) ? 0.0 : 1.0 - l; float dr = aK.w < 0.5 ? 1.6 : aK.w < 1.5 ? 3.4 : 1.1, gr = aK.w < 0.5 ? 6.5 : aK.w < 1.5 ? 0.35 : 9.0; vec3 q = position + aV * (1.0 - exp(-dr * max(t, 0.0))) / dr; q.y = max(q.y - 0.5 * gr * t * t, 0.015); vR = t * (8.0 + aV.x) + aV.z * 3.0; vec4 mv = modelViewMatrix * vec4(q, 1.0); gl_Position = projectionMatrix * mv; gl_PointSize = vA > 0.0 ? clamp(aK.z * uH / -mv.z * (aK.w > 0.5 && aK.w < 1.5 ? 1.0 + l * 2.4 : 1.0), 1.2, 90.0) : 0.0; }', fragmentShader: 'varying float vA, vT, vR; void main(){ if (vA <= 0.0) discard; vec2 q = gl_PointCoord - 0.5; if (vT < 0.5) { float c = cos(vR), s = sin(vR); q = mat2(c, s, -s, c) * q; float d = max(abs(q.x) * 4.2, abs(q.y) * 1.05); if (d > 0.5) discard; gl_FragColor = vec4(mix(vec3(0.03, 0.085, 0.015), vec3(0.09, 0.2, 0.035), q.y + 0.5), min(1.0, vA * 3.0)); } else if (vT < 1.5) { float d = length(q) * 2.0; gl_FragColor = vec4(vec3(0.62, 0.64, 0.6), (1.0 - smoothstep(0.1, 1.0, d)) * vA * 0.34); } else { float d = length(q) * 2.0; gl_FragColor = vec4(vec3(0.7, 0.8, 0.95), (1.0 - smoothstep(0.2, 1.0, d)) * vA * 0.55); }\n#include <tonemapping_fragment>\n#include <colorspace_fragment>\n}' })); m.frustumCulled = false; m.renderOrder = 5; scene.add(m);
  let head = 0; return { U, mesh: m, burst(x, y, z, cnt, type, sp, up, dx = 0, dz = 0) {
    if (!CFG.parts) return; const T = U.uT.value; for (let i = 0; i < cnt; i++) { const j = head; head = (head + 1) % n; const a = rnd() * TAU, r = rnd() * sp; p[j * 3] = x + cos(a) * 0.08; p[j * 3 + 1] = y; p[j * 3 + 2] = z + sin(a) * 0.08; v[j * 3] = cos(a) * r + dx * rnd(); v[j * 3 + 1] = up * (0.4 + rnd() * 0.8); v[j * 3 + 2] = sin(a) * r + dz * rnd(); k[j * 4] = T; k[j * 4 + 1] = type === 1 ? 0.9 + rnd() * 0.8 : 0.45 + rnd() * 0.7; k[j * 4 + 2] = type === 0 ? 0.05 + rnd() * 0.045 : type === 1 ? 0.16 + rnd() * 0.2 : 0.018 + rnd() * 0.022; k[j * 4 + 3] = type; }
    for (const q of ['position', 'aV', 'aK']) g.attributes[q].needsUpdate = true; } };
}
function buildTrail(scene) { const n = 22, g = new THREE.BufferGeometry(), p = new Float32Array(n * 6), a = new Float32Array(n * 2), ix = []; for (let i = 0; i < n - 1; i++) ix.push(i * 2, i * 2 + 1, i * 2 + 2, i * 2 + 1, i * 2 + 3, i * 2 + 2); g.setAttribute('position', new THREE.BufferAttribute(p, 3)); g.setAttribute('aA', new THREE.BufferAttribute(a, 1)); g.setIndex(ix); const m = new THREE.Mesh(g, new THREE.ShaderMaterial({ transparent: true, depthWrite: false, side: THREE.DoubleSide, blending: THREE.AdditiveBlending, vertexShader: 'attribute float aA; varying float v; void main(){ v = aA; gl_Position = projectionMatrix * viewMatrix * vec4(position, 1.0); }', fragmentShader: 'varying float v; void main(){ gl_FragColor = vec4(vec3(0.75, 0.86, 1.0) * v * 0.055, 1.0); }' })); m.frustumCulled = false; m.renderOrder = 4; scene.add(m); const H = []; return { mesh: m, step(x, y, z, sp, cam) { H.unshift([x, y, z, sat((sp - 15) / 12)]); if (H.length > n) H.pop(); let any = 0; for (let i = 0; i < n; i++) { const h = H[min(i, H.length - 1)], q = H[min(i + 1, H.length - 1)], dx = h[0] - q[0], dy = h[1] - q[1], dz = h[2] - q[2], cx = cam.x - h[0], cy = cam.y - h[1], cz = cam.z - h[2]; let nx = dy * cz - dz * cy, ny = dz * cx - dx * cz, nz = dx * cy - dy * cx; const l = hypot(nx, ny, nz) || 1, w = 0.1 * (1 - i / n); nx *= w / l; ny *= w / l; nz *= w / l; p.set([h[0] + nx, h[1] + ny, h[2] + nz, h[0] - nx, h[1] - ny, h[2] - nz], i * 6); a[i * 2] = a[i * 2 + 1] = h[3] * (1 - i / n) ** 1.6; any = max(any, a[i * 2]); } m.visible = any > 0.02; if (m.visible) { g.attributes.position.needsUpdate = true; g.attributes.aA.needsUpdate = true; } }, clear() { H.length = 0; m.visible = false; } }; }
/* A lathe-turned cup with two handles and ribbons, and confetti that falls through the light. Colours come from the winning kit. */
function buildCup(scene, metal, kit) {
  if (Gfx.cup) Gfx.cup.dispose(); const G = new THREE.Group(), std = Gfx.Q.tier > 0, col = metal === 'silver' ? 0xcfd6de : 0xe0a93a, mat = std ? new THREE.MeshStandardMaterial({ color: col, metalness: 1, roughness: 0.2, envMapIntensity: 1.7 }) : new THREE.MeshLambertMaterial({ color: col, emissive: col, emissiveIntensity: 0.25 }), dark = std ? new THREE.MeshStandardMaterial({ color: 0x14100c, roughness: 0.45 }) : new THREE.MeshLambertMaterial({ color: 0x14100c });
  const prof = [[0.001, 0.055], [0.062, 0.055], [0.066, 0.068], [0.05, 0.085], [0.026, 0.105], [0.019, 0.14], [0.03, 0.158], [0.019, 0.176], [0.03, 0.2], [0.072, 0.235], [0.098, 0.29], [0.108, 0.36], [0.112, 0.43], [0.124, 0.452], [0.117, 0.455], [0.1, 0.43], [0.09, 0.32], [0.05, 0.245], [0.001, 0.235]].map(([x, y]) => new THREE.Vector2(x, y)), add = (g, m) => { const q = new THREE.Mesh(g, m); q.castShadow = true; q.frustumCulled = false; G.add(q); return q; };
  const base = add(new THREE.CylinderGeometry(0.075, 0.082, 0.055, 40), dark); base.position.y = 0.028; const globe = metal === 'world'; if (globe) {          // the Nations Cup: a globe carried by a fluted, twisting column
    const g = new THREE.CylinderGeometry(0.05, 0.03, 0.24, 60, 24), P1 = g.attributes.position; for (let i = 0; i < P1.count; i++) { const x = P1.getX(i), y = P1.getY(i), z = P1.getZ(i), a = atan2(z, x) + (y + 0.12) * 5, r = hypot(x, z) * (1 + 0.16 * cos(6 * atan2(z, x))) * (1 - 0.3 * sin((y + 0.12) / 0.24 * PI)); P1.setXYZ(i, cos(a) * r, y, sin(a) * r); } g.computeVertexNormals(); add(g, mat).position.y = 0.175; const c = add(new THREE.LatheGeometry([[0.03, 0], [0.07, 0.012], [0.082, 0.03], [0.074, 0.036], [0.04, 0.02]].map(([x, y]) => new THREE.Vector2(x, y)), 48), mat); c.position.y = 0.285; const b = add(new THREE.SphereGeometry(0.084, 48, 32), mat); b.position.y = 0.385; for (let i = 0; i < 6; i++) { const m = add(new THREE.TorusGeometry(0.0855, 0.0026, 8, 60), mat); m.position.y = 0.385; m.rotation.y = i * PI / 6; } for (const y of [-0.05, 0, 0.05]) { const m = add(new THREE.TorusGeometry(sqrt(0.0855 * 0.0855 - y * y), 0.0026, 8, 60), mat); m.position.y = 0.385 + y; m.rotation.x = PI / 2; }
  } else add(new THREE.LatheGeometry(prof, 48), mat); for (const s of globe ? [] : [-1, 1]) { const c = new THREE.CatmullRomCurve3([[0.1, 0.41], [0.165, 0.425], [0.185, 0.36], [0.15, 0.29], [0.085, 0.262]].map(([x, y]) => new THREE.Vector3(x * s, y, 0))); add(new THREE.TubeGeometry(c, 26, 0.0085, 10), mat); const r = add(new THREE.PlaneGeometry(0.022, 0.2, 1, 5), new THREE.MeshBasicMaterial({ color: new THREE.Color(s > 0 ? kit.a : kit.b), side: THREE.DoubleSide })); r.position.set(0.15 * s, 0.2, 0.03); r.rotation.z = 0.12 * s; } G.scale.setScalar(1.25); scene.add(G);
  const n = [260, 420, 700, 900][Gfx.Q.tier], g = new THREE.InstancedBufferGeometry(), q = new THREE.PlaneGeometry(0.05, 0.032), a = new Float32Array(n * 4), c = new Float32Array(n * 3), cs = [kit.a, kit.b, '#f2c14e', '#ffffff'].map(lin), r = mulberry(17); for (let i = 0; i < n; i++) { a.set([r() * 16 - 8, r(), r() * 11 - 5, r()], i * 4); c.set(cs[floor(r() * 4)], i * 3); } g.index = q.index; g.setAttribute('position', q.attributes.position); g.setAttribute('iA', new THREE.InstancedBufferAttribute(a, 4)); g.setAttribute('iC', new THREE.InstancedBufferAttribute(c, 3)); g.instanceCount = n;
  const U = { uT: { value: 0 } }, m = new THREE.Mesh(g, new THREE.ShaderMaterial({ uniforms: U, side: THREE.DoubleSide, vertexShader: 'attribute vec4 iA; attribute vec3 iC; uniform float uT; varying vec3 vC; void main(){ float s = 0.75 + iA.w * 0.7, t = uT * s + iA.y * 9.0, y = 8.5 - mod(t, 9.0), a = t * (3.0 + iA.w * 5.0) + iA.x, b = t * 2.3 + iA.w * 40.0; vec3 p = position; p = vec3(p.x * cos(a) - p.y * sin(a), p.x * sin(a) + p.y * cos(a), 0.0); p = vec3(p.x * cos(b), p.y, p.x * sin(b)); vec3 w = vec3(iA.x + sin(t * 1.3 + iA.w * 20.0) * 0.5, max(y, 0.02), 9.0 + iA.z + cos(t * 1.1 + iA.w * 9.0) * 0.4); vC = iC * (0.55 + 0.75 * abs(sin(b + a * 0.5))); float on = smoothstep(0.0, 1.2, uT - iA.y * 0.8); gl_Position = projectionMatrix * viewMatrix * vec4(w + p * on, 1.0); }', fragmentShader: 'varying vec3 vC; void main(){ gl_FragColor = vec4(vC * 1.5, 1.0);\n#include <tonemapping_fragment>\n#include <colorspace_fragment>\n}' })); m.frustumCulled = false; scene.add(m);
  const cup = { update(h, t) { G.position.set(h.hx, h.hy - 0.05 + sin(t * 5) * 0.012, h.hz + 0.02); G.rotation.y = sin(t * 0.8) * 0.5; U.uT.value = t; }, dispose() { for (const o of [G, m]) { scene.remove(o); o.traverse((k) => { if (k.geometry) k.geometry.dispose(); if (k.material) k.material.dispose(); }); } if (Gfx.cup === cup) Gfx.cup = null; } }; return cup;
}
function buildRain(scene) { const n = 1400, g = new THREE.BufferGeometry(), p = new Float32Array(n * 6), r = mulberry(5); for (let i = 0; i < n; i++) { const x = r(), y = r(), z = r(); p.set([x, y, z, x, y, z + 2], i * 6); } g.setAttribute('position', new THREE.BufferAttribute(p, 3)); const U = { uT: { value: 0 }, uC: { value: new THREE.Vector3() } }, m = new THREE.LineSegments(g, new THREE.ShaderMaterial({ uniforms: U, transparent: true, depthWrite: false, blending: THREE.AdditiveBlending, vertexShader: 'uniform float uT; uniform vec3 uC; varying float v; void main(){ float e = step(1.5, position.z); vec3 s = vec3(position.xy, position.z - e * 2.0), B = vec3(46.0, 22.0, 46.0); vec3 w = s * B; w.y -= uT * (17.0 + s.x * 6.0); w = mod(w - uC + B * 0.5, B) - B * 0.5 + uC; w += e * vec3(0.05, 0.62, 0.03); v = (1.0 - e) * smoothstep(0.0, 1.0, w.y); gl_Position = projectionMatrix * viewMatrix * vec4(w, 1.0); }', fragmentShader: 'varying float v; void main(){ gl_FragColor = vec4(vec3(0.5, 0.6, 0.75) * v * 0.3, 1.0); }' })); m.frustumCulled = false; m.renderOrder = 7; scene.add(m); return { mesh: m, U }; }

/* Real 3D turf for close-ups: instanced tufts scattered by hash around the focus point, coloured and shaded from the pitch maps and the live shadow map. */
function buildBlades(scene, n, macro) {
  const side = Math.ceil(sqrt(n)), K = 9, p = [], r = mulberry(12); for (let i = 0; i < K; i++) { const a = r() * TAU, d = sqrt(r()) * 0.62, id = r(); for (const [x, y] of [[-1, 0], [1, 0], [0, 1]]) p.push(cos(a) * d, y, sin(a) * d, x, id); }
  const g = new THREE.InstancedBufferGeometry(), ib = new THREE.InterleavedBuffer(new Float32Array(p), 5); g.setAttribute('position', new THREE.InterleavedBufferAttribute(ib, 3, 0)); g.setAttribute('aS', new THREE.InterleavedBufferAttribute(ib, 2, 3)); g.instanceCount = side * side;
  const U = { uMacro: { value: macro }, uSpan: { value: new THREE.Vector2(macro.userData.sx, macro.userData.sz) }, uC: { value: new THREE.Vector2() }, uT: { value: 0 }, uCell: { value: 0 }, tSM: { value: null }, uSM: { value: new THREE.Matrix4() }, uShOn: { value: 0 } };
  const m = new THREE.Mesh(g, new THREE.ShaderMaterial({ uniforms: U, side: THREE.DoubleSide, defines: { SIDE: side }, vertexShader: `#include <packing>
    uniform sampler2D uMacro, tSM; uniform mat4 uSM; uniform vec2 uSpan, uC; uniform float uT, uCell, uShOn; attribute vec2 aS; varying vec3 vC; varying float vH;
    vec2 h2(vec2 p){ p = fract(p * vec2(0.1031, 0.1030)); p += dot(p, p.yx + 33.33); return fract((p.xx + p.yy) * p.yx); }
    void main(){ vec2 id = vec2(float(gl_InstanceID % SIDE), float(gl_InstanceID / SIDE)) - float(SIDE) * 0.5, c = floor(uC / uCell) + id, r = h2(c + 511.0); float ra = r.x * 6.2832, q = aS.y; mat2 R = mat2(cos(ra), -sin(ra), sin(ra), cos(ra)); vec2 w = (c + r * 0.7) * uCell + R * position.xz * uCell; vec4 k = textureLod(uMacro, w / uSpan + 0.5, 0.0);
      vec2 r2 = h2(vec2(q * 91.0, r.y * 57.0) + c); float e = length(w - uC) / (uCell * float(SIDE) * 0.5), a = r2.x * 6.2832, ht = (0.017 + 0.02 * r2.y) * (1.0 - smoothstep(0.55, 1.0, e)) * (1.0 - 0.8 * smoothstep(0.2, 0.6, k.g)), wd = 0.0017 + 0.0016 * r.y; if (abs(w.x) > uSpan.x * 0.5 || abs(w.y) > uSpan.y * 0.5) ht = 0.0; float st = (k.b - 0.5) * 2.0, wn = sin(uT * 1.6 + w.x * 0.7 + w.y * 0.5) * 0.12, y = position.y;
      vec3 V = cameraPosition - vec3(w.x, 0.0, w.y); float D = length(V); vec2 rt = normalize(vec2(V.z, -V.x)); wd *= 1.0 + D * 0.05; vec2 ln = vec2(cos(a), sin(a)) * 0.6 + vec2(0.1 * st, 0.5 * st) + wn; vec3 p = vec3(w.x, 0.0, w.y) + vec3(rt.x, 0.0, rt.y) * aS.x * wd * (1.0 - y) + vec3(ln.x * y * y, y, ln.y * y * y) * ht;
      float sh = 1.0; if (uShOn > 0.5) { vec4 s = uSM * vec4(w.x, 0.02, w.y, 1.0); s.xyz /= s.w; if (s.x > 0.0 && s.x < 1.0 && s.y > 0.0 && s.y < 1.0) sh = step(s.z - 0.0012, unpackRGBAToDepth(textureLod(tSM, s.xy, 0.0))); }
      float tn = k.a - 0.5; vec3 al = vec3(0.0640, 0.1330, 0.0265) * mix(vec3(0.84, 0.905, 0.90), vec3(1.16, 1.095, 1.06), clamp(0.5 + 0.5 * st, 0.0, 1.0)) * (1.0 + tn * 0.34); al = mix(al, al * vec3(1.5, 1.05, 0.6), step(0.94, r2.x)); float ln2 = 1.0 - smoothstep(0.05, 0.066, k.r * 0.5); al = mix(al, vec3(0.42, 0.44, 0.4), ln2 * 0.94); vC = al * mix(0.72, 1.28, r2.y) * mix(0.55, 1.32, sh); vH = y; gl_Position = ht < 0.005 ? vec4(2.0, 2.0, 2.0, 1.0) : projectionMatrix * viewMatrix * vec4(p, 1.0); }`,
    fragmentShader: 'varying vec3 vC; varying float vH; void main(){ gl_FragColor = vec4(vC * (0.62 + 0.72 * vH), 1.0);\n#include <tonemapping_fragment>\n#include <colorspace_fragment>\n}' })); m.frustumCulled = false; m.visible = false; scene.add(m); return { m, U };
}

/* ---- Post-processing: HDR scene -> bloom pyramid -> one composite pass (beams, blur, ACES, grade, sharpen) ---- */
class Post {
  constructor(r, Q) {
    this.r = r; this.Q = Q; this.cam = new THREE.OrthographicCamera(-1, 1, 1, -1, 0, 1); const g = new THREE.BufferGeometry(); g.setAttribute('position', new THREE.BufferAttribute(new Float32Array([-1, -1, 0, 3, -1, 0, -1, 3, 0]), 3)); this.q = new THREE.Mesh(g); this.q.frustumCulled = false; this.sc = new THREE.Scene(); this.sc.add(this.q); this.mips = [];
    const vs = 'varying vec2 v; void main(){ v = position.xy * 0.5 + 0.5; gl_Position = vec4(position.xy, 0.0, 1.0); }', mk = (fs, u, d) => new THREE.ShaderMaterial({ vertexShader: vs, fragmentShader: fs, uniforms: u, depthTest: false, depthWrite: false, toneMapped: false, defines: d || {} });
    this.dn = mk('varying vec2 v; uniform sampler2D t; uniform vec2 p; uniform float th; void main(){ vec4 s = (texture2D(t, v) * 4.0 + texture2D(t, v + p) + texture2D(t, v - p) + texture2D(t, v + vec2(p.x, -p.y)) + texture2D(t, v - vec2(p.x, -p.y))) / 8.0; if (th > 0.0) { s = min(s, vec4(24.0)); float l = max(s.r, max(s.g, s.b)), k = clamp(l - th * 0.6, 0.0, th * 0.8); k = k * k / (th * 1.6); s.rgb *= max(k, l - th) / max(l, 1e-4); } gl_FragColor = s; }', { t: { value: null }, p: { value: new THREE.Vector2() }, th: { value: 0 } });
    this.up = mk('varying vec2 v; uniform sampler2D t; uniform vec2 p; uniform float k; void main(){ vec4 s = texture2D(t, v + vec2(-p.x * 2.0, 0.0)) + texture2D(t, v + vec2(p.x * 2.0, 0.0)) + texture2D(t, v + vec2(0.0, p.y * 2.0)) + texture2D(t, v - vec2(0.0, p.y * 2.0)) + 2.0 * (texture2D(t, v + p) + texture2D(t, v - p) + texture2D(t, v + vec2(p.x, -p.y)) + texture2D(t, v - vec2(p.x, -p.y))); gl_FragColor = s / 12.0 * k; }', { t: { value: null }, p: { value: new THREE.Vector2() }, k: { value: 1 } }); this.up.blending = THREE.CustomBlending; this.up.blendSrc = this.up.blendDst = THREE.OneFactor; this.up.transparent = true;
    this.fa = mk('varying vec2 v; uniform sampler2D tS, tD; uniform vec4 uDf; uniform vec2 p; float k(vec2 q){ float z = texture2D(tD, q).x; z = 2.0 * uDf.z * uDf.w / (uDf.w + uDf.z - (z * 2.0 - 1.0) * (uDf.w - uDf.z)); return smoothstep(uDf.x * 1.3, uDf.x * 3.0 + 5.0, z) + 0.0005; } void main(){ vec4 s = vec4(0.0); for (int i = 0; i < 4; i++) { vec2 q = v + p * vec2(i < 2 ? -1.0 : 1.0, (i == 0 || i == 2) ? -1.0 : 1.0); float w = k(q); s += vec4(min(texture2D(tS, q).rgb, vec3(12.0)) * w, w); } gl_FragColor = s * 0.25; }', { tS: { value: null }, tD: { value: null }, uDf: { value: new THREE.Vector4() }, p: { value: new THREE.Vector2() } });
    this.co = mk(`varying vec2 v; uniform sampler2D tS, tB, tV, tD; uniform float uBl, uBe, uEx, uTm, uRa, uSh, uFa, uVg, uMb; uniform vec2 uC, uPx; uniform mat4 uIV, uPV;
      #ifdef DOF
        uniform sampler2D tF; uniform vec4 uDf; uniform vec2 uDr; float lz(float z){ return 2.0 * uDf.z * uDf.w / (uDf.w + uDf.z - (z * 2.0 - 1.0) * (uDf.w - uDf.z)); }
      #endif
      vec3 fit(vec3 x){ vec3 a = x * (x + 0.0245786) - 0.000090537, b = x * (0.983729 * x + 0.4329510) + 0.238081; return a / b; }
      vec3 aces(vec3 c){ c *= uEx / 0.6; c = mat3(0.59719, 0.07600, 0.02840, 0.35458, 0.90834, 0.13383, 0.04823, 0.01566, 0.83777) * c; c = fit(c); c = mat3(1.60475, -0.10208, -0.00327, -0.53108, 1.10813, -0.07276, -0.07367, -0.00605, 1.07602) * c; return clamp(c, 0.0, 1.0); }
      void main(){
        vec3 c = texture2D(tS, v).rgb;
        if (uRa > 0.002) { vec2 d = (uC - v) * uRa; vec3 s = c; for (int i = 1; i < 8; i++) s += texture2D(tS, v + d * float(i) / 8.0).rgb; c = s / 8.0; }
        #ifdef MBLUR
          else if (uMb > 0.01) { float z = texture2D(tD, v).x; vec4 w = uIV * vec4(vec3(v, z) * 2.0 - 1.0, 1.0); w /= w.w; vec4 q = uPV * w; vec2 d = (v - (q.xy / q.w * 0.5 + 0.5)) * uMb; float l = length(d); d *= min(1.0, 0.022 / max(l, 1e-5)); if (l > 0.0012) { vec3 s = c; for (int i = 1; i < 7; i++) s += texture2D(tS, v - d * (float(i) / 6.0 - 0.5)).rgb; c = s / 7.0; } }
        #endif
        if (uSh > 0.01) { vec3 a = texture2D(tS, v + vec2(uPx.x, 0.0)).rgb, b = texture2D(tS, v - vec2(uPx.x, 0.0)).rgb, d = texture2D(tS, v + vec2(0.0, uPx.y)).rgb, e = texture2D(tS, v - vec2(0.0, uPx.y)).rgb; vec3 lo = min(c, min(min(a, b), min(d, e))), hi = max(c, max(max(a, b), max(d, e))); c = clamp(c + (c - (a + b + d + e) * 0.25) * uSh, lo, hi); }
        #ifdef DOF
          if (uDf.y > 0.01) { vec4 zz = vec4(texture2D(tD, v + vec2(uPx.x, 0.0)).x, texture2D(tD, v - vec2(uPx.x, 0.0)).x, texture2D(tD, v + vec2(0.0, uPx.y)).x, texture2D(tD, v - vec2(0.0, uPx.y)).x); vec4 kk = smoothstep(vec4(uDr.x), vec4(uDr.y), vec4(lz(zz.x), lz(zz.y), lz(zz.z), lz(zz.w))); float k = (smoothstep(uDr.x, uDr.y, lz(texture2D(tD, v).x)) * 2.0 + dot(kk, vec4(1.0))) / 6.0 * uDf.y; vec4 b = texture2D(tF, v + uPx * vec2(1.5, 0.6)) + texture2D(tF, v - uPx * vec2(1.5, 0.6)) + texture2D(tF, v + uPx * vec2(-0.6, 1.5)) + texture2D(tF, v - uPx * vec2(-0.6, 1.5)); c = mix(c, b.rgb / max(b.a, 1e-4), k); }
        #endif
        c += texture2D(tB, v).rgb * uBl; if (uBe > 0.0) c += texture2D(tV, v).rgb * uBe;
        c = aces(c); float l = dot(c, vec3(0.2126, 0.7152, 0.0722)); c = mix(vec3(l), c, 1.09); c = mix(c, c * c * (3.0 - 2.0 * c), 0.22); c += vec3(-0.006, 0.0, 0.012) * (1.0 - l) + vec3(0.012, 0.006, -0.008) * l; vec2 q = v - 0.5; c *= 1.0 - dot(q, q) * uVg; c = pow(max(c, 0.0), vec3(1.0 / 2.2)); c += (fract(sin(dot(gl_FragCoord.xy + uTm * 60.0, vec2(12.9898, 78.233))) * 43758.5453) - 0.5) * 0.014; gl_FragColor = vec4(c * (1.0 - uFa), 1.0);
      }`, { tS: { value: null }, tB: { value: null }, tV: { value: null }, tD: { value: null }, uBl: { value: 0.2 }, uBe: { value: 0 }, uEx: { value: 1 }, uTm: { value: 0 }, uRa: { value: 0 }, uSh: { value: 0 }, uFa: { value: 0 }, uVg: { value: 0.42 }, uMb: { value: 0 }, uC: { value: new THREE.Vector2(0.5, 0.5) }, uPx: { value: new THREE.Vector2() }, uIV: { value: new THREE.Matrix4() }, uPV: { value: new THREE.Matrix4() }, tF: { value: null }, uDf: { value: new THREE.Vector4(8, 0, 0.5, 900) }, uDr: { value: new THREE.Vector2(10, 14) } }, { ...(Q.tier > 1 ? { MBLUR: 1 } : {}), ...(Q.dof ? { DOF: 1 } : {}) });
  }
  size(w, h) {
    this.free(); const o = { type: THREE.HalfFloatType, depthBuffer: false, minFilter: THREE.LinearFilter, magFilter: THREE.LinearFilter, generateMipmaps: false }; this.w = w; this.h = h; this.main = new THREE.WebGLRenderTarget(w, h, { ...o, depthBuffer: true, samples: this.Q.msaa }); if (this.Q.tier > 1) this.main.depthTexture = new THREE.DepthTexture(w, h, THREE.UnsignedIntType); if (this.Q.beams > 1) { this.vol = new THREE.WebGLRenderTarget(max(2, w >> 2), max(2, h >> 2), o); }
    if (this.Q.dof) this.df = [1, 2, 3, 4].map((k) => new THREE.WebGLRenderTarget(max(2, w >> k), max(2, h >> k), o));
    let a = w >> 1, b = h >> 1; for (let i = 0; i < (this.Q.tier > 1 ? 6 : 5) && min(a, b) > 6; i++) { this.mips.push(new THREE.WebGLRenderTarget(a, b, o)); a >>= 1; b >>= 1; }
  }
  pass(m, t, clear) { this.q.material = m; this.r.setRenderTarget(t); this.r.autoClear = !!clear; this.r.render(this.sc, this.cam); }
  bloom() {
    const M0 = this.mips; if (!M0.length) return; let s = this.main; M0.forEach((t, i) => { this.dn.uniforms.t.value = s.texture; this.dn.uniforms.p.value.set(0.5 / t.width, 0.5 / t.height); this.dn.uniforms.th.value = i ? 0 : 1.15; this.pass(this.dn, t, true); s = t; }); for (let i = M0.length - 1; i > 0; i--) { this.up.uniforms.t.value = M0[i].texture; this.up.uniforms.p.value.set(0.5 / M0[i].width, 0.5 / M0[i].height); this.up.uniforms.k.value = 0.92; this.pass(this.up, M0[i - 1], false); }
  }
  blur(levels) { const d = this.df.slice(0, levels), f = this.fa.uniforms; f.tS.value = this.main.texture; f.tD.value = this.main.depthTexture; f.p.value.set(0.5 / this.w, 0.5 / this.h); f.uDf.value.copy(this.co.uniforms.uDf.value); this.pass(this.fa, d[0], true); let s = d[0]; d.slice(1).forEach((t) => { this.dn.uniforms.t.value = s.texture; this.dn.uniforms.p.value.set(0.75 / t.width, 0.75 / t.height); this.dn.uniforms.th.value = 0; this.pass(this.dn, t, true); s = t; }); for (let i = d.length - 1; i > 0; i--) { this.up.uniforms.t.value = d[i].texture; this.up.uniforms.p.value.set(0.6 / d[i].width, 0.6 / d[i].height); this.up.uniforms.k.value = 1; this.up.blending = THREE.NoBlending; this.pass(this.up, d[i - 1], true); } this.up.blending = THREE.CustomBlending; }
  free() { for (const t of this.df || []) t.dispose(); this.df = null; for (const t of this.mips) t.dispose(); this.mips.length = 0; if (this.main) { if (this.main.depthTexture) this.main.depthTexture.dispose(); this.main.dispose(); } if (this.vol) this.vol.dispose(); }
  dispose() { this.free(); this.dn.dispose(); this.up.dispose(); this.fa.dispose(); this.co.dispose(); this.q.geometry.dispose(); }
}

/* ---- Scene assembly. Runs again whenever teams, pitch size or quality change, after disposing the old scene. ---- */
async function buildGfx(tick) {
  disposeGfx(); Gfx.cup = null; const Q = Gfx.Q = resolveQ(), cv = document.createElement('canvas'); cv.id = 'gl'; document.body.prepend(cv); Gfx.cv = cv; let r;
  try { r = new THREE.WebGLRenderer({ canvas: cv, antialias: !Q.post, depth: !Q.post, stencil: false, alpha: false, powerPreference: 'high-performance' }); } catch (e) { window.__fatal('This device could not start WebGL 2, which the game needs. Turn on hardware acceleration or try another browser.'); throw e; }
  Gfx.r = r; r.info.autoReset = false; r.shadowMap.enabled = true; r.shadowMap.type = THREE.PCFShadowMap; r.shadowMap.autoUpdate = false; r.toneMapping = THREE.ACESFilmicToneMapping; r.toneMappingExposure = 1.0; r.outputColorSpace = THREE.SRGBColorSpace; Q.aniso = min(Q.aniso, r.capabilities.getMaxAnisotropy()); installPCSS(Q.sb, Q.sf);
  cv.addEventListener('webglcontextlost', (e) => { if (cv.__dead) return; e.preventDefault(); Gfx.ready = false; Bus.emit('ctxlost'); }); cv.addEventListener('webglcontextrestored', () => { if (!cv.__dead) Bus.emit('ctxrestored'); });
  const sc = Gfx.scene = new THREE.Scene(), cam = Gfx.cam = new THREE.PerspectiveCamera(28, innerWidth / innerHeight, 0.5, 900); sc.fog = new THREE.FogExp2(0x0b1220, M.rain ? 0.0046 : 0.0031);
  await tick('Lighting the floodlights', 0.08); if (Q.tier > 0) { const hdr = makeSkyHDR(256), pm = new THREE.PMREMGenerator(r); pm.compileEquirectangularShader(); Gfx.env = pm.fromEquirectangular(hdr); sc.environment = Gfx.env.texture; pm.dispose(); hdr.dispose(); }
  const amb = Q.tier > 0 ? 0.34 : 1.35; sc.add(new THREE.HemisphereLight(0x9db6e0, 0x2c4a22, amb)); const key = Gfx.key = new THREE.DirectionalLight(0xfff6e8, Q.tier > 0 ? [0, 3.6, 2.5, 2.5][Q.tier] : 4.4); key.castShadow = true; key.shadow.mapSize.set(Q.shadow, Q.shadow); key.shadow.camera.near = 1; key.shadow.camera.far = SHADOW_RANGE + 1; key.shadow.bias = -0.0009; key.shadow.normalBias = 0.02; sc.add(key, key.target);
  [2, 3, 0].slice(0, Q.lights - 1).forEach((i, n) => { const l = new THREE.DirectionalLight([0xdfe9ff, 0xe6eeff, 0xfff2e2][n], (Q.tier > 1 ? [2.0, 1.75, 1.7] : [2.6])[n]); l.position.copy(TOWERS[i]); sc.add(l); });
  await tick('Growing the turf', 0.16); const turf = Gfx.turf = await loadTurf(Q.detail, Q.aniso); await tick('Marking the pitch', 0.3); const mac = makePitchMacro(Q.macro, Q.aniso);
  await tick('Opening the turnstiles', 0.5); Q.crowdTex = await loadCrowd(Q.tier > 1 ? 1 : 0.67); Gfx.st = buildStadium(Q, M.teams[0].kit.a); sc.add(Gfx.st.group); Gfx.ledO = new THREE.Vector3(0, 0, 1);
  const pg = new THREE.PlaneGeometry(P.L + 46, P.W + 46, 8, 6); pg.rotateX(-PI / 2); const pitch = Gfx.pitch = new THREE.Mesh(pg, pitchMaterial(Q, mac, turf, { tex: Gfx.st.led, off: Gfx.ledO })); pitch.receiveShadow = true; sc.add(pitch);
  await tick('Signing the players', 0.6); await loadCharacters((f) => { const b = document.getElementById('lbar'); if (b) b.style.width = `${60 + f * 8}%`; }); const htex = Gfx.htex = await headTextures(Q.headS, Q.aniso); await tick('Kitting out the squads', 0.72); Gfx.D = new Float32Array(ROW * RIGS * 4); writeRigStatics(Gfx.D); Gfx.bones = new THREE.DataTexture(Gfx.D, ROW, RIGS, THREE.RGBAFormat, THREE.FloatType); Gfx.bones.needsUpdate = true; const U = Gfx.rU = { tBones: { value: Gfx.bones }, uTime: { value: 0 } }, atl = Gfx.atlas = makeShirtAtlas(Q.atlas, Q.aniso);
  Gfx.squad = new Squad(sc, Q, atl, htex, U);
  const bm = Gfx.ball = new THREE.Mesh(new THREE.SphereGeometry(BR * (IS_TOUCH ? 1.22 : 1.1), 28, 20), ballMaterial(Q)); bm.castShadow = true; bm.receiveShadow = false; bm.frustumCulled = false; sc.add(bm);
  Gfx.blades = Q.blades ? buildBlades(sc, Q.blades, mac) : null; Gfx.dec = buildDecals(sc); Gfx.cur = buildCursors(sc); Gfx.par = buildParticles(sc, Q.parts); Gfx.trail = buildTrail(sc); Gfx.bottle = buildBottles(sc); Gfx.rain = M.rain ? buildRain(sc) : null; PHYS.wet = 1; Gfx.pU.uWet.value = M.rain ? 1.25 : 0.85; Gfx.pU.uRain.value = M.rain ? 1 : 0;
  Gfx.bs = new THREE.Scene(); if (Q.beams) { if (Q.beams > 1) Gfx.bs.add(Gfx.st.beams.mesh); else sc.add(Gfx.st.beams.mesh); } Gfx.post = Q.post ? new Post(r, Q) : null; if (!Gfx.scaled) { Gfx.scaled = true; const m = store.get('rs', null); if (CFG.drs && m && m[0] === Q.tier) Gfx.scale = clamp(m[1], DRS.floor, 1); } resizeGfx(); await tick('Warming up', 0.86);
  cam.position.set(0, 18, 58); cam.lookAt(0, 0, 0); cam.updateMatrixWorld(); if (Gfx.post) r.setRenderTarget(Gfx.post.main); if (r.compileAsync) { try { await Promise.race([r.compileAsync(sc, cam), new Promise((f) => setTimeout(f, 6000))]); } catch (e) { r.compile(sc, cam); } } else r.compile(sc, cam); r.setRenderTarget(null); Gfx.ready = true; await tick('Kick-off', 1);
}
function disposeGfx() {
  if (!Gfx.r) return; Gfx.ready = false; const seen = new Set(), kill = (o) => { if (o && o.dispose && !seen.has(o)) { seen.add(o); o.dispose(); } }; for (const s of [Gfx.scene, Gfx.bs]) if (s) s.traverse((o) => { if (o.isInstancedMesh) kill(o); kill(o.geometry); for (const m of [].concat(o.material || [], o.customDepthMaterial || [])) { for (const v of Object.values(m)) if (v && v.isTexture) kill(v); if (m.uniforms) for (const u of Object.values(m.uniforms)) if (u && u.value && u.value.isTexture) kill(u.value); kill(m); } if (o.isLight && o.shadow && o.shadow.map) kill(o.shadow.map); });
  for (const t of [Gfx.pU && Gfx.pU.uMacro.value, Gfx.pU && Gfx.pU.uDet.value, Gfx.pU && Gfx.pU.uCol.value, Gfx.bones, Gfx.atlas, Gfx.env, Gfx.post, Gfx.squad && Gfx.squad.hp, Gfx.squad && Gfx.squad.cloth, ...(Gfx.htex || [])]) kill(t); Gfx.cv.__dead = true; Gfx.r.dispose(); Gfx.r.forceContextLoss(); Gfx.cv.remove(); Object.assign(Gfx, { r: null, scene: null, bs: null, post: null, env: null, squad: null, htex: null });
}
function resizeGfx() {
  if (!Gfx.r) return; const w = max(1, innerWidth), h = max(1, innerHeight), Q = Gfx.Q, d = min(devicePixelRatio || 1, Q.dpr), s = Gfx.scale; if (Gfx.post) { Gfx.r.setPixelRatio(d); Gfx.r.setSize(w, h); Gfx.post.size(max(16, Math.round(w * d * s)), max(16, Math.round(h * d * s))); } else { Gfx.r.setPixelRatio(d * s); Gfx.r.setSize(w, h); } Gfx.cam.aspect = w / h; Gfx.cam.updateProjectionMatrix(); Gfx.par.U.uH.value = h * d * s / (2 * Math.tan(Gfx.cam.fov * DG / 2)) ;
}

const _v = new THREE.Vector3(), _m = new THREE.Matrix4(), _pv = new THREE.Matrix4(), _so = new THREE.Vector3();
const rigRoot = (D, i, o) => { const q = i * ROW * 4; const y = REST[1]; o.x = D[q + 1] * y + D[q + 3]; o.y = D[q + 5] * y + D[q + 7]; o.z = D[q + 9] * y + D[q + 11]; return o; };
/* Four-corner contact shadows. Each caster drops one soft streak per floodlight that detaches and fades as it leaves the ground. */
function updateContact(bx, by, bz) {
  const { a, b, ia, ib, N } = Gfx.dec, D = Gfx.D; let n = 0; const put4 = (x, y, z, ht, w, k) => {
    for (let t = 0; t < 4 && n < N; t++) { const T = TOWERS[t], dx = x - T.x, dz = z - T.z, d = hypot(dx, dz), sl = d / T.y, L = ht * sl * 0.74 * (1 + y * 0.12), fd = 1 / (1 + y * 1.5), o = n * 4; a[o] = x; a[o + 1] = z; a[o + 2] = dx / d; a[o + 3] = dz / d; b[o] = L; b[o + 1] = w * (1 + y * 0.8); b[o + 2] = k * fd * (t === 1 ? (CFG.shadows ? 0.22 : 1.5) : 1); b[o + 3] = y * sl; n++; }
    if (n < N) { const o = n * 4; a[o] = x; a[o + 1] = z; a[o + 2] = 1; a[o + 3] = 0; b[o] = 0.02; b[o + 1] = w * 1.55 * (1 + y); b[o + 2] = min(0.75, k * 2.1) / (1 + y * 4); b[o + 3] = 0; n++; } };
  for (const p of M.all) { if (p.out || p.gone) continue; rigRoot(D, p.id, _v); const lift = max(0, _v.y - 1.0), low = _v.y < 0.6; put4(_v.x, lift, _v.z, low ? 0.45 : 1.62, low ? 0.62 : 0.4, 0.32); } put4(bx, max(0, by - BR), bz, 0.16, 0.14, 0.5); Gfx.dec.sh.geometry.instanceCount = n; ia.needsUpdate = ib.needsUpdate = true;
}
function renderGfx(dt, F) {                                  // F = frame description: camera target, ball transform, time scale
  const r = Gfx.r, Q = Gfx.Q, sc = Gfx.scene, cam = Gfx.cam, t = Gfx.time = (Gfx.time || 0) + dt, st = Gfx.st; r.info.reset(); Gfx.bones.needsUpdate = true; Gfx.rU.uTime.value = t;
  const S = F.close ? 13 : clamp(F.span || 34, 22, 46), K = Gfx.key, sh = K.shadow, c = sh.camera; if (c.right !== S) { c.left = -S; c.right = S; c.top = S * 0.62; c.bottom = -S * 0.62; c.updateProjectionMatrix(); } _so.copy(TOWERS[1]).normalize(); const tx = 2 * S / Q.shadow * 8, fxx = Math.round(F.fx / tx) * tx, fzz = Math.round(F.fz / tx) * tx; K.target.position.set(fxx, 0, fzz); K.position.copy(K.target.position).addScaledVector(_so, SHADOW_RANGE * 0.55); K.target.updateMatrixWorld(); sh.radius = Q.shadow / (2 * S); K.castShadow = CFG.shadows; r.shadowMap.needsUpdate = CFG.shadows;
  if (Gfx.blades) { const b = Gfx.blades, on = F.close || cam.position.y < 3.2; b.m.visible = on; if (on) { const R = F.close ? (Q.tier > 2 ? 5.6 : 4) : 8; const sm = K.shadow.map; b.U.tSM.value = sm ? sm.texture : null; b.U.uSM.value.copy(K.shadow.matrix); b.U.uShOn.value = sm && CFG.shadows ? 1 : 0; Gfx.dec.sh.material.uniforms.uY.value = 0.03; b.U.uC.value.set(F.close ? lerp(F.fx, cam.position.x, 0.35) : cam.position.x + (F.fx - cam.position.x) * 0.3, F.close ? lerp(F.fz, cam.position.z, 0.35) : cam.position.z + (F.fz - cam.position.z) * 0.3); b.U.uCell.value = 2 * R / b.m.material.defines.SIDE; b.U.uT.value = t; } else Gfx.dec.sh.material.uniforms.uY.value = 0.012; }
  updateBottles(); Gfx.squad.sort(cam, Gfx.D, Gfx.post ? Gfx.post.h : r.domElement.height); Gfx.ball.position.set(F.bx, F.by, F.bz); Gfx.ball.quaternion.set(F.q[0], F.q[1], F.q[2], F.q[3]); updateContact(F.bx, F.by, F.bz); Gfx.trail.step(F.bx, F.by, F.bz, F.close ? 0 : F.bsp, cam.position);
  for (const n of st.goals.nets) n.solid.visible = !!(F.dof && CFG.dof && Q.dof); for (const n of st.goals.nets) if (n.dirty) { n.sync(); n.mesh.geometry.attributes.position.needsUpdate = true; n.dirty = false; }
  const cu = st.crowd.U; cu.uT.value = t; cu.uEx.value = F.excite; cu.uGoal.value.set(F.goal, F.goalT); cu.uFog.value.copy(sc.fog.color); cu.uFogD.value = sc.fog.density; for (const m of st.crowd.meshes) m.visible = CFG.crowd; st.flags.uT.value = t; st.sky.uT.value = t; st.flash.uT.value = t; st.flash.uA.value = 0.35 + F.excite + F.goal * 5; st.flash.uP.value = r.getPixelRatio() * innerHeight / 800; const gl = F.goal > 0.05 && !Scene.on; Gfx.ledO.set((t * (gl ? 0.11 : 0.02)) % 1, gl ? -(F.goalT + 1) / 3 : 0, gl ? 1 + 0.5 * sin(t * 14) : 1); st.led.offset.set(Gfx.ledO.x, Gfx.ledO.y); st.ledM.color.setScalar(gl ? 1.5 + 0.7 * sin(t * 14) : 1.15);
  Gfx.par.U.uT.value = t; Gfx.par.mesh.visible = CFG.parts; Gfx.pU.uTm.value = t; if (Gfx.rain) { Gfx.rain.U.uT.value = t; Gfx.rain.U.uC.value.copy(cam.position).addScaledVector(cam.getWorldDirection(_v), 20); }
  const bU = st.beams.U, bon = CFG.beams && Q.beams > 0; bU.uT.value = t; bU.uI.value = (Q.beams > 1 ? 0.34 : 0.14) * (M.rain ? 1.5 : 1); st.beams.mesh.visible = bon;
  if (!Gfx.post) { r.setRenderTarget(null); r.autoClear = true; r.toneMappingExposure = 0.9; r.render(sc, cam); return; }
  const p = Gfx.post, co = p.co.uniforms; r.setRenderTarget(p.main); r.autoClear = true; r.render(sc, cam); if (Q.beams > 1 && bon) { bU.tDepth.value = p.main.depthTexture; bU.uSoft.value = p.main.depthTexture ? 1 : 0; bU.uRes.value.set(p.vol.width, p.vol.height); bU.uNF.value.set(cam.near, cam.far); st.beams.mesh.material.depthTest = false; r.setRenderTarget(p.vol); r.setClearColor(0, 1); r.autoClear = true; r.render(Gfx.bs, cam); }
  const big = CFG.dof > 1, dofK = p.df && CFG.dof && F.dof ? F.dof * (big ? 1 : 0.8) : 0, fd = F.focus || 8; if (p.df) { co.uDf.value.set(fd, dofK, cam.near, cam.far); if (big) co.uDr.value.set(fd * 1.3, fd * 1.3 + 4); else co.uDr.value.set(fd * 1.6 + 3, fd * 1.6 + 34); if (dofK) { p.blur(big ? 4 : 2); co.tF.value = p.df[0].texture; } co.tD.value = p.main.depthTexture; }
  if (CFG.bloom) p.bloom(); co.tS.value = p.main.texture; co.tB.value = p.mips.length ? p.mips[0].texture : null; co.uBl.value = CFG.bloom ? 0.085 : 0; co.tV.value = p.vol ? p.vol.texture : null; co.uBe.value = Q.beams > 1 && bon ? 1 : 0; co.uTm.value = t % 10; co.uRa.value = CFG.mblur ? Gfx.rad : 0; if (Gfx.radC) co.uC.value.copy(Gfx.radC); co.uSh.value = 0.22 + (1 - Gfx.scale) * 1.3; co.uPx.value.set(1 / p.w, 1 / p.h); co.uFa.value = Gfx.fade; const ex = F.close ? 0.8 : 1.08; Gfx.ex = F.cut || !Gfx.ex ? ex : damp(Gfx.ex, ex, 2.5, max(dt, 0.004)); co.uEx.value = Gfx.ex;
  _m.multiplyMatrices(cam.projectionMatrix, cam.matrixWorldInverse); if (Q.tier > 1) { co.tD.value = p.main.depthTexture; co.uIV.value.copy(_m).invert(); co.uPV.value.copy(_pv); co.uMb.value = CFG.mblur && !F.cut && dt > 0 ? clamp(0.5 * (1 / 60) / dt, 0.1, 0.55) * (F.close ? 0.25 : 1) : 0; } _pv.copy(_m); p.pass(p.co, null, true);
}
/* Dynamic resolution: trade pixels for frame rate in small steps, judged on the average of a short window so one hitch does not matter. */
const DRS = { h: [], good: 0, floor: 0.55, hz: 60, cap: 0 };
/* How often this screen refreshes, measured before anything is drawn. Phones in low-power mode are held to 30 Hz by the system, so aiming higher there would only blur the picture. */
async function measureRefresh() {
  const d = []; let last = 0; await new Promise((ok) => { const t0 = performance.now(), f = (t) => { if (last) d.push(t - last); last = t; if (d.length > 22 || performance.now() - t0 > 900) ok(); else requestAnimationFrame(f); }; requestAnimationFrame(f); setTimeout(ok, 1200); }); if (d.length < 8) return;
  d.sort((a, b) => a - b); const r = 1000 / d[d.length >> 1]; DRS.hz = [30, 60, 75, 90, 120, 144].reduce((a, b) => (abs(b - r) < abs(a - r) ? b : a)); DRS.raw = max(r, DRS.hz * 0.94);
}
/* Auto frame rate: follow the screen up to 120 Hz on strong devices, and fall back to a locked 60 rather than blur the picture chasing 120. */
const fpsTarget = () => min(DRS.hz, CFG.fps !== 'auto' ? CFG.fps : DRS.cap || (Gfx.Q && Gfx.Q.tier > 1 ? clamp(DRS.hz, 60, 120) : 60));
function tuneResolution(ms, tgt) {
  if (!CFG.drs || document.hidden) return; DRS.h.push(min(ms, 120)); if (DRS.h.length < 48) return; const s = DRS.h.sort((a, b) => a - b), avg = s.slice(0, 44).reduce((a, b) => a + b, 0) / 44, want = 1000 / tgt; DRS.h = []; let k = Gfx.scale;
  if (avg > want * 1.12) { if (CFG.fps === 'auto' && tgt > 60 && k < 0.86) { DRS.cap = 60; return; } if (k <= DRS.floor + 0.001) { if (CFG.quality === 'auto') Bus.emit('slow', {}); return; } k = max(DRS.floor, k - (avg > want * 1.5 ? 0.15 : 0.08)); DRS.good = 0; }
  else if (avg < want * 1.04) { if (++DRS.good > 5 && k < 1) { k = min(1, k + 0.06); DRS.good = 0; } } else DRS.good = 0; if (abs(k - Gfx.scale) > 0.01) { Gfx.scale = k; store.set('rs', [Gfx.Q.tier, k]); resizeGfx(); }
}

/* ============================================================
   11b. PLAYER PORTRAITS: every face in the menus is that footballer's own 3D model, lit in a small studio.
   One spare skeleton row and one spare shirt cell are used, so the match scene is never disturbed.
   ============================================================ */
const Portrait = {
  done: new Map(), q: [], on: false, SZ: 256, ROWP: RIGS - 1, CELL: 26,
  key: (p, code) => `${p.id}_${p.last}_${code || 'free'}`,
  /* Drawn stand-in with the right skin, hair and shirt. It shows at once and stays if the 3D engine is not available. */
  stand(p, code) {
    const c = code ? clubBy(code) : null, K = c ? (p.role === 'GK' ? c.gk : c.home.a) : '#5b677d', L = c && p.role !== 'GK' ? c.home.b : '#ffffff', bald = p.face === 6 || p.face === 11, beard = [5, 7, 11].includes(p.face);
    return 'data:image/svg+xml,' + encodeURIComponent(`<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 100 100"><g transform="translate(9 4) scale(.82)"><path d="M0 120c2-38 18-48 36-52l14 6 14-6c18 4 34 14 36 52z" fill="${K}"/><path d="M36 68l14 12 14-12 5 2-19 18-19-18z" fill="${L}"/><path d="M41 56h18v13l-9 8-9-8z" fill="${p.skin}"/><path d="M41 58h18v5c-5 5-13 5-18 0z" fill="#000" opacity=".2"/><ellipse cx="50" cy="41" rx="17" ry="21" fill="${p.skin}"/>${beard ? `<path d="M33 43c1 14 7 20 17 20s16-6 17-20c-3 7-8 9-17 9s-14-2-17-9z" fill="${p.hair}"/>` : ''}${bald ? '' : `<path d="M32 40c-3-17 6-26 18-26s21 9 18 26c-2-6-3-10-5-12-8 2-19 2-26-1-3 3-4 7-5 13z" fill="${p.hair}"/>`}</g></svg>`);
  },
  img(p, code, big) { const k = this.key(p, code), s = this.done.get(k); if (!s) this.ask(p, code, k, big); return `<span class="fcw"><img class="fci" alt="" data-f="${esc(k)}" src="${s || this.stand(p, code)}"></span>`; },
  ask(p, code, k, first) { if (this.q.some((e) => e.k === k)) return; this.q[first ? 'unshift' : 'push']({ p, code, k }); if (!this.on) { this.on = true; requestAnimationFrame(() => this.work()); } },
  work() {                                                   // a few milliseconds per frame, newest screen first
    const t = performance.now(); while (this.q.length && performance.now() - t < 9) { const e = this.q.shift(), l = document.querySelectorAll(`[data-f="${CSS.escape(e.k)}"]`); if (!l.length) continue; if (!Gfx.ready || !Gfx.squad || Game.st === 'play') { this.q.unshift(e); break; } let s = null; try { s = this.shoot(e.p, e.code); } catch (x) { console.warn('[portrait]', x.message); this.q.length = 0; break; } if (!s) { e.n = (e.n || 0) + 1; if (e.n < 5) { this.q.push(e); break; } continue; } this.done.set(e.k, s);          // an empty picture is never shown: the drawn stand-in stays until a good one arrives
      if (this.done.size > 260) this.done.delete(this.done.keys().next().value); for (const i of l) i.src = s; }
    if (this.q.length) setTimeout(() => requestAnimationFrame(() => this.work()), Gfx.ready && Game.st !== 'play' ? 0 : 250); else this.on = false;
  },
  studio() {                                                 // rebuilt whenever the renderer is
    if (this.r === Gfx.r) return; this.r = Gfx.r; this.last = null; const S = this.sc = new THREE.Scene(), Q = Gfx.Q, add = (c, i, x, y, z) => { const l = new THREE.DirectionalLight(c, i); l.position.set(x, y, z); S.add(l); }; if (Gfx.env) S.environment = Gfx.env.texture; S.add(new THREE.HemisphereLight(0xdfe8ff, 0x3a3f48, Q.tier ? 0.75 : 1.3)); add(0xfff3e4, 2.5, 1.6, 2.6, 3.2); add(0xcfe0ff, 0.95, -2.6, 1.8, 2.4); add(0xffffff, 2.6, -1.8, 2.9, -2.6); add(0xffffff, 1.7, 2.4, 2.4, -2.4);
    const sq = Gfx.squad; this.b = new THREE.Mesh(sq.b[0].geometry, sq.b[0].material); this.h = new THREE.Mesh(sq.h[0].geometry, sq.h[0].material); for (const m of [this.b, this.h]) { m.frustumCulled = false; S.add(m); } this.cam = new THREE.PerspectiveCamera(21, 1, 0.3, 12);
    const N = this.SZ * 2, hf = HW.hf > 0 && Q.post; this.a = new THREE.WebGLRenderTarget(N, N, { type: hf ? THREE.HalfFloatType : THREE.UnsignedByteType, samples: hf ? min(4, Q.msaa) : 0, minFilter: THREE.LinearFilter, magFilter: THREE.LinearFilter, generateMipmaps: false }); this.o = new THREE.WebGLRenderTarget(this.SZ, this.SZ, { minFilter: THREE.LinearFilter, magFilter: THREE.LinearFilter, generateMipmaps: false, depthBuffer: false });
    this.fs = new THREE.Mesh(new THREE.PlaneGeometry(2, 2), new THREE.ShaderMaterial({ depthTest: false, depthWrite: false, toneMapped: false, blending: THREE.NoBlending, uniforms: { t: { value: this.a.texture } }, vertexShader: 'varying vec2 v; void main(){ v = uv; gl_Position = vec4(position.xy, 0.0, 1.0); }', fragmentShader: 'varying vec2 v; uniform sampler2D t; void main(){ vec4 s = texture2D(t, v); vec3 c = s.a > 0.001 ? s.rgb / s.a : vec3(0.0); c *= 0.92; c = (c * (2.51 * c + 0.03)) / (c * (2.43 * c + 0.59) + 0.14); gl_FragColor = vec4(pow(clamp(c, 0.0, 1.0), vec3(1.0 / 2.2)), s.a); }' })); this.fs.frustumCulled = false; this.fsc = new THREE.Scene(); this.fsc.add(this.fs); this.oc = new THREE.OrthographicCamera(-1, 1, 1, -1, 0, 1); this.px = new Uint8Array(this.SZ * this.SZ * 4); this.cv = this.cv || Object.assign(document.createElement('canvas'), { width: this.SZ, height: this.SZ });
  },
  shoot(p, code) {
    this.studio(); const r = Gfx.r, D = Gfx.D, club = code ? clubBy(code) : null, kit = club ? club.home : { a: '#4d5a72', b: '#8693ab', pat: 0, sh: '#2a3244', so: '#4d5a72', nu: '#ffffff' }, T = { id: 0, club: club || { ...CLUBS[0], gk: '#4d5a72', sp: '' }, kit, seats: [] }; if (this.last !== (code || '-')) { const g = Gfx.atlas.image.getContext('2d'), c = Gfx.Q.atlas; if (club) drawFront(g, T, this.CELL, c); else g.clearRect((this.CELL % SA.cols) * c, floor(this.CELL / SA.cols) * c, c, c); Gfx.atlas.needsUpdate = true; this.last = code || '-'; }
    const m = mkPlayer(T, 0, { ...matchInfo(p), slot: null, wide: p.wide }); Object.assign(m, { id: this.ROWP, cell: this.CELL + 1, front: this.CELL, team: 0, x: 0, z: 0, h: ((p.id * 37) % 11 - 5) * 0.028 }); const L = { ...LOOK }, held = ball.held, own = ball.owner; ball.held = ball.owner = null; const eye = 1.625 * p.tall; Object.assign(LOOK, { on: true, x: 0, y: eye + 0.03, z: 3 }); for (let i = 0; i < 5; i++) { animate(m, 0.3); skeleton(m, D, this.ROWP); } for (let i = 0; i < 24; i++) skeleton(m, D, this.ROWP); Object.assign(LOOK, L); ball.held = held; ball.owner = own; writeRigStatics(D, [m]); D.fill(0, (this.ROWP * ROW + SX + 8) * 4, (this.ROWP * ROW + SX + 9) * 4); Gfx.bones.needsUpdate = true;
    for (const q of [this.b, this.h]) { q.geometry.attributes.iId.array[0] = this.ROWP; q.geometry.attributes.iId.needsUpdate = true; q.geometry.instanceCount = 1; } const c = this.cam; c.position.set(0.06, eye + 0.0, 2.02); c.lookAt(0, eye - 0.085, 0); c.updateMatrixWorld();
    const cc = r.getClearColor(new THREE.Color()), ca = r.getClearAlpha(), ac = r.autoClear, sh = r.shadowMap.enabled; r.shadowMap.needsUpdate = false; r.setClearColor(0, 0); r.autoClear = true; r.setRenderTarget(this.a); r.render(this.sc, c); r.setRenderTarget(this.o); r.render(this.fsc, this.oc); r.readRenderTargetPixels(this.o, 0, 0, this.SZ, this.SZ, this.px); r.setRenderTarget(null); r.setClearColor(cc, ca); r.autoClear = ac;
    let full = 0; for (let i = 3; i < this.px.length; i += 124) if (this.px[i] > 200) full++; if (full < this.px.length / 124 * 0.12) return null;
    const N = this.SZ, g = this.cv.getContext('2d'), im = g.createImageData(N, N), row = N * 4; for (let y = 0; y < N; y++) im.data.set(this.px.subarray((N - 1 - y) * row, (N - y) * row), y * row); g.putImageData(im, 0, 0); return this.cv.toDataURL('image/webp', 0.9);
  },
};
/* ============================================================
   12. INSTANT REPLAY: rolling ring buffer of every bone matrix and the ball
   ============================================================ */
const Replay = {
  cap: 0, n: 0, head: 0, stride: BONES * 12, rigs: 0, B: null, b: null, t: null, acc: 0, hold: false, on: false,
  init() { this.rigs = M.all.length; this.cap = 215; this.B = new Float32Array(this.cap * this.rigs * this.stride); this.b = new Float32Array(this.cap * 8); this.t = new Float32Array(this.cap); this.clear(); },
  clear() { this.n = 0; this.head = 0; this.acc = 0; this.hold = false; },
  rec(dt) {                                                 // 40 Hz capture, about 5.4 seconds
    if (this.hold || !this.B) return; this.acc += dt; if (this.acc < 0.0249) return; this.acc = min(this.acc - 0.025, 0.025); const i = this.head, D = Gfx.D, S = this.stride; for (let r = 0; r < this.rigs; r++) this.B.set(D.subarray(r * ROW * 4, r * ROW * 4 + S), (i * this.rigs + r) * S);
    const h = ball.held && ball.held.an && ball.held.an.hy ? ball.held.an : null; this.b.set([h ? h.hx : ball.x, h ? h.hy : ball.y, h ? h.hz : ball.z, ball.q[0], ball.q[1], ball.q[2], ball.q[3], ball.inGoal], i * 8); this.t[i] = M.t; this.head = (i + 1) % this.cap; this.n = min(this.n + 1, this.cap);
  },
  at(k) { return (this.head - this.n + k + this.cap * 2) % this.cap; },
  range() { return this.n ? [this.t[this.at(0)], this.t[this.at(this.n - 1)]] : [0, 0]; },
  sample(t, out) {                                          // interpolate two stored frames into the live bone texture
    let lo = 0, hi = this.n - 1; while (hi - lo > 1) { const m = (lo + hi) >> 1; if (this.t[this.at(m)] <= t) lo = m; else hi = m; } const a = this.at(lo), b = this.at(hi), f = sat((t - this.t[a]) / max(1e-4, this.t[b] - this.t[a])), S = this.stride, D = Gfx.D, B = this.B, R = this.rigs;
    for (let r = 0; r < R; r++) { const o = r * ROW * 4, p = (a * R + r) * S, q = (b * R + r) * S; for (let i = 0; i < S; i++) D[o + i] = B[p + i] + (B[q + i] - B[p + i]) * f; }
    const x = a * 8, y = b * 8, bb = this.b, jump = hypot(bb[x] - bb[y], bb[x + 2] - bb[y + 2]) > 6; const g = jump ? 1 : f; out.x = lerp(bb[x], bb[y], g); out.y = lerp(bb[x + 1], bb[y + 1], g); out.z = lerp(bb[x + 2], bb[y + 2], g); let d = 0; for (let i = 3; i < 7; i++) d += bb[x + i] * bb[y + i]; const s = d < 0 ? -1 : 1; let l = 0; for (let i = 0; i < 4; i++) { out.q[i] = bb[x + 3 + i] * (1 - f) + bb[y + 3 + i] * f * s; l += out.q[i] ** 2; } l = 1 / sqrt(l || 1); for (let i = 0; i < 4; i++) out.q[i] *= l; out.inGoal = bb[y + 7]; return out;
  },
};

/* ============================================================
   13. WEB AUDIO: crowd, ball, woodwork and whistle are all synthesised in code
   ============================================================ */
const Snd = {
  c: null, ready: false, buf: {}, ex: 0, pk: null, clip: {}, got: new Map(), nxt: {}, last: {}, FAM: { goal: 4, surge: 5, ooh: 2, clap: 2, chant: 8, kick: 5, touch: 5, bounce: 3, slide: 3, post: 2 }, OLD: { goal: 'roar', yell: 'roar', surge: 'roar', ooh: 'ooh', sigh: 'groan', boo: 'groan', jeer: 'groan', clap: 'clap' }, chG: 0, chT: 5, chN: null, hush: 0,
  start() {
    if (this.c) { if (this.c.state !== 'running') this.c.resume().catch(() => {}); Music.wake(); return; } const AC = window.AudioContext || window.webkitAudioContext; if (!AC) return; const c = this.c = new AC({ latencyHint: 'interactive' }); this.master = c.createGain(); const cp = c.createDynamicsCompressor(); cp.threshold.value = -10; cp.ratio.value = 6; cp.attack.value = 0.004; cp.release.value = 0.25; this.master.connect(cp).connect(c.destination); this.fx = c.createGain(); this.fx.connect(this.master); this.cr = c.createGain(); this.cr.gain.value = 0; this.dk = c.createGain(); this.crv = c.createGain(); this.cr.connect(this.dk).connect(this.crv).connect(this.master); this.volume(); if (c.state === 'suspended') c.resume(); Music.wake();
    const go = async () => { const w = () => new Promise((r) => setTimeout(r, 0)); this.noise = this.mk(2, (d) => { for (let i = 0; i < d.length; i++) d[i] = rnd() * 2 - 1; }); if (await this.real()) return; await w(); this.tables(); this.buf.mur = this.voices(6, 620, (r) => ({ t: r() * 6, d: 0.18 + r() * 0.5, f: 95 + r() * r() * 210, v: floor(r() * 5), a: 0.35 + r() * 0.5, g: (r() - 0.5) * 0.2 }), 0.16, true); await w();
      this.buf.roar = this.voices(5.5, 520, (r) => { const t = r() ** 1.7 * 3.4; return { t, d: 0.7 + r() * 1.5, f: 190 + r() * 260, v: r() < 0.7 ? 0 : 1, a: (0.6 + r() * 0.5) * exp(-t * 0.28), g: 0.12 - r() * 0.3 }; }, 0.5, false); await w(); this.buf.ooh = this.voices(2.4, 230, (r) => ({ t: r() * 0.16, d: 1.0 + r() * 0.9, f: 175 + r() * 130, v: 3, a: 0.5 + r() * 0.4, g: -0.42 - r() * 0.15 }), 0.14, false); await w();
      this.buf.groan = this.voices(2.2, 170, (r) => ({ t: r() * 0.35, d: 0.7 + r() * 0.9, f: 130 + r() * 90, v: r() < 0.5 ? 3 : 2, a: 0.45, g: -0.3 }), 0.12, false); await w(); this.buf.chA = this.chant([[0, .42, 0, 3], [.5, .42, 0, 3], [1, .9, 4, 2], [2, .42, 2, 3], [2.5, .42, 2, 3], [3, .9, -1, 2], [4, .42, 0, 3], [4.5, .42, 2, 3], [5, .42, 4, 2], [5.5, .42, 5, 2], [6, 1.6, 2, 2]], 8, 0.46); await w(); this.buf.chB = this.chant([[0, .7, 0, 0], [1, .7, 5, 0], [2, .3, 4, 2], [2.4, .3, 2, 2], [2.8, .9, 0, 2]], 8, 0.5, [4, 4.5, 5, 5.25, 5.5, 6.5, 7]); await w(); this.buf.clap = this.mk(4.6, (d, sr) => { const r = mulberry(77), L = d.length; for (let k = 0; k < 2600; k++) { const o = floor(r() * L), u = o / L, a = (0.25 + r() * 0.75) * min(1, u * 9) * min(1, (1 - u) * 2.2), dc = 40 + r() * 70, m = floor(dc * 6); let lp = 0; const br = 0.35 + r() * 0.4; for (let i = 0; i < m && o + i < L; i++) { lp += ((r() * 2 - 1) - lp) * br; d[o + i] += lp * exp(-i / dc) * a; } } let mx = 0; for (const v of d) mx = max(mx, abs(v)); for (let i = 0; i < L; i++) d[i] *= 0.8 / mx; }); this.bed(); this.ready = true; }; go();
  },
  volume() { if (this.c) { this.master.gain.setTargetAtTime(CFG.mute ? 0 : CFG.vol, this.c.currentTime, 0.05); this.crv.gain.setTargetAtTime(CFG.crv, this.c.currentTime, 0.05); } Com.volume(); Music.level(); },
  /* ---- Real recordings. The file is fetched while you are in the menu; long sounds are only unpacked shortly before they are needed, to save memory. ---- */
  fetch() { return this.wait || (this.wait = fetchBin('stadium.bin').then((b) => { const k = openPack(b); let o = k.base; for (const [id, n, d, lp] of k.m.clips) { this.clip[id] = { o, n, d, lp }; o += n; } this.pk = k; }).catch((e) => { console.info('[stadium] using the built-in crowd:', e.message); })); },
  async real() {
    await this.fetch(); if (!this.pk) return false; try { this.dc = HW_TIER === 0 ? new OfflineAudioContext(2, 1, 24000) : this.c; } catch (e) { this.dc = this.c; }
    try { await this.need('bed'); await this.need('buzz'); } catch (e) { console.info('[stadium] could not unpack:', e.message); return false; }
    const c = this.c, loop = (id, g, f, pan) => { const s = c.createBufferSource(), b = this.got.get(id), q = c.createBiquadFilter(), a = c.createGain(); s.buffer = b; this.lp(s, id); q.type = 'lowpass'; q.frequency.value = f; a.gain.value = g; let n = s.connect(q).connect(a); if (pan && c.createStereoPanner) { const p = c.createStereoPanner(); p.pan.value = pan; n = n.connect(p); } n.connect(this.cr); s.start(0, 0.3 + rnd() * (this.clip[id].d - 1)); return { s, q, a }; };
    this.L = { bed: loop('bed', 0.8, 9000), buzz: loop('buzz', 0, 11000) }; this.rec = this.ready = true; for (const f of ['whard', 'wsoft', 'wstart', 'whalf', 'wfull', 'net', 'sigh', 'yell', 'boo']) this.need(f).catch(() => {}); for (const f of ['kick', 'touch', 'bounce', 'slide', 'post']) for (let i = 0; i < this.FAM[f]; i++) this.need(f + i).catch(() => {}); for (const f of ['goal', 'surge', 'ooh', 'clap', 'chant']) this.queue(f); this.stage(Game.st); return true;
  },
  lp(s, id) { s.loop = true; s.loopStart = 0.2; s.loopEnd = 0.2 + this.clip[id].d - 0.8; },
  need(id) { const g = this.got.get(id); if (g) return Promise.resolve(g); const c = this.clip[id]; if (!c) return Promise.reject(new Error(id)); return c.p || (c.p = new Promise((ok, no) => this.dc.decodeAudioData(this.pk.buf.slice(c.o, c.o + c.n), ok, no)).then((b) => { this.got.set(id, b); c.p = null; return b; })); },
  queue(f) { const n = this.FAM[f]; let i = floor(rnd() * n); if (n > 1 && i === this.last[f]) i = (i + 1) % n; this.last[f] = i; this.nxt[f] = f + i; this.need(f + i).catch(() => {}); },
  /* One of a family of crowd reactions, never the same one twice in a row. */
  burst(f, g = 1, o = {}) {
    if (!this.ready) return null; if (!this.rec) return this.shot(this.buf[this.OLD[f]], g * (f === 'surge' ? 0.5 : f === 'yell' ? 0.4 : 1), o.rate || 1, o.pan || 0);
    const id = this.FAM[f] ? this.nxt[f] || f + 0 : f, b = this.got.get(id); if (!b) { this.need(id).then(() => { if (this.c.state === 'running') this.fire(id, g, o); }).catch(() => {}); if (this.FAM[f]) this.queue(f); return null; } const r = this.fire(id, g, o); if (this.FAM[f]) this.queue(f); return r;
  },
  fire(id, g, { rate = 1, pan = 0, cut = 0, wait = 0, bus } = {}) {
    const b = this.got.get(id); if (!b) { this.need(id).catch(() => {}); return null; } const c = this.c, s = c.createBufferSource(), a = c.createGain(), t = c.currentTime + wait; s.buffer = b; s.playbackRate.value = rate; a.gain.value = g; let n = s.connect(a); if (cut) { const q = c.createBiquadFilter(); q.type = 'lowpass'; q.frequency.value = cut; n = n.connect(q); } if (pan && c.createStereoPanner) { const p = c.createStereoPanner(); p.pan.value = clamp(pan, -1, 1); n = n.connect(p); } n.connect(bus || this.cr); s.start(t);
    if (this.clip[id].d > 3) s.onended = () => { if (!Object.values(this.nxt).includes(id) && !['sigh', 'yell', 'boo'].includes(id)) this.got.delete(id); }; return { s, a };
  },
  hit(f, g, x, rate = 1) { this.fire(f + floor(rnd() * this.FAM[f]), g, { rate: rate * (0.94 + rnd() * 0.12), pan: this.pan(x), bus: this.fx }); },
  /* Songs from the stands: one at a time, coming and going. */
  sing(g = 1, sec = rand(14, 26), pan = 0) {
    if (!this.rec) return; this.quiet(0.8); const id = this.nxt.chant; this.queue('chant'); this.need(id).then((b) => { const c = this.c, s = c.createBufferSource(), a = c.createGain(), t = c.currentTime; s.buffer = b; this.lp(s, id); a.gain.value = 0; let n = s.connect(a); if (c.createStereoPanner) { const p = c.createStereoPanner(); p.pan.value = pan; n = n.connect(p); } n.connect(this.cr); s.start(0, 0.25); this.chN = { s, a, g, till: t + sec }; s.onended = () => { if (this.nxt.chant !== id) this.got.delete(id); }; }).catch(() => {});
  },
  quiet(k = 1.6) { const n = this.chN; if (!n) return; this.chN = null; const t = this.c.currentTime; n.a.gain.cancelScheduledValues(t); n.a.gain.setTargetAtTime(0, t, k); try { n.s.stop(t + k * 5); } catch (e) { /* already over */ } },
  /* How loud the ground is on each screen. Your music has the menus to itself. */
  stage(st) { if (!this.ready) return; const m = Music.live(), v = { menu: m ? 0.1 : 0.3, hub: m ? 0.02 : 0.05, pause: m ? 0.05 : 0.12, stats: 0.42 }[st]; this.cr.gain.setTargetAtTime(v === undefined ? (this.rec ? 0.78 : 0.5) : v, this.c.currentTime, st === 'pause' ? 0.1 : 0.35); if (['menu', 'hub'].includes(st)) this.quiet(); },
  mk(sec, f, sr = 22050) { const b = this.c.createBuffer(1, floor(sec * sr), sr); f(b.getChannelData(0), sr); return b; },
  tables() {                                                 // one-cycle vowel wavetables: a, e, eh, o, u
    const F = [[730, 1090, 2440], [530, 1840, 2480], [600, 1200, 2400], [470, 860, 2400], [320, 800, 2240]]; this.tab = F.map((fm) => { const t = new Float32Array(512); for (let h = 1; h < 22; h++) { const f = h * 190, a = fm.reduce((s, q, i) => s + [1, 0.6, 0.25][i] * exp(-(((f - q) / (110 + i * 60)) ** 2)), 0.05 / h) / h ** 0.3, p = h * h * 0.7; for (let i = 0; i < 512; i++) t[i] += a * sin(h * i / 512 * TAU + p); } let m = 0; for (const v of t) m = max(m, abs(v)); return t.map((v) => v / m); });
  },
  voices(sec, n, spec, nz, loop) {
    return this.mk(sec, (d, sr) => { const L = d.length, r = mulberry(n * 7 + 1); for (let k = 0; k < n; k++) { const s = spec(r), T = this.tab[s.v], m = floor(s.d * sr), o = floor(s.t * sr); let ph = r() * 512; const vib = 4 + r() * 3, vd = 0.012 + r() * 0.02; for (let i = 0; i < m; i++) { const j = o + i; if (j >= L && !loop) break; const u = i / m, e = sin(PI * u ** 0.6) * s.a, f = s.f * (1 + s.g * u + vd * sin(i / sr * vib * TAU)); ph += f * 512 / sr; const q = floor(ph) & 511; d[j % L] += T[q] * e; } } let b = 0, mx = 0; for (let i = 0; i < L; i++) { const w = r() * 2 - 1; b += (w - b) * 0.16; const env = loop ? 1 : exp(-i / L * 2.6) * min(1, i / (sr * 0.12)); d[i] = d[i] / sqrt(n) * 1.4 + b * nz * 2.2 * env; mx = max(mx, abs(d[i])); } for (let i = 0; i < L; i++) d[i] *= 0.9 / mx; });
  },
  chant(notes, beats, spb, claps = []) {
    return this.mk(beats * spb, (d, sr) => { const L = d.length, r = mulberry(31), sc = 2 ** (1 / 12); for (let v = 0; v < 46; v++) { const base = (v % 3 ? 131 : 196) * (1 + (r() - 0.5) * 0.035), lag = (r() - 0.35) * 0.09, a = 0.5 + r() * 0.5; for (const [b, l, st, vw] of notes) { const m = floor((l * spb + 0.06) * sr), o = floor((b * spb + lag + 0.05) * sr), T = this.tab[vw], f = base * sc ** st; let ph = r() * 512; for (let i = 0; i < m; i++) { const u = i / m; ph += f * (1 + 0.012 * sin(i / sr * 34 + v)) * 512 / sr; d[(o + i + L) % L] += T[floor(ph) & 511] * a * min(1, u * 12) * min(1, (1 - u) * 6); } } } for (const c of claps) for (let k = 0; k < 40; k++) { const o = floor((c * spb + (r() - 0.5) * 0.035) * sr), a = 0.9 + r(); for (let i = 0; i < 700; i++) d[(o + i + L) % L] += (r() * 2 - 1) * exp(-i / 95) * a * 1.6; } let mx = 0; for (const v of d) mx = max(mx, abs(v)); for (let i = 0; i < L; i++) d[i] *= 0.85 / mx; });
  },
  bed() {
    const c = this.c, loop = (b, g, f) => { const s = c.createBufferSource(); s.buffer = b; s.loop = true; const q = c.createBiquadFilter(); q.type = 'lowpass'; q.frequency.value = f; const a = c.createGain(); a.gain.value = g; s.connect(q).connect(a).connect(this.cr); s.start(0, rnd() * b.duration); return { s, q, a }; }; this.mur = loop(this.buf.mur, 0.55, 1500); this.mur2 = loop(this.buf.mur, 0.3, 900); this.mur2.s.playbackRate.value = 0.77; this.chs = [loop(this.buf.chA, 0, 1700), loop(this.buf.chB, 0, 1900)]; const n = c.createBufferSource(); n.buffer = this.noise; n.loop = true; const bp = c.createBiquadFilter(); bp.type = 'bandpass'; bp.frequency.value = 750; bp.Q.value = 0.5; const g = c.createGain(); g.gain.value = 0.05; n.connect(bp).connect(g).connect(this.cr); n.start(); this.hiss = { q: bp, a: g }; this.chT = 6; this.chI = -1; this.cr.gain.setTargetAtTime(0.5, c.currentTime, 1.2);
  },
  update(dt, ex, live) {                                     // the crowd swells in volume and pitch as danger builds
    if (this.rec) { this.follow(dt, ex, live); return; }
    if (!this.ready) return; const t = this.c.currentTime, s = (p, v, k = 0.25) => p.setTargetAtTime(v, t, k); this.ex = damp(this.ex, ex, 2, dt); const e = this.ex; s(this.mur.a.gain, 0.42 + 0.75 * e); s(this.mur.q.frequency, 1150 + 2600 * e); s(this.mur.s.playbackRate, 0.94 + 0.17 * e); s(this.mur2.a.gain, 0.3 + 0.45 * e); s(this.hiss.a.gain, 0.03 + 0.2 * e * e); s(this.hiss.q.frequency, 700 + 900 * e); this.chT -= dt; if (this.chT < 0) { this.chI = this.chI < 0 && live ? floor(rnd() * 2) : -1; this.chT = this.chI < 0 ? rand(7, 16) : rand(12, 22); } this.chs.forEach((c, i) => s(c.a.gain, i === this.chI ? 0.42 * (1 - 0.55 * e) : 0, 1.1));
  },
  follow(dt, ex, live) {
    const t = this.c.currentTime, e = this.ex = damp(this.ex, ex, 2, dt), s = (p, v, k = 0.3) => p.setTargetAtTime(v, t, k); s(this.L.bed.a.gain, 0.85 + 0.25 * e); s(this.L.buzz.a.gain, 1.05 * smooth(0.12, 0.8, e)); s(this.L.buzz.s.playbackRate, 0.97 + 0.07 * e, 0.6); this.hush = max(0, this.hush - dt);
    if (this.chN && t > this.chN.till) this.quiet(); if (this.chN) s(this.chN.a.gain, this.chN.g * (1 - 0.45 * e), 0.9); if (!live) return; this.chT -= dt; if (this.chT < 0 && !this.hush) { if (this.chN) { this.quiet(); this.chT = rand(6, 15); } else { const d = M.score.length ? M.score[0] - M.score[1] : 0, sec = rand(15, 28); this.sing(clamp(0.62 + d * 0.12, 0.35, 0.95), sec, rnd() < 0.5 ? -0.3 : 0.3); this.chT = sec + rand(4, 12); } }
  },
  shot(buf, g, rate = 1, pan = 0, bus) { if (!this.ready) return null; const c = this.c, s = c.createBufferSource(), a = c.createGain(); s.buffer = buf; s.playbackRate.value = rate; a.gain.value = g; let o = s.connect(a); if (c.createStereoPanner) { const p = c.createStereoPanner(); p.pan.value = clamp(pan, -1, 1); o = o.connect(p); } o.connect(bus || this.cr); s.start(); return a; },
  tone(f0, f1, d, g, type = 'sine', pan = 0) { const c = this.c, t = c.currentTime, o = c.createOscillator(), a = c.createGain(); o.type = type; o.frequency.setValueAtTime(f0, t); o.frequency.exponentialRampToValueAtTime(max(20, f1), t + d); a.gain.setValueAtTime(g, t); a.gain.exponentialRampToValueAtTime(0.0001, t + d); let n = o.connect(a); if (c.createStereoPanner) { const p = c.createStereoPanner(); p.pan.value = clamp(pan, -1, 1); n = n.connect(p); } n.connect(this.fx); o.start(t); o.stop(t + d + 0.02); },
  puff(f, q, d, g, type = 'bandpass', f1 = f, pan = 0) { const c = this.c, t = c.currentTime, s = c.createBufferSource(), b = c.createBiquadFilter(), a = c.createGain(); s.buffer = this.noise; b.type = type; b.Q.value = q; b.frequency.setValueAtTime(f, t); b.frequency.exponentialRampToValueAtTime(max(30, f1), t + d); a.gain.setValueAtTime(g, t); a.gain.exponentialRampToValueAtTime(0.0001, t + d); let n = s.connect(b).connect(a); if (c.createStereoPanner) { const p = c.createStereoPanner(); p.pan.value = clamp(pan, -1, 1); n = n.connect(p); } n.connect(this.fx); s.start(t, rnd()); s.stop(t + d + 0.02); },
  pan(x) { return Gfx.cam ? clamp((x - Gfx.cam.position.x) / 38, -0.8, 0.8) : 0; },
  kick(p, x, head) { if (!this.ready) return; if (this.rec) { if (head) { this.hit('kick', 0.34, x, 1.35); return; } this.hit('kick', 0.3 + 0.85 * p * p + 0.25 * p, x, 1.1 - 0.16 * p); if (p > 0.5) this.tone(120, 44, 0.13, 0.55 * p, 'sine', this.pan(x)); return; } const n = this.pan(x); this.tone(165 + 50 * p, 46, 0.11 + 0.07 * p, 0.32 + 0.7 * p, 'sine', n); this.puff(900 + 1500 * p, 0.7, 0.045 + 0.03 * p, 0.22 + 0.55 * p, 'lowpass', 280, n); if (p > 0.7) this.puff(2600, 1, 0.03, 0.3 * p, 'bandpass', 1200, n); },
  touch(v, x) { if (this.ready && this.rec) this.hit('touch', clamp(0.13 + v * 0.016, 0.1, 0.5), x); else if (this.ready) { const n = this.pan(x); this.tone(150, 70, 0.05, 0.09 + v * 0.007, 'sine', n); this.puff(700, 0.8, 0.03, 0.05 + v * 0.004, 'lowpass', 300, n); } },
  bounce(v, x) { if (this.ready && this.rec) this.hit('bounce', clamp(v * 0.055, 0.06, 0.5), x); else if (this.ready) this.tone(120, 55, 0.07, min(0.3, v * 0.035), 'sine', this.pan(x)); },
  post(v) { if (!this.ready) return; const g = clamp(v / 22, 0.25, 1); if (this.rec) { this.hit('post', 0.5 + 0.7 * g, ball.x, 0.92 + 0.1 * g); return; } [[517, 1.5, 1], [1187, 1.1, 0.7], [1873, 0.8, 0.5], [2659, 0.5, 0.34], [3541, 0.3, 0.2]].forEach(([f, d, a]) => this.tone(f, f * 0.995, d, a * g * 0.34, 'sine')); this.puff(3000, 2, 0.05, 0.4 * g); },
  net(v) { if (this.ready && this.rec) { this.fire('net', clamp(v / 22, 0.35, 1.1), { rate: rand(0.86, 1), pan: this.pan(ball.x), bus: this.fx }); this.burst2(5200, clamp(v / 60, 0.08, 0.24)); } else if (this.ready) { this.puff(5200, 0.7, 0.34, clamp(v / 40, 0.12, 0.42), 'highpass', 2200); this.puff(1500, 0.8, 0.2, 0.12, 'bandpass', 600); } },
  burst2(f, g) { this.puff(f, 0.7, 0.3, g, 'highpass', 2200); },
  whistle(n = 1, hard, soft) {                               // two beating tones with a pea trill, if there is no recording
    if (!this.ready) return; if (this.rec) { this.fire(n === 3 ? 'wfull' : n === 2 ? 'whalf' : hard ? 'whard' : soft ? 'wsoft' : 'wstart', hard ? 0.62 : 0.5, { rate: rand(0.985, 1.015), pan: M.ref ? this.pan(M.ref.x) * 0.6 : 0, bus: this.fx }); return; } const c = this.c; let t = c.currentTime + 0.02; const L = n === 1 ? [hard ? 0.55 : 0.34] : n === 2 ? [0.26, 0.6] : [0.28, 0.28, 1.05]; for (const d of L) { const g = c.createGain(), tr = c.createOscillator(), tg = c.createGain(); g.gain.setValueAtTime(0, t); g.gain.linearRampToValueAtTime(0.15, t + 0.02); g.gain.setValueAtTime(0.15, t + d - 0.04); g.gain.linearRampToValueAtTime(0, t + d); tr.frequency.value = 31; tg.gain.value = 0.06; tr.connect(tg).connect(g.gain); for (const f of [2790, 3060]) { const o = c.createOscillator(); o.type = 'triangle'; o.frequency.setValueAtTime(f * 0.94, t); o.frequency.exponentialRampToValueAtTime(f, t + 0.035); tr.connect((() => { const k = c.createGain(); k.gain.value = 46; k.connect(o.frequency); return k; })()); o.connect(g); o.start(t); o.stop(t + d + 0.02); } tr.start(t); tr.stop(t + d + 0.02); g.connect(this.fx); t += d + 0.1; }
  },
  ui(f = 660) { if (this.ready || this.c) { if (!this.noise) return; this.tone(f, f * 1.25, 0.06, 0.09, 'triangle'); } },
};
Bus.on('kick', (e) => Snd.kick(e.power, e.x, e.type === 'head')); Bus.on('touch', (e) => Snd.touch(e.v, e.x)); Bus.on('trap', (e) => Snd.touch(4, e.x)); Bus.on('bounce', (e) => Snd.bounce(e.v, e.x)); Bus.on('net', (e) => Snd.net(e.v)); Bus.on('whistle', (e) => Snd.whistle(e.n, e.hard, e.soft)); Bus.on('block', () => Snd.kick(0.25, ball.x)); Bus.on('bump', (e) => Snd.touch(5, e.x));
Bus.on('slide', (e) => { if (Snd.rec) Snd.hit('slide', 0.55, e.x); else if (Snd.ready) Snd.puff(1300, 0.6, 0.42, 0.16, 'bandpass', 500, Snd.pan(e.x)); });
/* ---- What the crowd thinks. Most of them support the home side; at a neutral ground both ends are full. ---- */
const Fans = {
  love(T) { return !T ? 0.5 : M.comp && (M.comp.nat || M.comp.neutral) ? 1 : T.id === 0 || T.user ? 1 : 0; }, end: () => (rnd() < 0.5 ? -0.45 : 0.45),
  for(T, f, g, o) { const k = this.love(T); return Snd.burst(f, g * (k === 1 ? 1 : 0.38), k === 1 ? o : { ...o, cut: 2600, pan: this.end() }); },
};
Bus.on('goal', (e) => {
  Snd.hush = 9; Snd.quiet(0.25); if (Fans.love(e.T)) { Snd.burst('goal', 1.5); Snd.burst('yell', 0.85, { wait: 0.12 }); setTimeout(() => Snd.burst('surge', 1, { rate: 0.97 }), 1100); setTimeout(() => Snd.burst('goal', 0.75, { rate: 0.95 }), 3600); setTimeout(() => { if (Snd.rec && ['play', 'replay', 'scene'].includes(Game.st)) { Snd.sing(1.25, 24, 0.001); Snd.chT = 30; } }, 8200); }
  else { Snd.burst('goal', 0.5, { cut: 2400, pan: Fans.end() }); Snd.burst('sigh', 1.1); setTimeout(() => Snd.burst('jeer', 0.35), 1500); }
});
Bus.on('miss', (e) => { if (e.near) Snd.burst('ooh', 1.15); else if (rnd() < 0.6) Snd.burst('sigh', 0.7); }); Bus.on('post', (e) => { Snd.post(e.v); Snd.burst('ooh', 1.25); if (Snd.rec) setTimeout(() => Snd.burst('surge', 0.6), 700); });
Bus.on('save', (e) => { Snd.touch(14, e.x); if (e.easy || e.v < 13) return; const us = e.p && Fans.love(e.p.T); Snd.burst(us ? 'surge' : 'ooh', us ? 0.95 : 1.05); if (us && Snd.rec) setTimeout(() => Snd.burst('clap', 0.6), 900); });
Bus.on('award', (e) => { const T = M.teams[e.team]; if (e.label === 'PENALTY') { if (Fans.love(T)) Snd.burst('surge', 1.2); else { Snd.burst('boo', 1.1); Snd.burst('jeer', 0.8); } } else if (e.label === 'FOUL') { if (Fans.love(T)) Snd.burst(rnd() < 0.5 ? 'jeer' : 'surge', 0.5); else Snd.burst(rnd() < 0.6 ? 'boo' : 'sigh', 0.75); } else if (e.label === 'OFFSIDE' && Fans.love(M.teams[1 - e.team])) Snd.burst('sigh', 0.8); });
Bus.on('card', (e) => { const us = Fans.love(e.p.T); if (us) { Snd.burst('boo', e.card === 'red' ? 1.2 : 0.8); if (e.card === 'red') Snd.burst('jeer', 0.9); } else Snd.burst(e.card === 'red' ? 'surge' : 'clap', e.card === 'red' ? 1.1 : 0.6); });
Bus.on('setpiece', (e) => { if (Snd.rec && e.type === 'corner' && Fans.love(e.T)) Snd.burst('clap', 0.75); }); Bus.on('sub', (e) => { if (Snd.rec) Snd.burst('clap', 0.55); }); Bus.on('tackle', (e) => { if (Snd.rec && e.p && Fans.love(e.p.T) && rnd() < 0.35) Snd.burst(e.slide ? 'surge' : 'clap', 0.42); }); Bus.on('beat', (e) => { if (Snd.rec && e.by && Fans.love(e.by.T) && rnd() < 0.4) Snd.burst('surge', 0.4); });
/* ============================================================
   10b. MUSIC: the songs in assets/music play in the menus and while a match is paused.
   ============================================================ */
const Music = {
  DIR: 'assets/music/', L: [], i: -1, el: null, v: 0, bag: [], bad: new Set(), busy: false, shut: false, gn: null, shown: '',
  WANT: { menu: 1, hub: 1, pause: 0.75, stats: 0.45 },
  title: (f) => (f || '').replace(/\.[^.]+$/, '').replace(/_+/g, ' ').replace(/^\d{1,3}[ .-]+(?=\D)/, '').replace(/\s+/g, ' ').trim(),
  add(n) { try { n = decodeURIComponent(n); } catch (e) { /* a plain % in the name */ } n = n.split('/').pop(); if (/\.(mp3|m4a|aac|ogg|oga|opus|wav|flac|webm)$/i.test(n) && !this.L.includes(n)) this.L.push(n); },
  /* A web page cannot look inside a folder by itself. songs.js lists the songs; when the game is online the folder is also asked directly, so new songs appear without touching the list. */
  async find() {
    await new Promise((ok) => { const s = document.createElement('script'); s.src = this.DIR + 'songs.js' + (IS_FILE ? '' : `?${Math.floor(Date.now() / 6e4)}`); s.onload = s.onerror = ok; document.head.append(s); }); for (const n of window.FL_SONGS || []) this.add(n); if (IS_FILE) return;
    const h = location.hostname.match(/^([^.]+)\.github\.io$/i); try {
      if (h) { const p = location.pathname.split('/').filter((q) => q && !/\.html?$/i.test(q)), repo = p.length ? p[0] : `${h[1]}.github.io`, sub = p.slice(1).map((q) => q + '/').join(''), c = store.get('songs', null); if (c && c.repo === repo && Date.now() - c.at < 36e5) { for (const n of c.l) this.add(encodeURIComponent(n)); return; } const r = await fetch(`https://api.github.com/repos/${h[1]}/${repo}/contents/${sub}${this.DIR.slice(0, -1)}`); if (r.ok) { const l = (await r.json()).filter((f) => f.type === 'file').map((f) => f.name); store.set('songs', { repo, at: Date.now(), l }); for (const n of l) this.add(encodeURIComponent(n)); } }
      else if (!window.FL_ASSETS) { const r = await fetch(this.DIR); if (r.ok && /html/.test(r.headers.get('content-type') || '')) for (const m of (await r.text()).matchAll(/href="([^"?#]+)"/g)) this.add(m[1].replace(/&amp;/g, '&')); }
    } catch (e) { /* the list is enough */ }
  },
  async init() { await this.find(); if (!this.L.length) return; const a = this.el = new Audio(); a.preload = 'none'; a.onended = () => this.next(); a.onerror = () => { if (a.src) this.fail(); }; a.volume = 0.5; this.fixed = a.volume !== 0.5; a.volume = 0; setInterval(() => this.tick(), 50); document.addEventListener('visibilitychange', () => this.tick()); $('npn').onclick = (e) => { e.stopPropagation(); this.next(); }; },
  live() { return !!(this.el && !this.el.paused); },
  /* Browsers only allow sound after a click, tap or key press. */
  wake() { this.shut = false; if (this.el && this.fixed && !this.gn && !IS_FILE && Snd.c) { try { this.gn = Snd.c.createGain(); this.gn.gain.value = this.v; Snd.c.createMediaElementSource(this.el).connect(this.gn).connect(Snd.c.destination); } catch (e) { this.gn = null; } } },
  goal() { return document.hidden || CFG.mute || !CFG.music ? 0 : CFG.vol * CFG.mvol * (this.WANT[Game.st] || 0) * (Com.cur ? 0.45 : 1); },
  level() { if (this.gn) this.gn.gain.value = this.v; else if (this.el) this.el.volume = clamp(this.v, 0, 1); },
  tick() {
    const a = this.el, g = this.goal(), d = g - this.v; if (g > 0 && a.paused && !this.busy && !this.shut) { if (this.i < 0) this.next(); else this.go(); }
    if (abs(d) > 0.001 && (g === 0 || !a.paused)) { this.v = abs(d) < 0.004 ? g : this.v + d * (d > 0 ? 0.07 : 0.17); this.level(); } if (g === 0 && this.v < 0.012 && !a.paused) { this.v = 0; this.level(); a.pause(); Snd.stage(Game.st); }
    const s = this.live() && ['home', 'menu', 'pause', 'sett', 'car', 'cnew'].includes(Menu.cur) ? this.L[this.i] : ''; if (s !== this.shown) { this.shown = s; $('np').classList.toggle('on', !!s); if (s) text($('npt'), this.title(s)); }
  },
  go() { this.busy = true; const p = this.el.play(); if (p) p.then(() => { this.busy = false; Snd.stage(Game.st); }).catch((e) => { this.busy = false; if (e.name === 'NotAllowedError') this.shut = true; else if (e.name !== 'AbortError') this.fail(); }); else this.busy = false; },
  play(i) { this.i = i; this.bag = this.bag.filter((q) => q !== i); this.v = min(this.v, 0.02); this.el.src = this.DIR + encodeURIComponent(this.L[i]); if ('mediaSession' in navigator && window.MediaMetadata) navigator.mediaSession.metadata = new MediaMetadata({ title: this.title(this.L[i]), artist: 'Floodlight 90' }); if (this.goal() > 0 && !this.shut) this.go(); if (Game.st === 'hub') toast(`\u266a ${this.title(this.L[i])}`); },
  /* Shuffled, and every song gets its turn before any comes round again. */
  next() {
    const ok = this.L.map((n, i) => i).filter((i) => !this.bad.has(i)); if (!ok.length) return; const fits = (q) => ok.includes(q) && (q !== this.i || ok.length === 1);
    for (let k = 0; k < 2; k++) { const j = this.bag.findIndex(fits); if (j >= 0) { this.play(this.bag[j]); return; } this.bag = ok.slice().sort(() => rnd() - 0.5); }
  },
  fail() { if (this.i < 0) return; console.info('[music] could not play', this.L[this.i]); this.bad.add(this.i); if (this.bad.size < this.L.length) this.next(); else this.shut = true; },
};

/* ============================================================
   14. COMMENTARY: a lead commentator and a co-commentator
   Every line is a short clip rendered offline with synthetic voices. This module listens to the match,
   decides who should say what, and joins clips together ("Two one to" + "Aurora City").
   Priorities: 0 filler, 1 names and small talk, 2 danger and stoppages, 3 shots, 4 outcomes, 5 goals.
   ============================================================ */
const SCI = { '1-0': 0, '2-0': 1, '3-0': 2, '4-0': 3, '5-0': 4, '1-1': 5, '2-1': 6, '3-1': 7, '4-1': 8, '5-1': 9, '2-2': 10, '3-2': 11, '4-2': 12, '5-2': 13, '3-3': 14, '4-3': 15, '5-3': 16, '4-4': 17 };
const Com = {
  pk: null, clip: {}, cat: {}, bag: {}, buf: new Map(), cap: IS_TOUCH ? 90 : 150, cur: null, q: [], used: {}, end: 0, coEnd: 0, log: [], fail: false,
  on() { return CFG.comm && !!this.pk && !!Snd.c && Snd.c.state === 'running'; },
  live() { return this.on() && Game.st === 'play' && Game.speed === 1; },
  /* ---- Clips: the pack is fetched once in the background, then clips are decoded only as they are needed ---- */
  async load() {
    if (this.pk || this.busy || this.fail || !CFG.comm) return; this.busy = true;
    try {
      const k = openPack(await fetchBin('commentary.bin')); this.index(k);
      try { this.dc = new OfflineAudioContext(1, 1, 24000); } catch (e) { this.dc = Snd.c; } this.pk = k; this.warm();
    } catch (e) { this.fail = true; console.info('[commentary] not available:', e.message); } this.busy = false;
  },
  index(k) { let o = k.base; for (const [id, n, d, lv, t] of k.m.clips) { this.clip[id] = { id, o, n, d, lv, t, co: id[0] === 'C', src: k.buf }; o += n; const c = id.slice(0, id.lastIndexOf('_')); (this.cat[c] = this.cat[c] || []).push(id); } },
  /* Countries, their players' names and the tournament lines. Fetched the first time a national team is about to play. */
  async nations() { if (this.nt || !CFG.comm) return; this.nt = 1; try { while (this.busy) await new Promise((r) => setTimeout(r, 200)); if (!this.pk) await this.load(); this.index(openPack(await fetchBin('commentary_nations.bin'))); this.bag = {}; this.nt = 2; if (M.teams.length && M.teams[0].club.nat) this.warm(); } catch (e) { this.nt = 0; console.info('[commentary] national names not available:', e.message); } },
  has(id) { return !!this.clip[id]; },
  get(id) {                                                  // decoded clip, or undefined while it is being prepared
    const c = this.clip[id]; if (!c) return null; const h = this.buf.get(id); if (h !== undefined) { this.buf.delete(id); this.buf.set(id, h); return h || undefined; } this.buf.set(id, 0);
    const done = (b) => { const d = b.getChannelData(0); let i = 0; while (i < d.length && abs(d[i]) < 0.012) i++; this.buf.set(id, { b, o: max(0, i / b.sampleRate - 0.012) }); if (this.buf.size > this.cap) for (const k of this.buf.keys()) { if (this.buf.size <= this.cap) break; if (this.buf.get(k) && !this.pin.has(k)) this.buf.delete(k); } };
    const s = c.src.slice(c.o, c.o + c.n), r = this.dc.decodeAudioData(s, done, () => this.buf.delete(id)); if (r && r.catch) r.catch(() => {}); return undefined;
  },
  pin: new Set(),
  warm() {                                                   // the names on the pitch and the next pick of every urgent category are kept decoded
    if (!this.pk) return; this.pin.clear(); for (const p of M.players) for (const k of ['name', 'namex']) this.pin.add(`L_${k}_${p.info.last}`); for (const T of M.teams) for (const k of ['club', 'clubx']) this.pin.add(`L_${k}_${T.club.code}`); for (const id of this.pin) this.get(id);
    for (const c of ['shot', 'longshot', 'header', 'save', 'easysave', 'wide', 'over', 'post', 'blocked', 'goal', 'goallong', 'goalhead', 'goalcurl', 'through', 'cross', 'oneonone', 'kickoff', 'forward', 'tackle', 'slide', 'corner', 'foul', 'offside', 'box', 'beat', 'counter', 'left', 'right', 'intercept']) this.next('L_' + c);
  },
  next(c, ok) {                                              // peek at the next clip of a shuffled bag and get it decoded early
    const all = this.cat[c]; if (!all) return null; let b = this.bag[c]; if (!b || !b.length) { b = this.bag[c] = all.slice(); for (let i = b.length - 1; i > 0; i--) { const j = floor(rnd() * (i + 1)); [b[i], b[j]] = [b[j], b[i]]; } if (b.length > 1 && b[b.length - 1] === this.used[c]) b.unshift(b.pop()); }
    let i = b.length - 1; if (ok) { while (i >= 0 && !ok.includes(+b[i].slice(b[i].lastIndexOf('_') + 1))) i--; if (i < 0) { const l = all.filter((x) => ok.includes(+x.slice(x.lastIndexOf('_') + 1))), m = l.filter((x) => x !== this.used[c]); const id = pick(m.length ? m : l); this.get(id); return id; } } this.get(b[i]); return b[i];
  },
  take(c, ok) { const id = this.next(c, ok); if (!id) return null; const b = this.bag[c], i = b.indexOf(id); if (i >= 0) b.splice(i, 1); this.used[c] = id; this.next(c); return id; },
  /* ---- Speaking ---- */
  say(parts, o = {}) {                                       // parts: 'L_goal', ['L_save', [0, 4]], or an exact clip id prefixed with '='
    if (!this.on()) return false; const ids = []; for (const p of [].concat(parts)) { const id = Array.isArray(p) ? this.take(p[0], p[1]) : p[0] === '=' ? (this.clip[p.slice(1)] ? p.slice(1) : null) : this.take(p); if (id) { ids.push(id); this.get(id); } } if (!ids.length) return false;
    const n = this.now(), pri = o.pri || 0; this.q.push({ ids, pri, t: n + (o.wait || 0), exp: n + (o.wait || 0) + (o.ttl || 0.7), gap: o.gap === undefined ? 0.03 : o.gap, calm: o.calm, tag: o.tag }); return true;
  },
  now() { return Snd.c ? Snd.c.currentTime : 0; },
  stop(f = 0.07) { const c = this.cur; if (c) { const n = this.now(); for (const s of c.src) { s.a.gain.cancelScheduledValues(n); s.a.gain.setTargetAtTime(0, n, f / 3); try { s.s.stop(n + f + 0.05); } catch (e) { /* already finished */ } } this.end = n; this.cur = null; } this.caption(''); },
  clear(pri = 9) { this.q = this.q.filter((u) => u.pri > pri); },
  hush() { this.q.length = 0; this.stop(0.15); this.duck(false); },
  talking() { return !!this.cur; },
  quiet() { return this.cur ? 0 : this.now() - this.end; },
  cd(k, s) { const n = this.now(), l = this.cdT[k] || -999; if (n - l < s) return false; this.cdT[k] = n; return true; }, cdT: {},
  bus() {                                                    // voices bypass the crowd's compressor so a roar never swallows a line
    if (this.vb) return this.vb; const c = Snd.c, i = this.vb = c.createGain(), h = c.createBiquadFilter(), k = c.createDynamicsCompressor(); h.type = 'highpass'; h.frequency.value = 85; k.threshold.value = -18; k.ratio.value = 3; k.attack.value = 0.004; k.release.value = 0.14; this.vol = c.createGain(); this.volume(); i.connect(h).connect(k).connect(this.vol).connect(c.destination); return i;
  },
  volume() { if (this.vol) this.vol.gain.setTargetAtTime(CFG.mute || !CFG.comm ? 0 : CFG.vol * CFG.cvol * 1.35, this.now(), 0.04); },
  duck(on, lv = 0) { if (Snd.dk) Snd.dk.gain.setTargetAtTime(on ? (lv > 1 ? 0.74 : 0.56) : 1, this.now(), on ? 0.06 : 0.35); },
  caption(t) { const e = this.el || (this.el = document.getElementById('cap')); if (e.__t !== t) { e.__t = t; e.textContent = t; e.classList.toggle('on', !!t && CFG.capt); } },
  start(u) {
    const c = Snd.c, bus = this.bus(), src = []; let t = max(this.now() + 0.005, this.end + 0.02), lv = 0; const t0 = t;
    for (const id of u.ids) { const h = this.get(id), k = this.clip[id], s = c.createBufferSource(), a = c.createGain(), d = min(k.d + 0.012, h.b.duration - h.o); s.buffer = h.b; lv = max(lv, k.lv); a.gain.setValueAtTime([0.9, 0.97, 1.05, 1.12][k.lv], t); s.connect(a).connect(bus); s.start(t, h.o); src.push({ s, a, t, id }); t += d + u.gap; } t -= u.gap;
    this.cur = { ...u, src, end: t, i: -1, lv }; this.duck(true, lv); this.log.push([+t0.toFixed(2), u.ids.map((i) => this.clip[i].t).join(' '), u.pri]); if (this.log.length > 400) this.log.shift();
  },
  tick(dt) {
    if (!this.on()) { if (this.cur) this.hush(); return; } const n = this.now(), c = this.cur;
    if (c) { if (n >= c.end - 0.02) { this.end = c.end; if (this.clip[c.ids[0]].co) this.coEnd = n; this.cur = null; this.duck(false); this.caption(''); } else { let i = c.src.length - 1; while (i > 0 && n < c.src[i].t) i--; if (i !== c.i) { c.i = i; this.caption(this.clip[c.src[i].id].t); } } }
    let b = null; for (let i = this.q.length - 1; i >= 0; i--) { const u = this.q[i]; if (n > u.exp) { this.q.splice(i, 1); continue; } if (n >= u.t && (!b || u.pri >= b.pri)) b = u; }
    if (b && b.ids.every((id) => this.get(id))) { const k = this.cur, left = k ? k.end - n : 0; if (!k || (b.pri > k.pri && (left > 0.4 || b.pri > k.pri + 1) && (b.pri > 2 || b.pri > k.pri + 1))) { if (k) this.stop(); this.q.splice(this.q.indexOf(b), 1); this.start(b); } }
    if (Game.st === 'play' && Game.speed === 1) this.watch(dt);
  },

  /* ---- Reading the game ---- */
  reset() { this.hush(); this.did = false; this.told = 0; this.inB = false; this.lastSp = null; this.sp = null; this.pt = undefined; this.tk = -9; if (this.pk) this.warm(); else this.load(); if (M.teams.some((t) => t.club.nat)) this.nations(); this.cdT = {}; this.shot = null; this.lastN = {}; this.ko = null; this.near = 0; this.tm = [0, 0]; this.said = {}; this.fill = 9; this.co = 14; this.thr = null; this.log.length = 0; },
  lastN: {}, said: {}, tm: [0, 0], fill: 9, co: 14,
  intro() {                                                  // called every frame of the opening scene: starts as soon as the voices are ready
    if (this.did || !this.on() || this.nt === 1) return; this.did = true; const C = M.comp, [H, A] = M.teams.map((t) => `L_club_${t.club.code}`), k = C && C.k, comp = C ? (C.nat ? 'L_compNAT' : C.lg && !C.cup ? 'L_comp' + C.lg : null) : null; this.say(comp && this.cat[comp] && chance(0.8) ? comp : 'L_welcome', { pri: 2, wait: 0.5, ttl: 6 }); if (this.has(H) && this.has(A)) this.say([`=L_fixture_${chance(0.5) ? 0 : 1}`, '=' + H, 'L_against', '=' + A], { pri: 2, wait: 0.6, ttl: 9, gap: 0.05 });
    if (k && this.cat['L_' + k]) this.say('L_' + k, { pri: 2, wait: 0.8, ttl: 11 }); else this.say(M.rain ? 'L_rain' : 'L_clear', { pri: 1, wait: 2, ttl: 11 }); this.say(k && this.cat['C_' + k] && chance(0.75) ? 'C_' + k : C && C.nat && chance(0.6) ? 'C_nation' : 'C_intro', { pri: 1, wait: 3, ttl: 13 }); if (C && C.nat && chance(0.6)) this.say('L_anthem', { pri: 1, wait: 6, ttl: 7 });
  },
  begin() { this.did = true; this.clear(9); if (this.cur && this.cur.end - this.now() > 1.1) this.stop(0.25); if (M.clock < 1) this.ko = 'kickoff'; },
  replay(second) { if (second ? chance(0.5) : true) this.say(second ? 'C_replay' : 'L_replay', { pri: 1, wait: second ? 0.2 : 0.45, ttl: 1.6 }); },
  u(p) { return p.x * p.T.dir / (P.L / 2); },                // -1 own goal line, +1 opposition goal line
  name(p, x) { return `=L_name${x ? 'x' : ''}_${p.info.last}`; },
  scoreParts(x) { const [a, b] = M.score, h = max(a, b), l = min(a, b), i = SCI[`${h}-${l}`]; if (i === undefined) return []; const c = `L_club${x ? 'x' : ''}_${M.teams[a > b ? 0 : 1].club.code}`; return h === l || !this.has(c) ? [`=L_score_${i}`] : [`=L_scoreto_${i}`, '=' + c]; },
  ahead(p) { const g = p.T.dir * P.L / 2; let n = 0; for (const q of other(p.T).players) if (!q.out && !q.gk && (q.x - p.x) * p.T.dir > 0.4 && abs(q.z - lerp(p.z, 0, sat((q.x - p.x) / (g - p.x || 1)))) < 7) n++; return n; },
  watch(dt) {
    const pl = M.state === 'play', o = ball.owner, n = this.now(), min_ = M.clock / 60; if (pl) { this.tm[0] *= 1 - dt / 40; this.tm[1] *= 1 - dt / 40; this.tm[M.poss] += dt; } if (this.shot && M.t - this.shot.t > 3.2) this.shot = null;
    if (pl && o && !o.gk && !this.cur) {
      const u = this.u(o), sp = hypot(o.vx, o.vz), D = hypot(o.T.dir * P.L / 2 - o.x, o.z);
      if (D < 30 * P.k && D > 9 && u > 0.35 && abs(o.z) < 17 && (o.vx * o.T.dir > 3.5) && this.ahead(o) === 0 && this.cd('one', 16)) { this.say('L_oneonone', { pri: 3, ttl: 0.4 }); return; }
      if (inBox(o.x, o.z, o.T.dir) && !this.inB && this.quiet() > 0.25 && this.cd('box', 14)) { this.inB = true; this.say('L_box', { pri: 2, ttl: 0.35 }); return; } this.inB = inBox(o.x, o.z, o.T.dir);
      if (o.T.phase === 'counter' && u > -0.25 && u < 0.6 && sp > 5 && o.vx * o.T.dir > 3 && this.quiet() > 0.4 && this.cd('ctr', 48)) { this.say('L_counter', { pri: 2, ttl: 0.4 }); if (chance(0.4) && this.cd('cctr', 240)) this.say('C_counter', { pri: 0, wait: 5, ttl: 3 }); return; }
      if (u > 0.22 && u < 0.8 && abs(o.z) > P.W * 0.31 && sp > 4.6 && o.hold > 0.6 && this.quiet() > 0.7 && this.cd('flank', 13)) { this.say(o.z * o.T.dir < 0 ? 'L_left' : 'L_right', { pri: 1, ttl: 0.4 }); return; }
      if (u > 0.12 && u < 0.72 && sp > 5.4 && o.hold > 1.1 && o.vx * o.T.dir > 3 && this.quiet() > 0.8 && this.cd('fwd', 13)) { this.say([['L_forward', o.T.phase === 'counter' ? [1, 2, 9] : u > 0.4 ? [3, 5, 6, 7, 10, 11, 13] : [0, 1, 4, 6, 8, 9, 10, 12]]], { pri: 1, ttl: 0.4 }); return; }
    }
    if (!pl || this.cur || this.q.length) return; const q = this.quiet(), calm = M.excite < 0.3 && !M.shot; this.fill -= dt; this.co -= dt; if (!calm || q < 1.6) return;
    if (this.co < 0 && q > 1.8) { const l = this.coPick(min_); this.co = rand(17, 30); this.fill = max(this.fill, 5); if (l) { this.say(l, { pri: 0, ttl: 1.2 }); return; } }
    if (this.fill < 0) { const l = this.leadPick(min_); this.fill = rand(6.5, 12); if (l) this.say(l, { pri: 0, ttl: 0.8 }); }
  },
  once(k) { if (this.said[k]) return false; this.said[k] = 1; return true; },
  coPick(m) {
    const [a, b] = M.score, d = abs(a - b), t = this.tm[0] + this.tm[1] || 1, hot = max(...this.tm) / t; if (M.rain && this.once('crain')) return 'C_rain'; if (m > 12 && chance(0.12) && this.cd('ckick', 60)) return 'C_kickabout'; if (m > 88 && d === 1 && this.once('clate')) return 'C_late'; if (m > 70 && this.once('ctired')) return 'C_tired'; if (m > 32 && !a && !b && this.once('cnil')) return 'C_nilnil'; if (m > 55 && d === 1 && this.once('cahead')) return 'C_ahead'; if (hot > 0.8 && t > 22 && this.cd('cpress', 70)) return 'C_pressure'; return 'C_build';
  },
  leadPick(m) {
    const [a, b] = M.score, t = this.tm[0] + this.tm[1] || 1, hot = this.tm[M.poss] / t, H = M.half === 2; if (m > 86 && H && this.once('l3')) return [['L_late', [2]]]; if (m > 79 && m < 81.5 && this.once('l2')) return [['L_late', [1]]]; if (m > 82 && H && !this.said.l2 && this.once('l1')) return [['L_late', [0]]];
    if (m > 24 && !a && !b && this.cd('nil', 95)) return 'L_nilnil'; if (a === b && a && m > 50 && this.once('lvl' + a)) return 'L_level'; if (hot > 0.78 && t > 20 && abs(ball.x) > P.L * 0.16 && this.cd('press', 60)) return 'L_pressure'; for (const [i, k] of [[0, 15], [1, 30], [2, 60], [3, 75]]) if (m > k && m < k + 3 && this.once('t' + i)) return `=L_time_${i}`; if (m > 8 && this.cd('crowd', 95)) return 'L_crowd'; return ball.owner && !ball.owner.gk && this.u(ball.owner) < 0.4 ? 'L_build' : null;
  },
};

/* ---- Match events ---- */
Bus.on('trap', ({ p }) => {
  if (!Com.live() || M.state !== 'play') return; const n = Com.now(), th = Com.thr; Com.thr = null; if (th && th.p.team === p.team && M.t - th.t < 3 && Com.u(p) > 0.4 && Com.ahead(p) < 2 && Com.cd('thru2', 11)) { Com.say([['L_through', [2, 3, 5]]], { pri: 2, ttl: 0.35 }); return; }
  const turn = Com.pt !== undefined && Com.pt !== p.team; Com.pt = p.team; if (p.gk || Com.cur) return; const u = Com.u(p), hot = u > 0.42 || M.excite > 0.42; if (turn && M.t - (Com.tk || -9) > 1.2 && Com.quiet() > 0.7 && chance(0.34) && Com.cd('int', 9)) { Com.say('L_intercept', { pri: 1, ttl: 0.4 }); return; }
  if (Com.quiet() < (hot ? 0.2 : rand(0.4, 1.5)) || n - (Com.lastN[p.id] || -99) < (hot ? 4 : 7.5) || !chance(hot ? 0.92 : 0.84)) return; const q = p.info.src, bio = !hot && M.comp && q && Com.quiet() > 1 && !Com.said['b' + p.id] && Com.cd('bio', 75) ? (q.age <= 19 ? 'L_teen' : q.st && q.st.g > 4 ? 'L_hotform' : q.since && Mg.S && q.since === Mg.S.yr && q.st && q.st.ap < 12 ? 'L_newboy' : null) : null; if (bio) Com.said['b' + p.id] = 1; if (Com.say(bio ? [Com.name(p, false), bio] : Com.name(p, hot), { pri: 1, ttl: 0.35, gap: bio ? 0.12 : 0.03 })) Com.lastN[p.id] = n;
});
Bus.on('windup', ({ p, type }) => {                         // the call starts as the leg swings back, so it lands with the strike
  if (!Com.live() || type !== 'shot' || M.sp && M.sp.type === 'penalty') return; const D = hypot(p.T.dir * P.L / 2 - ball.x, ball.z); if (Com.u(p) < 0) return; Com.clear(2); Com.say([D > 23.5 ? ['L_longshot', D > 25 && D < 32 ? [0, 1, 2] : [0, 1]] : 'L_shot'], { pri: 3, ttl: 0.3 });
});
Bus.on('kick', ({ p, type, D, to, tx, tz }) => {
  Com.sp = Com.lastSp ? { type: Com.lastSp, t: M.t } : null; Com.lastSp = null; if (!Com.live()) return; const k = Com.ko; if (k) { Com.ko = null; Com.say('L_' + k, { pri: k === 'restart' ? 1 : 2, ttl: k === 'restart' ? 1 : 2.4 }); if (k === 'kickoff') Com.say('C_afterkick', { pri: 0, wait: 7, ttl: 6 }); return; }
  if (type === 'punt') { if (chance(0.5) && Com.cd('gkl', 22)) Com.say('L_gklong', { pri: 1, ttl: 0.6 }); return; }
  if (type === 'shot' || (type === 'head' && M.shot)) { Com.shot = { t: M.t, p, D: D || M.shot.D, head: type === 'head', fin: M.shot && M.shot.fin }; if (type === 'head') { Com.clear(2); Com.say('L_header', { pri: 3, ttl: 0.3 }); } return; }
  const u = Com.u(p); if (type === 'cross') { if (Com.cd('cross', 5)) Com.say('L_cross', { pri: 2, ttl: 0.35 }); return; }
  if (type === 'through') { Com.thr = { p, t: M.t }; if (u > -0.1 && to && Com.u(to) > 0.25 && chance(0.6) && Com.cd('thru', 9)) Com.say([['L_through', [0, 1, 4]]], { pri: 2, ttl: 0.35 }); return; }
  if (type === 'lob' && to && !Com.cur) { const dz = abs(tz - p.z), dx = (tx - p.x) * p.T.dir; if (dz > 26 * P.k && dz > abs(dx) && Com.cd('sw', 22)) Com.say([['L_switch', [0, 1]]], { pri: 1, ttl: 0.5 }); else if (dx > 26 * P.k && Com.cd('sw', 22)) Com.say([['L_switch', [2]]], { pri: 1, ttl: 0.5 }); return; }
  if ((type === 'clear' || type === 'head') && u < -0.62 && M.excite > 0.3 && chance(0.6) && Com.cd('clr', 9)) Com.say('L_clear2', { pri: 2, ttl: 0.5 });
});
Bus.on('save', (e) => {
  if (!Com.live() || M.pso) return; const s = Com.shot || (e.sh ? { t: M.t } : null), pen = Com.sp && Com.sp.type === 'penalty' && M.t - Com.sp.t < 2.5; Com.shot = null; const y = e.y; if (pen) { Com.clear(9); Com.say('L_pensave', { pri: 5, ttl: 1.2 }); Com.say('C_save', { pri: 1, wait: 2.4, ttl: 4 }); return; } if (e.caught && (e.easy || e.v < 14)) { if (s || chance(0.25) && Com.cd('gather', 14)) Com.say([['L_easysave', s ? [0, 1, 3] : [2, 3]]], { pri: s ? 4 : 1, ttl: 0.9 }); return; } if (!s && e.v < 12) return;
  Com.clear(3); Com.say([['L_save', [0, 1, 2, 5, 6, 8, 10].concat(y < 0.9 ? [3] : [], e.caught ? [] : [4, 7, 9])]], { pri: 4, ttl: 0.9 }); if (chance(0.55)) Com.say([['C_save', e.v > 21 ? [1, 2, 3, 5, 6] : [1, 2, 4, 5]]], { pri: 1, wait: 1.7, ttl: 3.2, tag: 'co' });
});
const missCall = (near) => { if (Com.sp && Com.sp.type === 'penalty' && M.t - Com.sp.t < 2.5) { Com.clear(9); Com.say('L_penmiss', { pri: 5, ttl: 1.2 }); Com.say('C_penmiss', { pri: 1, wait: 2.4, ttl: 4 }); return; } const y = ball.y, z = abs(ball.z); if (y > P.gh) Com.say([['L_over', y > 5 ? [0, 1, 3] : [0, 2]]], { pri: 4, ttl: 0.9 }); else Com.say([['L_wide', near || z < P.gw / 2 + 1.3 ? [0, 1] : [2, 3]]], { pri: 4, ttl: 0.9 }); if (chance(0.6)) Com.say([['C_miss', y > P.gh ? [0, 1, 2, 3, 4, 5] : [0, 1, 3, 4, 5, 6, 7]]], { pri: 1, wait: 1.5, ttl: 3 }); };
Bus.on('miss', (e) => { if (!Com.live() || !Com.shot || M.pso) return; Com.shot = null; Com.clear(3); missCall(e.near); });
Bus.on('post', (e) => { if (!Com.live() || e.v < 5) return; Com.clear(3); Com.say('L_post', { pri: 4, ttl: 0.8 }); if (chance(0.75)) Com.say('C_post', { pri: 1, wait: 2, ttl: 3.4 }); });
Bus.on('blocked', () => { if (!Com.live()) return; Com.shot = null; if (chance(0.8)) Com.say('L_blocked', { pri: 4, ttl: 0.6 }); });
Bus.on('throw', ({ p }) => { if (Com.live() && p.gk && chance(0.5) && Com.cd('gks', 26)) Com.say('L_gkshort', { pri: 1, ttl: 0.6 }); });
Bus.on('beat', ({ p }) => { if (Com.live() && Com.u(p) > -0.2 && chance(0.7) && Com.cd('beat', 10)) Com.say('L_beat', { pri: 2, wait: 0.12, ttl: 0.5 }); });
Bus.on('tackle', (e) => { if (!Com.live()) return; Com.tk = M.t; Com.pt = e.p.team; if (e.slide ? chance(0.75) : chance(0.42) && Com.cd('tack', 6)) { Com.say(e.slide ? 'L_slide' : 'L_tackle', { pri: e.slide ? 2 : 1, ttl: 0.6 }); if (chance(e.slide ? 0.3 : 0.12) && Com.cd('ctack', 30)) Com.say('C_tackle', { pri: 0, wait: 1.1, ttl: 1.8 }); } });
Bus.on('goal', ({ g }) => {
  if (!Com.live()) return; Com.clear(9); const s = Com.shot, sp = Com.sp && M.t - Com.sp.t < 4 ? Com.sp.type : '', late = M.clock > (M.half === 2 ? 85 : 116) * 60 && abs(M.score[0] - M.score[1]) < 2, lvl = M.score[0] === M.score[1], h = s && s.head, D = g.D || 0; Com.shot = null;
  if (g.og) { Com.say('L_owngoal', { pri: 5, ttl: 2 }); Com.say('C_owngoal', { pri: 2, wait: 2, ttl: 5 }); return; }
  const me = g.team, you = 1 - me, gf = M.score[me], ga = M.score[you], hist = M.goals.slice(0, -1), wasBehind = (() => { let a = 0, b = 0, w = false; for (const q of hist) { if (q.team === me) a++; else b++; if (b > a) w = true; } return w; })();
  const c = sp === 'penalty' ? 'goalpen' : sp === 'freekick' && D > 15 ? 'goalfk' : D > 24.5 ? 'goallong' : h ? 'goalhead' : late ? 'goallate' : s && s.fin && chance(0.75) ? 'goalcurl' : 'goal', nm = Com.name(g.by, true), L = [`L_${c}`, nm]; const story = gf + ga === 1 ? 'L_opener' : gf === ga + 1 && wasBehind ? 'L_turned' : gf - ga >= 4 ? 'L_rout' : gf - ga === 2 && gf > 1 && ga === 0 ? 'L_cushion' : ga - gf === 1 && ga > 1 ? 'L_pullback' : gf + ga >= 5 ? 'L_thriller' : null;
  if (g.by.goals === 3) L.push('L_hattrick'); else if (lvl && !late) L.push('L_goallevel'); else if (story && !late && chance(0.8)) L.push(story);
  Com.say(L, { pri: 5, ttl: 2, gap: 0.22 }); const cc = { goalpen: 'C_goalpen', goallong: 'C_goallong', goalhead: 'C_goalhead', goalcurl: 'C_goalcurl' }[c]; const st = g.by.goals === 3 ? 'C_hattrick' : story === 'L_turned' ? 'C_turned' : story === 'L_rout' ? 'C_rout' : story === 'L_pullback' ? 'C_pullback' : story === 'L_thriller' ? 'C_thriller' : story === 'L_opener' && M.clock > 25 * 60 ? 'C_first' : null; Com.say(st && chance(0.7) ? st : cc && chance(0.8) ? cc : 'C_goal', { pri: 2, wait: 2.6, ttl: 5 });
});
Bus.on('award', ({ type, label }) => {
  if (!Com.live()) return; const sh = Com.shot; if (label === 'GOAL KICK') { if (sh) { Com.shot = null; Com.clear(3); missCall(false); } else if (chance(0.3)) Com.say('L_goalkick', { pri: 1, ttl: 0.8 }); return; } Com.shot = null;
  if (label === 'CORNER') { if (chance(0.7)) Com.say('L_corner', { pri: 2, ttl: 1.8 }); } else if (label === 'THROW-IN') { if (chance(0.22) && Com.cd('thr', 20)) Com.say('L_throw', { pri: 1, ttl: 0.6 }); }
  else if (label === 'OFFSIDE') { Com.clear(3); Com.say('L_offside', { pri: 3, ttl: 1.2 }); if (chance(0.4)) Com.say('C_offside', { pri: 1, wait: 1.6, ttl: 2.5 }); }
  else if (label === 'PENALTY') { Com.clear(4); Com.say('L_penalty', { pri: 4, ttl: 1.6 }); if (!M.cardK) Com.say('C_penalty', { pri: 1, wait: 2.4, ttl: 3.5 }); } else if (label === 'FOUL') { Com.clear(2); Com.say('L_foul', { pri: 3, ttl: 1.2 }); if (!M.cardK && chance(0.45)) Com.say('C_foul', { pri: 1, wait: 1.5, ttl: 2.6 }); }
});
Bus.on('card', ({ p, card }) => { if (!Com.live()) return; const r = card === 'red'; Com.say([r ? 'L_red' : 'L_yellow', Com.name(p, r)], { pri: 4, wait: 0.9, ttl: 3.4 }); Com.say(r ? 'C_red' : p.cards > 1 ? 'C_foul' : 'C_yellow', { pri: 1, wait: 3, ttl: 4 }); });
Bus.on('setpiece', ({ type, T }) => {
  Com.sp = null; Com.lastSp = type; if (!Com.pk || Game.st === 'menu') return; if (type === 'kickoff') { const g = M.goals.length; Com.ko = M.half === 2 && M.clock <= 45 * 60 + 1 ? 'half2' : isET() && M.clock <= HALF_AT[M.half] * 60 + 1 ? 'etkick' : M.clock < 1 ? 'kickoff' : chance(0.4) ? 'restart' : null; Com.shot = null; if (Com.on() && g && M.clock > 1 && Com.ko !== 'half2' && M.lastGoal && M.goals[g - 1] === M.lastGoal && Com.told !== g) { const l = M.lastGoal, x = l && l.by && !l.og && l.by.goals === 2 ? ['L_brace'] : []; Com.told = g; Com.clear(1); Com.say([...x, ...Com.scoreParts(true)], { pri: 2, wait: 0.35, ttl: 3, gap: 0.05 }); } return; }
  if (!Com.live()) return; const gd = M.sp ? M.sp.gd : 99; if (type === 'penalty' && M.pso) { Com.say(mustScore(T.id) ? 'L_mustscore' : chance(0.55) ? 'L_penup' : Com.name(M.sp.taker, false), { pri: 2, wait: 0.6, ttl: 2.2 }); } else if (type === 'penalty') Com.say('L_penwait', { pri: 2, wait: 0.7, ttl: 2 }); else if (type === 'freekick' && gd < 30 * P.k && gd > 14) Com.say('L_fkrange', { pri: 2, wait: 0.5, ttl: 1.6 }); else if (type === 'corner') { if (chance(0.3)) Com.say(Com.name(M.sp.taker, false), { pri: 1, wait: 0.5, ttl: 1.2 }); else if (chance(0.3) && Com.cd('ccor', 60)) Com.say('C_corner', { pri: 0, wait: 0.4, ttl: 1 }); }
});
Bus.on('added', ({ n }) => { if (Com.live()) Com.say(`=L_added_${n - 1}`, { pri: 2, wait: 0.4, ttl: 6 }); });
/* A penalty that decides whether his team stays in it. */
function mustScore(t) { const k = M.pso.k, o = 1 - t, sum = (l) => l.reduce((a, b) => a + b, 0), n = k[t].length, m = k[o].length; return n < 5 ? sum(k[t]) + (5 - n - 1) < sum(k[o]) : n < m && k[o][m - 1] === 1; }
Bus.on('pso', (e) => { if (!Com.live()) return; if (e.start) { Com.clear(9); Com.say('L_pens', { pri: 5, wait: 0.7, ttl: 4 }); Com.say('C_pens', { pri: 1, wait: 3, ttl: 5 }); return; } Com.clear(9); Com.shot = null; Com.say(e.ok ? 'L_pengoal' : 'L_penno', { pri: 5, ttl: 1.2 }); if (e.win >= 0) { const c = `L_clubx_${M.teams[e.win].club.code}`; Com.say(['L_penwin', ...(Com.has(c) ? ['=' + c] : [])], { pri: 5, wait: 1.1, ttl: 4, gap: 0.12 }); } else if (!e.ok && chance(0.4)) Com.say('C_penmiss', { pri: 1, wait: 1.4, ttl: 1.6 }); });
Bus.on('sub', (e) => { if (!Com.live() || !Com.cd('sub', 7)) return; const n = `L_name_${e.on.info.last}`; Com.say('L_sub', { pri: 2, wait: 0.5, ttl: 3 }); if (Com.has(n)) Com.say(['L_oncomes', '=' + n], { pri: 2, wait: 0.7, ttl: 5, gap: 0.03 }); if (chance(0.45)) Com.say('C_sub', { pri: 1, wait: 2.6, ttl: 5 }); });
Bus.on('cooling', () => { if (!Com.live()) return; Com.clear(9); Com.say('L_cool', { pri: 4, wait: 0.4, ttl: 3 }); Com.say('C_cool', { pri: 1, wait: 2.4, ttl: 5 }); });
Bus.on('coolend', () => { if (Com.live()) Com.say('L_back', { pri: 2, wait: 0.8, ttl: 3 }); });
Bus.on('extratime', () => { if (!Com.live()) return; Com.clear(9); Com.say('L_extra', { pri: 5, wait: 0.9, ttl: 4 }); Com.say('C_extra', { pri: 1, wait: 3, ttl: 8 }); });
Bus.on('ethalf', () => { if (!Com.live()) return; Com.clear(9); Com.say('L_ethalf', { pri: 5, wait: 0.7, ttl: 4 }); });
/* Bookings that cost a man the next match of the tournament. */
Bus.on('card', ({ p, card }) => { const q = p.info.src; if (!Com.live() || !M.comp || !M.comp.nat || !q || !(card === 'red' || q.yel)) return; Com.say('L_banned', { pri: 3, wait: 2.6, ttl: 5 }); if (chance(0.6)) Com.say('C_banned', { pri: 1, wait: 5, ttl: 5 }); });
/* Words over the pictures at half time and full time. */
Bus.on('shot', (e) => {
  if (!Com.on() || Game.st !== 'scene' || !Com.cat['L_htwalk']) return; const w = Scene.win, up = w >= 0 && M.teams[1 - w].club.ovr - M.teams[w].club.ovr >= 7;
  if (e.k === 'htwalk') { if (chance(0.7)) Com.say('L_htwalk', { pri: 1, wait: 0.6, ttl: 6 }); if (chance(0.4)) Com.say('C_htwalk', { pri: 1, wait: 3, ttl: 7 }); }
  else if (e.k === 'fthero' && e.hero) { const n = `L_namex_${e.hero.info.last}`; if (Com.has(n)) Com.say(['L_motm', '=' + n], { pri: 2, wait: 0.5, ttl: 6, gap: 0.06 }); if (chance(0.7)) Com.say('C_motm', { pri: 1, wait: 2.6, ttl: 6 }); }
  else if (e.k === 'ftsad') Com.say(up && chance(0.8) ? 'C_bigupset' : 'C_ftsad', { pri: 1, wait: 0.7, ttl: 5 }); else if (e.k === 'fthands' && chance(0.6)) Com.say('L_ftshake', { pri: 1, wait: 0.4, ttl: 3 }); else if (e.k === 'ftfans' && w >= 0) Com.say('L_ftjoy', { pri: 1, wait: 0.6, ttl: 3 }); else if (e.k === 'toss') Com.say('L_toss', { pri: 2, wait: 0.2, ttl: 3 });
});
Bus.on('halftime', () => { if (!Com.live()) return; Com.clear(9); Com.say(['L_half', ...Com.scoreParts(false)], { pri: 5, wait: 0.8, ttl: 4, gap: 0.14 }); Com.say('C_half', { pri: 1, wait: 2, ttl: 14 }); });
Bus.on('fulltime', () => { if (!Com.live()) return; Com.clear(9); const [a, b] = M.score, d = a === b; Com.say(['L_full', ...(d ? ['L_fulldraw'] : Com.has(`L_clubx_${M.teams[a > b ? 0 : 1].club.code}`) ? ['L_fullwin', `=L_clubx_${M.teams[a > b ? 0 : 1].club.code}`] : [])], { pri: 5, wait: 1, ttl: 5, gap: 0.12 }); const f = M.comp && M.comp.nat && Mg.S && Mg.nat ? Nats.fate() : M.comp && M.comp.cup && M.comp.k !== 'final' && M.mgr >= 0 && winner() >= 0 ? (winner() === M.mgr ? 'progress' : 'knocked') : null; if (f) Com.say('L_' + f, { pri: 3, wait: 2.4, ttl: 7 }); Com.say(d ? 'C_fulldraw' : 'C_fullwin', { pri: 1, wait: 3, ttl: 14 }); });
/* ============================================================
   14. INPUT: keyboard, native Gamepad API, touch. Every device can belong to a different player.
   ============================================================ */
const In = { keys: new Set(), touch: { x: 0, y: 0, id: null, spr: false }, scheme: 'wasd', last: 'kb' };
/* WASD both moves and acts in the brief. Whichever cluster you steer with becomes movement; the other becomes actions. */
const KACT = { arrows: { KeyS: 'pass', KeyW: 'through', KeyA: 'lob', KeyD: 'shoot' }, any: { KeyJ: 'pass', KeyL: 'through', KeyU: 'lob', KeyK: 'shoot' } };
const ARR = ['ArrowUp', 'ArrowDown', 'ArrowLeft', 'ArrowRight'];
/* Two people on one keyboard: each half has its own stick, buttons and modifiers. */
const HALF = {
  kbL: { up: 'KeyW', down: 'KeyS', left: 'KeyA', right: 'KeyD', run: 'ShiftLeft', close: 'KeyC', act: { KeyG: 'pass', KeyH: 'shoot', KeyT: 'lob', KeyY: 'through', KeyE: 'mod1', KeyQ: 'mod2' }, show: { pass: 'G', shoot: 'H', lob: 'T', through: 'Y', m1: 'E', m2: 'Q', run: 'Left Shift' } },
  kbR: { up: 'ArrowUp', down: 'ArrowDown', left: 'ArrowLeft', right: 'ArrowRight', run: 'ShiftRight', close: 'Slash', act: { KeyK: 'pass', KeyL: 'shoot', KeyI: 'lob', KeyO: 'through', KeyP: 'mod1', KeyU: 'mod2' }, show: { pass: 'K', shoot: 'L', lob: 'I', through: 'O', m1: 'P', m2: 'U', run: 'Right Shift' } },
};
/* Which player a device belongs to. Alone, you can swap between keyboard, pad and touch whenever you like. */
const seatBy = (dev) => (M.seats.length === 1 && M.seats[0].dev === 'any' ? M.seats[0] : M.seats.find((s) => s.dev === dev) || null);
const halves = () => M.seats.some((s) => HALF[s.dev]);
const actFor = (c) => KACT.any[c] || (In.scheme === 'arrows' ? KACT.arrows[c] : null);
function setMod(s, m, on) { if (!s || !!s.mods[m] === on) return; s.mods[m] = on; const C = s.ctl; if (m === 'mod2') { C.chip = on; if (on && Game.st === 'play') ctlDown(s, 'mod2'); } if (m === 'mod1') { C.fin = on; C.press2 = on; } }
function press(s, b) { if (Game.key() || !s) return; if (b === 'mod1' || b === 'mod2') { setMod(s, b, true); return; } if (b === 'through' && s.active && !userAttacks(s)) s.ctl.rush = true; ctlDown(s, b); }
function release(s, b) { if (!s) return; if (b === 'mod1' || b === 'mod2') { setMod(s, b, false); return; } if (b === 'through') s.ctl.rush = false; ctlUp(s, b); }
function letGo(s) { setMod(s, 'mod1', false); setMod(s, 'mod2', false); Object.assign(s.ctl, { charge: null, contain: false, rush: false, x: 0, z: 0 }); }
function keyAct(code, down) {
  if (halves()) { for (const s of M.seats) { const h = HALF[s.dev], a = h && h.act[code]; if (a) { (down ? press : release)(s, a); return true; } } return M.seats.some((s) => HALF[s.dev] && Object.values(HALF[s.dev]).includes(code)); }
  const s = seatBy('kb'), a = code === 'KeyE' ? 'mod1' : code === 'KeyQ' ? 'mod2' : actFor(code); if (a) (down ? press : release)(s, a); return false;
}
addEventListener('keydown', (e) => {
  if (e.target && /INPUT|SELECT|TEXTAREA/.test(e.target.tagName) && e.code !== 'Escape') return; if ([...ARR, 'Space', 'Tab', 'Slash'].includes(e.code)) e.preventDefault(); if (e.repeat) return; In.keys.add(e.code); if (In.last !== 'kb') Pad.mode(null); Snd.start();
  if (CFG.keys === 'auto') { if (ARR.includes(e.code)) In.scheme = 'arrows'; else if (KACT.any[e.code]) In.scheme = 'wasd'; } else In.scheme = CFG.keys;
  if (e.code === 'Escape') { Game.pause(); return; } if (e.code === 'Space') { Game.skip(); return; } if (Menu.cur === 'sides' && Sides.key(e.code)) return; if (keyAct(e.code, true)) return; if (e.code === 'KeyP') { Game.pause(); return; } if (e.code === 'KeyV') { Game.cycleCam(); return; } if (Game.st === 'play' && !M.seats.length && M.mgr !== undefined) { if (e.code === 'KeyT') Game.sheet(); if (e.code === 'KeyX') Game.pace(); } if (e.code === 'KeyF') { CFG.showFps = !CFG.showFps; saveCfg(); }
});
addEventListener('keyup', (e) => { In.keys.delete(e.code); keyAct(e.code, false); });
addEventListener('blur', () => { In.keys.clear(); for (const s of M.seats) letGo(s); });

/* ---- Controllers: any pad the browser can see. Standard pads are used as they are; older DirectInput and Linux pads are remapped. ---- */
const PADS = {
  xbox: { n: 'Xbox controller', g: ['A', 'B', 'X', 'Y', 'LB', 'RB', 'LT', 'RT', 'View', 'Menu'], c: ['g', 'r', 'b', 'y'] },
  ps: { n: 'PlayStation controller', g: ['\u2715', '\u25cb', '\u25a1', '\u25b3', 'L1', 'R1', 'L2', 'R2', 'Create', 'Options'], c: ['b', 'r', 'p', 'g'] },
  nin: { n: 'Switch controller', g: ['B', 'A', 'Y', 'X', 'L', 'R', 'ZL', 'ZR', '\u2212', '+'], c: ['w', 'w', 'w', 'w'] },
};
const padKind = (id) => (/054c|sony|dualsense|dualshock|playstation|^wireless controller/i.test(id) ? 'ps' : /057e|nintendo|joy-?con|switch|^pro controller/i.test(id) ? 'nin' : 'xbox');
const PADACT = { fifa: ['pass', 'shoot', 'lob', 'through'], pes: ['pass', 'lob', 'shoot', 'through'] };
const RAWD = [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11], RAWL = [0, 1, 2, 3, 4, 5, 'a2', 'a5', 6, 7, 9, 10];      // raw button order: DirectInput, and Linux xpad
class Joy {
  constructor(g) { this.i = g.index; this.dev = 'pad' + g.index; this.id = g.id; this.kind = padKind(g.id); this.name = PADS[this.kind].n; this.was = []; this.rs = false; this.dir = 0; this.rep = 0; this.o = { b: new Float32Array(17), x: 0, y: 0, rx: 0, ry: 0 }; this.st = { x: 0, y: 0, run: false, close: false, m: 0 }; }
  glyph(i) { return glyphOf(this.kind, i); }
  read(g) {                                                  // one layout for every pad: 17 buttons as 0..1, plus both sticks
    const o = this.o, v = (i) => { const q = g.buttons[i]; return q ? max(q.value || 0, q.pressed ? 1 : 0) : 0; }, ax = (i) => g.axes[i] || 0; o.x = ax(0); o.y = ax(1); o.rx = ax(2); o.ry = ax(3);
    if (g.mapping === 'standard') { for (let i = 0; i < 17; i++) o.b[i] = v(i); return o; } const lin = /045e|x-?box|xinput|x-input/i.test(g.id) && g.axes.length >= 8, T = lin ? RAWL : RAWD; for (let i = 0; i < 12; i++) o.b[i] = typeof T[i] === 'string' ? (ax(+T[i][1]) + 1) / 2 * (ax(+T[i][1]) ? 1 : 0) : v(T[i]); if (lin) { o.rx = ax(3); o.ry = ax(4); } else if (g.axes.length > 5) o.ry = ax(5);
    let hx = 0, hy = 0; if (g.axes.length > 9) { const h = g.axes[9]; if (h >= -1.01 && h <= 1.01) { const k = Math.round((h + 1) * 3.5) % 8 * PI / 4; hx = Math.round(sin(k)); hy = -Math.round(cos(k)); } } else if (g.axes.length >= 8) { hx = Math.round(ax(6)); hy = Math.round(ax(7)); } o.b[12] = hy < 0 ? 1 : 0; o.b[13] = hy > 0 ? 1 : 0; o.b[14] = hx < 0 ? 1 : 0; o.b[15] = hx > 0 ? 1 : 0; return o;
  }
  poll(g, dt) {
    this.g = g; const o = this.read(g), dn = (i) => o.b[i] > (i === 6 || i === 7 ? 0.3 : 0.45), play = Game.st === 'play', seat = seatBy(this.dev), st = this.st; let x = 0, y = 0; const m = hypot(o.x, o.y);
    if (m > 0.2) { const s = min(1, (m - 0.2) / 0.72) / m; x = o.x * s; y = -o.y * s; if (m > 0.4) Pad.mode(this); } if (dn(14)) x = -1; if (dn(15)) x = 1; if (dn(12)) y = 1; if (dn(13)) y = -1;
    for (let i = 0; i < 17; i++) {
      const d = dn(i), w = !!this.was[i]; if (d === w) continue; this.was[i] = d; if (d) { Pad.mode(this); Snd.start(); } const a = i < 4 ? PADACT[CFG.pad][i] : i === 5 ? 'mod1' : i === 4 ? 'mod2' : null;
      if (play && d && !seat && M.mgr !== undefined && (i === 3 || i === 5)) { if (i === 3) Game.sheet(); else Game.pace(); continue; }
      if (play) { if (a) (d ? press : release)(seat, a); else if (d && i === 9) { if (!Game.skip()) Game.pause(); } else if (d && i === 8) Game.cycleCam(); continue; }
      if (!d) { if (a) release(seat, a); continue; }
      if (Game.st === 'intro' || Game.st === 'replay' || Game.st === 'scene') { if (i < 4 || i === 9) Game.skip(); } else if (Menu.cur === 'sides' && (i === 14 || i === 15)) continue; else if (i === 0) Menu.ok(); else if (i === 1) Menu.back(); else if (i === 2) Menu.alt(); else if (i === 4) Menu.flip(-1); else if (i === 5) Menu.flip(1); else if (i === 9) Menu.start();
    }
    if (!play && Game.st !== 'intro' && Game.st !== 'replay' && Game.st !== 'scene') { const d = abs(x) > 0.55 && abs(x) > abs(y) ? (x > 0 ? 15 : 14) : abs(y) > 0.55 ? (y > 0 ? 12 : 13) : 0, go2 = () => { if (Menu.cur === 'sides' && d > 13) Sides.move(this.dev, d === 15 ? 1 : -1); else Menu.nav(d); }; if (d !== this.dir) { this.dir = d; this.rep = 0.36; if (d) go2(); } else if (d && (this.rep -= dt) < 0) { this.rep = 0.11; go2(); } x = y = 0; }
    const r = hypot(o.rx, o.ry); if (play && seat && r > 0.62 && !this.rs) { this.rs = true; Pad.mode(this); const c = Cam.yaw, q = o.rx / r, u = -o.ry / r; flick(seat, -cos(c) * q + sin(c) * u, sin(c) * q + cos(c) * u); } else if (r < 0.35) this.rs = false; Object.assign(st, { x, y, run: dn(7), close: dn(6), m: hypot(x, y) });
  }
}
const glyphOf = (kind, i) => { const k = PADS[kind]; return `<kbd class="gl${i < 4 ? ' gl-' + k.c[i] : ''}">${k.g[i]}</kbd>`; };
/* All connected pads, plus the one whose buttons the menus should name. */
const Pad = {
  all: new Map(), cur: null,
  get kind() { return this.cur ? this.cur.kind : 'xbox'; }, get on() { return this.all.size > 0; },
  glyph(i) { return glyphOf(this.kind, i); }, act(a, kind = this.kind) { const i = PADACT[CFG.pad].indexOf(a); return i < 0 ? '' : glyphOf(kind, i); },
  mode(j) { const on = !!j; if (j) this.cur = j; if (In.last === (on ? 'pad' : 'kb') && document.body.classList.contains('pad') === on && this.shown === this.kind) return; this.shown = this.kind; In.last = on ? 'pad' : 'kb'; document.body.classList.toggle('pad', on); Menu.prompts(); },
  poll(dt) {
    const l = navigator.getGamepads ? navigator.getGamepads() : [], seen = new Set();
    for (const g of l) { if (!g || !g.connected || g.buttons.length < 10 || g.axes.length < 2) continue; let j = this.all.get(g.index); if (!j || j.id !== g.id) { j = new Joy(g); this.all.set(g.index, j); this.cur = this.cur || j; toast(`${j.name} connected`); this.changed(); } seen.add(g.index); j.poll(g, dt); }
    for (const [i, j] of this.all) if (!seen.has(i)) { this.all.delete(i); const s = seatBy(j.dev), mine = s && (s.dev !== 'any' || In.last === 'pad'); if (this.cur === j) this.cur = [...this.all.values()][0] || null; if (s) letGo(s); if (!this.all.size) this.mode(null); toast(M.seats.length > 1 && s ? `Player ${s.i + 1}'s controller disconnected` : 'Controller disconnected'); this.changed(); if (mine && Game.st === 'play') Game.pause(); }
  },
  changed() { if (Menu.cur === 'sett' && Menu.tab === 'k') Menu.settings('k'); if (Menu.cur === 'sides') Sides.draw(); },
};
/* Right stick: feint past an opponent when you have the ball, or switch to the team-mate in that direction when you do not. */
function flick(s, dx, dz) {
  const p = s.active; if (!p || M.state !== 'play') return; if (ball.owner === p) { if ((p.feCd || 0) > M.t || p.act) return; p.feT = M.t + 0.26; p.feCd = M.t + 0.9; p.fex = dx; p.fez = dz; p.touchT = min(p.touchT, 0.1); return; } if (userAttacks(s)) return;
  let b = null, bs = 0.35; for (const q of p.T.players) { if (q === p || q.out || q.gk || seatOf(q)) continue; const ex = q.x - p.x, ez = q.z - p.z, d = hypot(ex, ez) || 1, c = (ex * dx + ez * dz) / d, v = c - d / 90; if (c > 0.5 && v > bs) { bs = v; b = q; } } if (b) { p.think = 0; s.active = b; s.lock = M.t + 1.8; Bus.emit('switch', { p: b, seat: s }); }
}
function toast(t, ms = 2600) { const e = document.getElementById('toast'); e.textContent = t; e.classList.add('on'); clearTimeout(toast.h); toast.h = setTimeout(() => e.classList.remove('on'), ms); }
/* Shake one player's device, or everybody's when no player is given. */
function rumble(s, w, ms, seat) {
  if (!CFG.vib) return; for (const q of seat ? [seat] : M.seats) {
    const j = q.dev === 'any' ? (In.last === 'pad' ? Pad.cur : null) : [...Pad.all.values()].find((k) => k.dev === q.dev), p = j && j.g; if (p) { const v = p.vibrationActuator, h = p.hapticActuators && p.hapticActuators[0]; if (v && v.playEffect) { const r = v.playEffect('dual-rumble', { duration: ms, strongMagnitude: sat(s), weakMagnitude: sat(w) }); if (r && r.catch) r.catch(() => {}); } else if (h && h.pulse) h.pulse(sat(max(s, w)), ms); } else if (IS_TOUCH && (q.dev === 'any' || q.dev === 'touch') && navigator.vibrate) navigator.vibrate(min(60, ms * 0.4));
  }
}
function pollInput(dt) {
  Pad.poll(dt); const k = In.keys, t = In.touch, c = Cam.yaw, fxw = sin(c), fzw = cos(c);
  for (const s of M.seats) {
    const d = s.dev, C = s.ctl, H = HALF[d]; let x = 0, y = 0, spr = false, cl = false;
    if (H) { x = (k.has(H.right) ? 1 : 0) - (k.has(H.left) ? 1 : 0); y = (k.has(H.up) ? 1 : 0) - (k.has(H.down) ? 1 : 0); spr = k.has(H.run); cl = k.has(H.close); }
    if (d === 'any' || d === 'kb') { const ar = In.scheme === 'arrows'; if (k.has('ArrowLeft') || (!ar && k.has('KeyA'))) x--; if (k.has('ArrowRight') || (!ar && k.has('KeyD'))) x++; if (k.has('ArrowUp') || (!ar && k.has('KeyW'))) y++; if (k.has('ArrowDown') || (!ar && k.has('KeyS'))) y--; spr = k.has('ShiftLeft') || k.has('ShiftRight'); cl = k.has('KeyC'); }
    for (const j of Pad.all.values()) if (d === 'any' || d === j.dev) { const g = j.st; if (g.m > 0.02) { x = g.x; y = g.y; } spr = spr || g.run; cl = cl || g.close; }
    if (d === 'any' || d === 'touch') { if (t.id !== null || t.x || t.y) { x = t.x; y = t.y; } if (t.spr) spr = true; }
    const m = hypot(x, y); if (m > 1) { x /= m; y /= m; } C.x = -fzw * x + fxw * y; C.z = fxw * x + fzw * y; C.sprint = spr; C.close = cl;             // stick is relative to the camera heading
  }
}
/* Touch: floating stick on the left, contextual buttons on the right. Slide off SHOOT to finesse (sideways) or chip (up). */
function initTouch() {
  if (!IS_TOUCH) return; document.body.classList.add('touch'); const TS = () => seatBy('touch'); const $ = (i) => document.getElementById(i), zone = $('tzone'), base = $('tstick'), nub = $('tnub'); let ox = 0, oy = 0;
  const mv = (e) => { const R = base.offsetWidth * 0.5; let dx = e.clientX - ox, dy = e.clientY - oy; const d = hypot(dx, dy); if (d > R * 1.25) { ox += dx * (1 - R * 1.25 / d); oy += dy * (1 - R * 1.25 / d); dx = e.clientX - ox; dy = e.clientY - oy; base.style.left = ox + 'px'; base.style.top = oy + 'px'; } const q = hypot(dx, dy), k = q > 0 ? min(q, R) / q : 0; nub.style.transform = `translate(${dx * k}px,${dy * k}px)`; const m = sat((q / R - 0.14) / 0.7); In.touch.x = q ? dx / q * m : 0; In.touch.y = q ? -dy / q * m : 0; };
  const up = (e) => { if (e.pointerId !== In.touch.id) return; In.touch.id = null; In.touch.x = In.touch.y = 0; nub.style.transform = ''; base.classList.remove('on'); base.style.left = base.style.top = ''; };
  zone.addEventListener('pointerdown', (e) => { if (In.touch.id !== null) return; Snd.start(); In.last = 'touch'; In.touch.id = e.pointerId; ox = e.clientX; oy = e.clientY; base.style.left = ox + 'px'; base.style.top = oy + 'px'; base.classList.add('on'); try { zone.setPointerCapture(e.pointerId); } catch (x) { /* older webviews */ } mv(e); e.preventDefault(); }); zone.addEventListener('pointermove', (e) => { if (e.pointerId === In.touch.id) mv(e); }); zone.addEventListener('pointerup', up); zone.addEventListener('pointercancel', up);
  for (const b of document.querySelectorAll('#tbtns [data-b]')) {
    const id = b.dataset.b; let pid = null, sx = 0, sy = 0; const off = () => { b.classList.remove('on'); if (id === 'sprint') In.touch.spr = false; else { const s = TS(); release(s, id); if (id === 'shoot' && s) { s.ctl.fin = s.ctl.chip = false; b.dataset.m = ''; } } pid = null; };
    b.addEventListener('pointerdown', (e) => { e.preventDefault(); Snd.start(); In.last = 'touch'; pid = e.pointerId; sx = e.clientX; sy = e.clientY; try { b.setPointerCapture(pid); } catch (x) { /* ignore */ } b.classList.add('on'); if (id === 'sprint') In.touch.spr = true; else if (id === 'cam') Game.cycleCam(); else if (id === 'pause') Game.pause(); else press(TS(), id); });
    b.addEventListener('pointermove', (e) => { const s = TS(); if (e.pointerId !== pid || id !== 'shoot' || !s || !s.ctl.charge) return; const Ctl = s.ctl, dx = e.clientX - sx, dy = e.clientY - sy; Ctl.chip = dy < -34 && -dy > abs(dx); Ctl.fin = !Ctl.chip && abs(dx) > 30; b.dataset.m = Ctl.chip ? 'CHIP' : Ctl.fin ? 'CURL' : ''; }); b.addEventListener('pointerup', (e) => { if (e.pointerId === pid) off(); }); b.addEventListener('pointercancel', (e) => { if (e.pointerId === pid) off(); });
  }
  addEventListener('contextmenu', (e) => e.preventDefault());
}

/* ============================================================
   15. CAMERAS: broadcast, tactical, end-to-end, set piece, celebration, replay
   ============================================================ */
const LINE = { x: 0, z: 14, dx: 0.74, t: 6.4 };               // where a team lines up before kick-off, and how long the camera takes to pass it
const CAMS = ['Broadcast', 'Wide tactical', 'End to end'];
const Cam = {
  yaw: PI, fx: 0, fz: 0, zoom: 1, p: null, l: null, fov: 26, shake: 0, cut: true, mode: 'menu', t: 0, lead: 0, side: 1,
  set(px, py, pz, lx, ly, lz, fov, k, dt) { const P1 = this.p || (this.p = new THREE.Vector3()), L = this.l || (this.l = new THREE.Vector3()); if (this.cut) { P1.set(px, py, pz); L.set(lx, ly, lz); this.fov = fov; } else { const a = 1 - exp(-k * dt); P1.x += (px - P1.x) * a; P1.y += (py - P1.y) * a; P1.z += (pz - P1.z) * a; L.x += (lx - L.x) * a; L.y += (ly - L.y) * a; L.z += (lz - L.z) * a; this.fov += (fov - this.fov) * a; } },
  update(dt, S) {                                           // S = { mode, bx, by, bz, ... }
    const c = Gfx.cam, asp = c.aspect, near = asp < 1.5 ? 1.5 / asp : 1, tele = IS_TOUCH ? 0.84 : 1, hw = P.W / 2, k = P.k; this.t += dt; this.kickView = false; if (S.mode !== this.mode) { this.mode = S.mode; this.t = 0; this.cut = true; } const cut = this.cut; let F = { close: false, fx: 0, fz: 0, span: 34, cut };
    if (S.mode === 'play') {
      const T = M.teams[M.poss], v = CFG.cam, set = M.state === 'set' ? M.sp : null, inp = M.seats.length > 0; const vx = clamp(ball.vx, -26, 26); if (cut) this.lead = T.dir * 3 * k; this.lead = damp(this.lead, T.dir * 4 * k, 0.9, dt); const tch = IS_TOUCH && In.last !== 'pad' ? 1 : 0, gx = clamp(S.bx + this.lead + vx * 0.34 + tch * 7 * smooth(P.L * 0.1, P.L * 0.36, S.bx), -P.L / 2 + 8 * k, P.L / 2 - (tch ? 1 : 8) * k), gz = clamp(S.bz + clamp(ball.vz, -20, 20) * 0.2, -hw, hw); if (cut) { this.fx = gx; this.fz = gz; } this.fx = damp(this.fx, gx, 3.1, dt); this.fz = damp(this.fz, gz, 2.6, dt); this.fx = clamp(this.fx, S.bx - 15 * tele, S.bx + 15 * tele);
      const kick = set && inp && set.T.user && (set.type === 'penalty' || (set.type === 'freekick' && set.gd < 34 * k)), save0 = set && inp && set.type === 'penalty' && !set.T.user, pk = M.pso ? (set ? (this.pk = { s: set, save: save0, d: set.T.dir }) : this.pk) : null, save = pk ? pk.save : save0;
      if ((pk ? !save : kick) || (!pk && S.fk && M.stateT < 1.4 && M.state === 'play')) { this.kickView = true; const s = pk ? pk.s : kick ? set : S.fk, sd = pk ? pk.d : s.T.dir; S.fkSet(s); const a = atan2(sd * P.L / 2 - s.x, -s.z), d = s.type === 'penalty' ? 7.5 : 6.8; this.set(s.x - sin(a) * d - cos(a) * 1.1, 2.3, s.z - cos(a) * d + sin(a) * 1.1, sd * P.L / 2, 1.15, 0, clamp(s.type === 'penalty' ? 40 : 34, 20, 60), 5, dt); this.yaw = a; F = { close: false, fx: lerp(s.x, sd * P.L / 2, 0.5), fz: s.z * 0.5, span: 24, cut }; }
      else if (save) { this.kickView = true; const s = pk ? pk.s : set, d = pk ? pk.d : s.T.dir; this.set(d * (P.L / 2 + 6.5), 2.9, 0.01, s.x, 0.8, 0, 42, 5, dt); this.yaw = d > 0 ? -PI / 2 : PI / 2; F = { close: false, fx: s.x, fz: 0, span: 24, cut }; }
      else if (v === 2) { const d = inp ? M.teams[M.userTeam].dir : 1; this.side = cut ? d : damp(this.side, d, 2.4, dt); const h = 7.6, b = 15.5; this.set(this.fx - this.lead - d * b, h, this.fz * 0.9, this.fx - this.lead + d * 11, 0.6, this.fz * 0.86, 46 * min(1.25, near), 5, dt); this.yaw = d > 0 ? PI / 2 : -PI / 2; F = { close: false, fx: this.fx - this.lead + d * 5, fz: this.fz, span: 32, cut }; }
      else { const wide = v === 1, q = sat((hw - this.fz) / (2 * hw)), nc = set && set.type === 'corner' && set.z > 0, base = (wide ? 38 : lerp(24.2, 19.6, q)) * tele * near * lerp(1, 0.9, 1 - k) * (nc ? 1.12 : 1), z = wide ? min(hw + 18.4, 52.4) : hw + 23.5, y = (wide ? 33 : 17.6) * lerp(1, 0.86, (1 - k) * 2), box = abs(this.fx) > P.L / 2 - 22 * k && !nc ? 0.94 : 1; this.set(this.fx * (wide ? 0.78 : 0.9), y, z, this.fx + (nc ? sign(set.x) * 2.5 : 0), 0.5, this.fz * (wide ? 0.42 : 0.66) - (wide ? 4 : 1.2) + (nc ? 4.5 : 0), base * box, 30, dt); this.yaw = PI; F = { close: false, fx: this.fx, fz: this.fz * 0.7, span: wide ? 46 : 34 * tele * near, cut }; }
    } else if (S.mode === 'goal') {                           // tight hand-held shot of the scorer
      const p = S.star, a = atan2(p.vx || sin(p.h), p.vz || cos(p.h)), r = 6.4; if (cut) this.a = a + 0.5; this.a += wrapPi(a + 0.45 - this.a) * (1 - exp(-1.6 * dt)); const x = p.x + sin(this.a) * r, z = p.z + cos(this.a) * r; this.set(clamp(x, -P.L / 2 - 4.6, P.L / 2 + 4.6), 1.5 + sin(this.t * 1.3) * 0.12, clamp(z, -hw - 3.8, hw + 3.8), p.x, 1.15 + p.y, p.z, 40 * near, cut ? 99 : 4.2, dt); F = { close: true, fx: p.x, fz: p.z, cut };
    } else if (S.mode === 'replayA') {                        // tracks the run from behind, then holds as the shot leaves the foot
      const s = S.src, a = atan2(S.gx - s.x, -s.z * 0.8), r = 5.4, px = S.pre ? S.bx : s.x, pz = S.pre ? S.bz : s.z; if (cut) this.t = 0; this.set(px - sin(a) * r + cos(a) * 1.5, 1.2 + this.t * 0.09, pz - cos(a) * r - sin(a) * 1.5, S.pre ? S.bx + sin(a) * 2 : lerp(s.x, S.bx, 0.75), S.pre ? 0.95 : lerp(0.95, S.by, 0.55) + 0.2, S.pre ? S.bz + cos(a) * 2 : lerp(s.z, S.bz, 0.75), lerp(42, 28, sat(this.t / 6)) * near, cut ? 99 : 6, dt); F = { close: dist2(S.bx, S.bz, s.x, s.z) < 9, fx: lerp(px, S.bx, 0.5), fz: lerp(pz, S.bz, 0.5), span: 22, cut }; }
    else if (S.mode === 'replayB') { const sd = S.gx > 0 ? 1 : -1, q = S.bz0 > 0 ? -1 : 1; this.set(S.gx + sd * 3.6, 1.0, q * (P.gw / 2 + 2.2), lerp(S.gx - sd * 1.5, S.bx, 0.5), 1.1, S.bz * 0.7, 52 * near, 9, dt); F = { close: true, fx: S.gx - sd * 3, fz: 0, cut }; }
    else if (S.mode === 'trophy') { const u = this.t, a = sin(u * 0.32 - 0.5) * 0.62, r = lerp(6.4, 4.7, smooth(0, 7, u)); this.set(sin(a) * r, lerp(1.35, 1.9, smooth(0, 8, u)), 9 + cos(a) * r, sin(a) * 0.3, lerp(1.45, 1.75, smooth(0, 6, u)), 9, 40 * near, cut ? 99 : 8, dt); F = { close: true, fx: 0, fz: 8.6, cut }; }
    else if (S.mode === 'scene' && S.sh && S.sh.cam) { const v = S.sh.cam(Scene.t); this.set(v[0], v[1], v[2], v[3], v[4], v[5], min(66, v[6] * near), 99, dt); this.p.set(v[0], v[1], v[2]); this.l.set(v[3], v[4], v[5]); this.yaw = atan2(v[3] - v[0], v[5] - v[2]); F = { close: !Scene.amb, fx: v[7], fz: v[8], span: 34, cut }; }
    else if (S.mode === 'intro1') { const u = this.t / 4; this.set(lerp(-46, 30, u), lerp(34, 21, u), lerp(56, 50, u), lerp(20, -4, u), lerp(9, 2, u), -16, 50 * near, cut ? 99 : 6, dt); F.span = 46; }
    else if (S.mode === 'intro2') { const n = M.teams[S.who || 0].players.length, w = (n - 1) * LINE.dx, u = smooth(0, 1, this.t / LINE.t), x = LINE.x + lerp(-w * 0.44, w * 0.36, u); this.set(x - 0.9, 1.56, LINE.z + 3.7, x + 0.5, 1.42, LINE.z, 34 * near, cut ? 99 : 10, dt); F = { close: true, fx: x + 0.4, fz: LINE.z, cut }; }
    else { const u = this.t * 0.05 + 0.6; const cyc = floor(this.t / 14) % 3; if (this.cy !== cyc) { this.cy = cyc; this.cut = true; } if (cyc === 0) { this.set(sin(u) * 52, 17 + sin(u * 2) * 4, cos(u) * 40, S.bx * 0.4, 3.5, S.bz * 0.3, 48 * near, 4, dt); F.span = 46; } else if (cyc === 1) { this.fx = damp(this.fx, S.bx, 2, dt); this.set(this.fx * 0.7 - 11, 5.2, hw + 3.4, this.fx, 1.2, S.bz * 0.75, 36 * near, 4, dt); F = { close: false, fx: this.fx, fz: S.bz * 0.7, span: 30, cut }; } else { this.set(P.L / 2 + 7, 6.4, -13 + sin(u) * 6, lerp(P.L / 2 - 14, S.bx, 0.4), 1.2, S.bz * 0.4, 44 * near, 3, dt); F = { close: false, fx: P.L / 2 - 14, fz: 0, span: 34, cut }; } }
    const sk = this.shake = max(0, this.shake - dt * 1.9), t = this.t * 31; c.position.copy(this.p); if (sk > 0) { const a = sk * sk * 0.55; c.position.x += sin(t * 1.3) * a; c.position.y += sin(t * 1.7 + 2) * a; } c.lookAt(this.l.x, this.l.y + (sk > 0 ? cos(t * 1.9) * sk * sk * 0.25 : 0), this.l.z); if (abs(c.fov - this.fov) > 0.01) { c.fov = this.fov; c.updateProjectionMatrix(); if (Gfx.par) Gfx.par.U.uH.value = Gfx.r.domElement.height / (2 * Math.tan(c.fov * DG / 2)); } c.updateMatrixWorld(); this.cut = false; if (F.close) { F.dof = S.sh && S.sh.dof !== undefined && S.mode === 'scene' ? S.sh.dof : 1; F.focus = c.position.distanceTo(_v.set(F.fx, 1, F.fz)); } return F;
  },
};

/* ============================================================
   15. MANAGER CAREER: seasons, cups, squads, money and the transfer market.
   Everything here is plain data and rules. The screens live in the next module.
   Amounts are in millions. A "day" counts from the first match of the season.
   ============================================================ */
const r2 = (v) => Math.round(v * 100) / 100, shuf = (l) => { for (let i = l.length - 1; i > 0; i--) { const j = floor(rnd() * (i + 1)); [l[i], l[j]] = [l[j], l[i]]; } return l; };
const poisson = (m) => { const e = exp(-m); let k = 0, p = rnd(); while (p > e && k < 11) { p *= rnd(); k++; } return k; };
const chooseBy = (l, w) => { let t = 0; const ws = l.map((x) => { const v = max(0, w(x)); t += v; return v; }); t *= rnd(); for (let i = 0; i < l.length; i++) if ((t -= ws[i]) <= 0) return l[i]; return l[l.length - 1]; };
const ordinal = (n) => n + (n % 100 > 10 && n % 100 < 14 ? 'th' : ['th', 'st', 'nd', 'rd'][n % 10] || 'th');
const AGEV = [0.88, 0.74, 0.6, 0.46, 0.34, 0.24];
/* What a player is worth: ability first, then age, promise and how long is left on his contract. */
function worth(p) { const r = ovr(p), e = r + (p.age < 25 ? max(0, p.pot - r) * 0.38 : 0), b = e < 80 ? 3 * exp(0.205 * (e - 70)) : 23.3 * exp(0.155 * (e - 80)); return r2(max(0.05, b * (p.age < 22 ? 1.2 : p.age < 25 ? 1.15 : p.age < 29 ? 1 : AGEV[p.age - 29] || 0.15) * (p.role === 'GK' ? 0.8 : 1) * (p.ct === 1 ? 0.78 : p.ct === 2 ? 0.92 : 1))); }
const wageOf = (p) => Math.round(4 * exp(0.125 * (ovr(p) - 60)) * 10) / 10000;                                      // per week
const WA = { ST: 1, W: 0.9, AM: 0.9, CM: 0.6, DM: 0.3, FB: 0.25, CB: 0.05, GK: 0 }, WD = { GK: 1.1, CB: 1, FB: 0.8, DM: 0.8, CM: 0.45, AM: 0.1, W: 0.15, ST: 0 };
const GOALW = { ST: 8, W: 5.6, AM: 5, CM: 3.2, DM: 1.4, FB: 1.1, CB: 1.3, GK: 0 }, ASSW = { W: 7, AM: 8, CM: 6, FB: 4, ST: 4, DM: 3, CB: 1, GK: 0.1 };
const TRAIN = ['Balanced', 'Attack', 'Defence', 'Fitness', 'Young players'];
const CHC = { id: 'CHC', name: 'Champions Cup', metal: 'gold' };
const emptyStat = () => ({ ap: 0, g: 0, as: 0, yc: 0, rc: 0, rt: 0, cs: 0 });
const PKEYS = ['id', 'last', 'first', 'nat', 'pool', 'age', 'role', 'at', 'pot', 'skin', 'hair', 'face', 'boots', 'tall', 'wide', 'num', 'w', 'ct', 'en', 'fm', 'mo', 'inj', 'sus', 'yel', 'list', 'since', 'idle'];
const SKEYS = ['ap', 'g', 'as', 'yc', 'rc', 'rt', 'cs'];

/* ---- Storage. localStorage is instant and survives a closing tab; IndexedDB holds a second copy in case the first is full, blocked or cleared. ---- */
const Vault = {
  mem: {}, idb: null, lsOk: true,
  db() { return this.p || (this.p = new Promise((ok) => { try { const r = indexedDB.open('floodlight90', 1); r.onupgradeneeded = () => r.result.createObjectStore('s'); r.onsuccess = () => { this.idb = r.result; ok(r.result); }; r.onerror = r.onblocked = () => ok(null); } catch (e) { ok(null); } })); },
  async copy(k, v) { const d = await this.db(); if (!d) return; try { const t = d.transaction('s', 'readwrite').objectStore('s'); if (v === null) t.delete(k); else t.put(v, k); } catch (e) { console.warn('[save] no second copy', e.message); } },
  set(k, v) { this.mem[k] = v; let ok = true; try { localStorage.setItem('fl90_' + k, v); } catch (e) { ok = false; try { localStorage.removeItem('fl90_' + k); } catch (x) { /* storage is blocked */ } } this.lsOk = ok; this.copy(k, v); return ok || !!this.idb; },
  get(k) { try { const v = localStorage.getItem('fl90_' + k); if (v !== null) return v; } catch (e) { /* storage is blocked */ } return this.mem[k] === undefined ? null : this.mem[k]; },
  json(k) { try { return JSON.parse(this.get(k)); } catch (e) { return null; } },
  del(k) { delete this.mem[k]; try { localStorage.removeItem('fl90_' + k); } catch (e) { /* nothing stored */ } this.copy(k, null); },
  /* At start-up, bring back anything only the second copy still has, and copy over saves made before there was one. */
  async restore() { const d = await this.db(); if (!d) return; const all = await new Promise((ok) => { const o = {}, r = d.transaction('s').objectStore('s').openCursor(); r.onsuccess = () => { const c = r.result; if (c) { o[c.key] = c.value; c.continue(); } else ok(o); }; r.onerror = () => ok(o); }); for (const k in all) if (this.get(k) === null) { this.mem[k] = all[k]; try { localStorage.setItem('fl90_' + k, all[k]); } catch (e) { /* stays in memory */ } } for (const n of [1, 2, 3]) for (const k of [`career${n}`, `career${n}h`]) { const v = this.get(k); if (v !== null && all[k] === undefined) this.copy(k, v); } },
  keep() { try { if (navigator.storage && navigator.storage.persist) navigator.storage.persist().catch(() => {}); } catch (e) { /* not supported */ } },          // ask the browser not to clear our data when space runs low
};

const Car = {
  S: null, ppl: new Map(), slot: 1, BN: 7,
  /* ---- Saving: three slots. Every change is written within half a second, and at once when the page is hidden or closed. ---- */
  key: (n) => `career${n}`, dirty: false, savedAt: 0, saved: true,
  peek(n) { const s = Vault.json(this.key(n) + 'h'); return s && Vault.get(this.key(n)) !== null ? s : null; },
  pack() { const S = this.S; S.looks = 1; S.people = [...this.ppl.values()].map((p) => [...PKEYS.map((k) => p[k]), SKEYS.map((k) => p.st[k])]); const t = JSON.stringify(S); delete S.people; return t; },
  save() {
    const S = this.S; clearTimeout(this.tm); this.dirty = false; if (!S) return false; const ok = Vault.set(this.key(this.slot), this.pack()); Vault.set(this.key(this.slot) + 'h', JSON.stringify({ club: S.club, boss: S.boss, yr: S.yr, year: S.year, pos: this.place(S.club), lg: S.lg, md: this.played(), cups: S.hist.reduce((a, h) => a + h.won.length, 0), at: Date.now() })); store.set('last', this.slot); this.saved = ok; this.savedAt = Date.now(); if (this.onsave) this.onsave(); return ok;
  },
  later() { if (!this.S) return; this.dirty = true; clearTimeout(this.tm); this.tm = setTimeout(() => this.save(), 450); }, flush() { if (this.dirty) this.save(); },
  unpack(S) { this.ppl = new Map(); let m = 0; for (const a of S.people) { const p = {}; PKEYS.forEach((k, i) => { p[k] = a[i]; }); p.st = {}; SKEYS.forEach((k, i) => { p.st[k] = a[PKEYS.length][i]; }); this.ppl.set(p.id, p); m = max(m, p.id); } delete S.people; PID = m + 1; if (!S.looks) for (const c in S.squads) spreadLooks(S.squads[c].map((i) => this.ppl.get(i)).filter(Boolean)); S.looks = 1; this.S = S; this.fresh(); this.jobs = null; },
  valid: (S) => !!(S && S.v === 1 && S.squads && Array.isArray(S.people) && S.people.length > 300 && S.cal && S.club && clubBy(S.club)),
  load(n) { this.flush(); const S = Vault.json(this.key(n)); if (!this.valid(S)) return false; this.slot = n; this.unpack(S); store.set('last', n); return true; },
  wipe(n) { if (this.slot === n) { clearTimeout(this.tm); this.dirty = false; this.S = null; } for (const k of [this.key(n), this.key(n) + 'h']) Vault.del(k); if (Live.peek() && Live.peek().car === n) Live.clear(); },
  /* The save to offer first: the one played last, if it is still there. */
  last() { const n = store.get('last', 0), l = [1, 2, 3].filter((k) => this.peek(k)); return l.includes(n) ? n : l.sort((a, b) => this.peek(b).at - this.peek(a).at)[0] || 0; },
  /* Backup files, for moving a career to another browser or device. */
  backup(n) { const t = Vault.get(this.key(n)), h = this.peek(n); if (!t || !h) return null; return { name: `floodlight90-${clubBy(h.club).name.toLowerCase().normalize('NFD').replace(/[^a-z ]/g, '').trim().replace(/ +/g, '-')}-season-${h.yr}.json`, text: `{"game":"floodlight90","career":${t}}` }; },
  bring(n, text) { let o = null; try { o = JSON.parse(text); } catch (e) { return 'That file is not a Floodlight 90 backup.'; } const S = o && o.game === 'floodlight90' ? o.career : null; if (!this.valid(S)) return 'That file is not a Floodlight 90 backup.'; this.flush(); this.slot = n; this.unpack(S); return this.save() ? '' : 'This browser would not store the career.'; },

  /* ---- Lookups ---- */
  get lg() { return LEAGUES.find((l) => l.id === this.S.lg); }, get club() { return clubBy(this.S.club); }, get cur() { return this.lg.cur; },
  p(id) { return this.ppl.get(id); }, sq(code = this.S.club) { return this.S.squads[code].map((i) => this.ppl.get(i)); },
  clubOf(id) { for (const c in this.S.squads) if (this.S.squads[c].includes(id)) return c; return null; },
  day() { const S = this.S, e = S.cal[min(S.ev, S.cal.length - 1)]; return e ? e.d : 0; },
  date(d = this.day()) { const S = this.S, t = new Date(Date.UTC(S.year, this.lg.month, this.lg.month === 1 ? 28 : 15) + d * 864e5); return `${['Sun', 'Mon', 'Tue', 'Wed', 'Thu', 'Fri', 'Sat'][t.getUTCDay()]} ${t.getUTCDate()} ${['Jan', 'Feb', 'Mar', 'Apr', 'May', 'Jun', 'Jul', 'Aug', 'Sep', 'Oct', 'Nov', 'Dec'][t.getUTCMonth()]} ${t.getUTCFullYear()}`; },
  yearName(y = this.S.year) { return this.lg.month === 1 ? `${y}` : `${y}/${String(y + 1).slice(2)}`; },
  windows() { return this.lg.month === 1 ? [[-60, 56], [122, 160]] : [[-60, 21], [139, 172]]; },
  open(d = this.day()) { return this.windows().some(([a, b]) => d >= a && d <= b); },
  windowText() { const d = this.day(), w = this.windows(), o = w.find(([a, b]) => d >= a && d <= b), n = w.find(([a]) => a > d); return o ? `Transfer window open until ${this.date(o[1]).slice(4, -5)}` : n ? `Transfer window opens ${this.date(n[0]).slice(4, -5)}` : 'Transfer window closed until next season'; },
  strength(code) { const c = this.cache[code]; if (c) return c; const L = this.lineup(code), P0 = this.powerOf(L.xi, FORMATIONS[L.form], false); return (this.cache[code] = { ...P0, form: L.form }); }, cache: {},
  fresh(code) { if (code) delete this.cache[code]; else this.cache = {}; },
  avail: (p) => !p.inj && !p.sus,

  /* ---- Picking teams ---- */
  score: (p, role) => (Car.avail(p) ? rateIn(p, role) * (0.88 + 0.12 * sat((p.en - 0.35) / 0.55)) + p.fm * 0.5 : -30),
  lineup(code, rotate = 0) {                                 // for the computer's clubs: best side in the club's own shape, with a little rotation in the cups
    const c = clubBy(code), form = c.form, L = this.sq(code), { xi, bench } = bestXI(L, FORMATIONS[form], (p, r) => this.score(p, r) - (rotate ? (p.id * 7919 % 13) / 13 * rotate : 0)); return { form, xi, bench };
  },
  autoPick() { const S = this.S, { xi, bench } = bestXI(this.sq(), FORMATIONS[S.form], this.score); S.xi = xi.map((p) => p.id); S.bn = this.benchFrom(bench); },
  benchFrom(l) { const ok = l.filter(this.avail), gk = ok.filter((p) => p.role === 'GK').slice(0, 1), rest = ok.filter((p) => p.role !== 'GK'), out = [...gk]; for (const g of [['CB', 'FB'], ['DM', 'CM'], ['AM', 'W'], ['ST', 'W']]) { const p = rest.filter((q) => g.includes(q.role) && !out.includes(q)).sort((a, b) => this.score(b, b.role) - this.score(a, a.role))[0]; if (p) out.push(p); } for (const p of rest.sort((a, b) => this.score(b, b.role) - this.score(a, a.role)).concat(ok.filter((q) => this.BN > 7 && q.role === 'GK'))) if (out.length < this.BN && !out.includes(p)) out.push(p); return out.slice(0, this.BN).map((p) => p.id); },
  /* Keep the chosen side legal: anyone sold, injured or suspended is replaced by the best man left. Returns the names that changed. */
  fixXI() {
    const S = this.S, L = this.sq(), F = FORMATIONS[S.form], out = []; if (S.auto || S.xi.length !== 11) { this.autoPick(); return out; } const used = new Set(S.xi);
    S.xi = S.xi.map((id, i) => { const p = L.find((q) => q.id === id); if (p && this.avail(p)) return id; const r = F[i][0], b = L.filter((q) => !used.has(q.id) && this.avail(q)).sort((x, y) => this.score(y, r) - this.score(x, r))[0]; if (!b) return id; used.add(b.id); out.push([p ? p.last : 'A player', b.last]); return b.id; });
    S.bn = S.bn.filter((id) => !S.xi.includes(id) && L.some((q) => q.id === id && this.avail(q))); for (const id of this.benchFrom(L.filter((p) => !S.xi.includes(p.id) && !S.bn.includes(p.id)))) if (S.bn.length < this.BN) S.bn.push(id); return out;
  },
  mySide() { this.fixXI(); const S = this.S; return { form: S.form, xi: S.xi.map((i) => this.p(i)), bench: S.bn.map((i) => this.p(i)) }; },
  toMatch(L) { const F = FORMATIONS[L.form]; return { xi: L.xi.map((p, i) => ({ ...matchInfo(p, F[i]), fit: clamp(p.en, 0.4, 1) })), bench: L.bench.filter((p) => p && (this.BN < 8 || this.avail(p))).slice(0, this.BN).map((p) => ({ ...matchInfo(p), fit: clamp(p.en, 0.4, 1) })) }; },

  /* ---- Simulated matches ---- */
  powerOf(xi, F, tired = true) { let a = 0, d = 0, wa = 0, wd = 0, o = 0; xi.forEach((p, i) => { if (!p) return; const r = F[i][0], v = rateIn(p, r) * (tired ? 0.9 + 0.1 * p.en : 1) + p.fm * 0.6; a += v * WA[r]; wa += WA[r]; d += v * WD[r]; wd += WD[r]; o += v; }); return { a: a / wa, d: d / wd, o: o / 11 }; },
  /* Champions Cup and play-off ties, and the last two rounds of the domestic cup, have extra time. Earlier cup rounds go straight to penalties. */
  extra(K, name) { return K !== this.S.ko.CUP || name === 'Final' || name === 'Semi-final'; },
  sim(h, a, { neutral = false, ko = false, cup = false, et = false } = {}) {
    const S = this.S, L = [h, a].map((c) => (c === S.club ? this.mySide() : this.lineup(c, cup ? 3 : 0))), Q = L.map((l) => this.powerOf(l.xi, FORMATIONS[l.form])), m = [h, a].map((c) => (c === S.club ? S.ment : 0)), mt = 1 + 0.07 * (m[0] + m[1]), adv = neutral ? 1 : 1.15, mu = [1.3 * adv * exp(0.05 * (Q[0].a - Q[1].d)) * mt * (1 + 0.04 * m[0]), 1.3 / adv * exp(0.05 * (Q[1].a - Q[0].d)) * mt * (1 + 0.04 * m[1])], g = mu.map(poisson), n90 = g.slice(), ev = []; const extra = ko && et && g[0] === g[1]; if (extra) mu.forEach((v, t) => { g[t] += poisson(v * 0.3); });
    L.forEach((l, t) => { for (let k = 0; k < g[t]; k++) { const by = chooseBy(l.xi, (p) => GOALW[p.role] * (p.at[1] / 75) ** 2), as = chance(0.76) ? chooseBy(l.xi, (p) => (p === by ? 0 : ASSW[p.role] * (p.at[2] / 75) ** 2)) : null; ev.push({ t, m: k < n90[t] ? 1 + floor(rnd() * 93) : 91 + floor(rnd() * 30), by: by.id, as: as && as.id }); } }); ev.sort((x, y) => x.m - y.m); let p = null;
    if (ko && g[0] === g[1]) { p = [0, 0]; const pr = [0, 1].map((t) => 0.74 + (Q[t].o - Q[1 - t].o) * 0.004); for (let k = 0; k < 5; k++) for (const t of [0, 1]) if (chance(pr[t])) p[t]++; while (p[0] === p[1]) for (const t of [0, 1]) if (chance(pr[t])) p[t]++; }
    return { s: g, p, ev, L: L.map((l) => ({ xi: l.xi.map((q) => q.id), on: shuf(l.bench.filter((q) => q && q.role !== 'GK')).slice(0, 3).map((q) => q.id) })), cards: L.map((l) => l.xi.filter((q) => q.role !== 'GK' && chance(0.13)).map((q) => (chance(0.035) ? [q.id, 'red', chance(0.5) ? '2y' : 'r'] : [q.id, 'yellow', 'y']))), et: extra, sim: true };
  },

  /* ---- Season structure ---- */
  start(o) {                                                 // o = { lg, club, boss, short, diff, mins, slot }
    this.flush(); Vault.keep(); this.slot = o.slot; this.jobs = null; this.ppl = new Map(); PID = 1; this.fresh(); const S = this.S = { v: 1, lg: o.lg, club: o.club, boss: o.boss, short: o.short, diff: o.diff, mins: o.mins, yr: 1, year: 2026, ev: 0, cal: [], squads: {}, bank: {}, tab: {}, fx: [], ko: {}, news: [], offers: [], xi: [], bn: [], form: clubBy(o.club).form, ment: 0, press: clubBy(o.club).press, auto: true, train: 0, conf: 60, rep: 42, goal: null, hist: [], free: [], talks: {}, champs: null, inc: 0, over: null, div: {}, seen: {}, tally: { p: 0, w: 0, d: 0, l: 0 } };
    for (const L of GROUPS) S.div[L.id] = { in: L.clubs.slice(), out: L.reserve.slice() };
    for (const c of LGCLUBS) { const L = makeRoster(c); S.squads[c.code] = L.map((p) => { this.join(p, 1 + floor(rnd() * 4)); return p.id; }); S.bank[c.code] = this.baseBudget(c.code); } for (let i = 0; i < 14; i++) S.free.push(this.freeAgent().id); S.rep = clamp(30 + (this.club.ovr - 70) * 1.8, 20, 65); this.season(); return S;
  },
  join(p, ct) { Object.assign(p, { w: wageOf(p), ct, en: 1, fm: 0, mo: 0.65, inj: 0, sus: 0, yel: 0, list: 0, since: 0, idle: 0, st: emptyStat() }); this.ppl.set(p.id, p); return p; },
  freeAgent() { const role = pick(ROLES), base = 64 + rnd() * 13, pool = pick(Object.keys(NATIONS)), p = mkPerson(rnd, role, base, pool, pick(NATIONS[pool].split(' ')), 24 + floor(rnd() * 11)); p.last = pick(NAMES[pool]); p.num = 30 + floor(rnd() * 60); return this.join(p, 0); },
  baseBudget(code) { const L = leagueOf(code); return r2(8 * exp(0.173 * (clubBy(code).ovr - 72)) * (L.id === 'IBE' ? 0.88 : L.id === 'CSL' ? 0.6 : L.id === 'INT' ? 0.6 : 1)); },
  teams() { return this.S.div[this.S.lg].in; },
  conf(code = this.S.club) { const c = this.lg.conf; return c ? c.find((q) => q.clubs.includes(code)) : null; },
  season() {
    const S = this.S, lg = this.lg, T = this.teams(); S.ev = 0; S.over = null; S.offers = []; S.talks = {}; S.champion = null; S.tab = {}; S.ko = {}; this.fresh(); for (const p of this.ppl.values()) { p.st = emptyStat(); p.yel = 0; p.sus = 0; p.en = 1; p.inj = 0; p.idle = 0; } for (const c of T) S.tab[c] = { p: 0, w: 0, d: 0, l: 0, gf: 0, ga: 0, pts: 0, f: '' };
    S.fx = lg.conf ? this.confRounds() : this.roundRobin(shuf(T.slice()), S.short); const n = S.fx.length, span = lg.conf ? 216 : 266, at = (i) => Math.round(i * span / n), cal = []; for (let i = 0; i < n; i++) cal.push({ d: at(i), k: 'L', r: i });
    const mid = (f) => at(floor(f * n)) + (n > 25 ? 4 : 5), ko = (id, days) => days.forEach((d, r) => cal.push({ d, k: 'K', c: id, r }));
    if (lg.cup) { S.ko.CUP = { name: lg.cup, metal: 'silver', left: [...T, ...S.div[S.lg].out], rounds: [], names: [] }; ko('CUP', [0.14, 0.31, 0.51, 0.72].map(mid).concat(span + 7)); } if (lg.conf) { S.ko.PO = { name: 'Continental Play-offs', metal: 'gold', left: null, rounds: [], names: [], fixed: true }; ko('PO', [span + 8, span + 17, span + 27]); }
    S.ko.CHC = { name: CHC.name, metal: 'gold', left: S.champs || this.firstChampions(), rounds: [], names: [] }; ko('CHC', [0.22, 0.6, 0.8].map(mid).concat(lg.conf ? span + 2 : span + 14)); S.cal = cal.sort((a, b) => a.d - b.d);
    const rk = this.rank(S.club), top = lg.conf ? (rk <= 3 ? ['title', 'Win the Continental final'] : rk <= 9 ? ['po', 'Reach the play-offs'] : ['six', 'Finish in the top six of your conference']) : rk <= 1 ? ['title', 'Win the league'] : rk <= 4 ? ['p4', 'Finish in the top four'] : rk <= 8 ? ['p8', 'Finish in the top eight'] : rk <= 13 ? ['p13', 'Finish 13th or higher'] : ['p17', 'Avoid relegation']; S.goal = { k: top[0], t: top[1] };
    S.inc = r2(1.2 * this.wages() * 38 / n); if (!S.auto) this.fixXI(); else this.autoPick();
    this.news('board', `Welcome to the ${this.yearName()} season`, `The board wants you to: ${S.goal.t.toLowerCase()}. You have ${this.m(S.bank[S.club])} to spend. ${this.windowText()}.`); if (S.ko.CHC.left.includes(S.club)) this.news('cup', `${CHC.name} qualification`, `${this.club.name} are one of the sixteen clubs in this season's ${CHC.name}.`);
  },
  firstChampions() { const S = this.S, best = (id, n) => S.div[id].in.slice().sort((a, b) => clubBy(b).ovr - clubBy(a).ovr).slice(0, n); return [...best('ALB', 5), ...best('IBE', 5), ...best('CSL', 4), ...WORLD.clubs]; },
  roundRobin(T, once) {
    const n = T.length, a = T.slice(1), R = []; for (let r = 0; r < n - 1; r++) { const l = [T[0], ...a], g = []; for (let i = 0; i < n / 2; i++) { const x = l[i], y = l[n - 1 - i]; g.push(i === 0 ? (r % 2 ? [y, x] : [x, y]) : i % 2 ? [y, x] : [x, y]); } R.push(g); a.unshift(a.pop()); } return once ? R : R.concat(shuf(R.map((g) => g.map(([x, y]) => [y, x]))));
  },
  confRounds() { const [E, W] = this.lg.conf.map((c) => shuf(c.clubs.slice())), A = this.roundRobin(E, this.S.short), B = this.roundRobin(W, this.S.short), own = A.map((g, i) => [...g, ...B[i]]), mix = []; for (let k = 0; k < 8; k++) mix.push(E.map((e, i) => { const w = W[(i + k) % 8]; return (i + k) % 2 ? [w, e] : [e, w]; })); const R = []; let i = 0, j = 0; const q = own.length / 8; while (i < own.length || j < 8) { if (j >= 8 || (i < own.length && i <= j * q)) R.push(own[i++]); else R.push(mix[j++]); } return R; },
  rank(code) { return 1 + this.teams().filter((c) => c !== code && this.strength(c).o > this.strength(code).o).length; },
  table(list) { const T = this.S.tab; return (list || this.teams()).filter((c) => T[c]).sort((a, b) => T[b].pts - T[a].pts || T[b].gf - T[b].ga - T[a].gf + T[a].ga || T[b].gf - T[a].gf || (clubBy(a).name < clubBy(b).name ? -1 : 1)); },
  place(code = this.S.club) { if (!this.S.tab[code]) return 0; const c = this.conf(code); return this.table(c ? c.clubs : null).indexOf(code) + 1; },
  played() { const t = this.S.tab[this.S.club]; return t ? t.p : 0; },

  /* ---- Knock-out rounds ---- */
  roundName: (n) => (n <= 2 ? 'Final' : n <= 4 ? 'Semi-final' : n <= 8 ? 'Quarter-final' : n <= 16 ? 'Round of 16' : 'First round'),
  draw(K) {                                                  // build the next round when its date comes up
    if (K.rounds.length && K.rounds[K.rounds.length - 1].some((t) => t.w === undefined)) return K.rounds[K.rounds.length - 1]; if (K === this.S.ko.PO && !K.left) { const q = this.lg.conf.map((c) => this.table(c.clubs).slice(0, 4)); K.left = q.flatMap(([a, b, c, d]) => [a, d, b, c]); } const L = K.left; if (L.length < 2) return null;
    let pool = L.slice(), byes = []; if (L.length > 16 && L.length < 32) { const n = 32 - L.length; byes = L.slice().sort((a, b) => this.strength(b).o - this.strength(a).o).slice(0, n); pool = L.filter((c) => !byes.includes(c)); } if (!K.fixed) shuf(pool); const ties = []; for (let i = 0; i < pool.length; i += 2) { let [h, a] = [pool[i], pool[i + 1]]; if (K.fixed && pool.length > 2 && this.S.tab[a] && this.S.tab[h] && this.S.tab[a].pts > this.S.tab[h].pts) [h, a] = [a, h]; ties.push({ h, a }); } K.names.push(this.roundName(L.length)); K.byes = byes; K.rounds.push(ties); return ties;
  },
  settleKO(K) { const R = K.rounds[K.rounds.length - 1]; if (K.fixed) K.left = R.map((t) => t.w); else K.left = [...K.byes, ...R.map((t) => t.w)]; K.byes = []; if (K.left.length === 1) K.winner = K.left[0]; },

  /* ---- The calendar ---- */
  /* The match your club plays in an event, or null. */
  mine(e) { const S = this.S; if (e.k === 'L') { const g = S.fx[e.r].find(([h, a]) => h === S.club || a === S.club); return g ? { h: g[0], a: g[1], e, cup: false } : null; } const K = S.ko[e.c], R = this.draw(K), t = R && R.find((q) => (q.h === S.club || q.a === S.club) && q.w === undefined); return t ? { h: t.h, a: t.a, e, cup: true, name: K.names[K.names.length - 1], K, neutral: K.names[K.names.length - 1] === 'Final' } : null; },
  /* Run every date that does not involve you, and stop at your next match. Null means the season is over. */
  next() { const S = this.S; while (S.ev < S.cal.length) { const e = S.cal[S.ev], g = this.mine(e); if (g) return g; this.run(e); } if (!S.over) this.endSeason(); return null; },
  /* Play out one date. res is the result of your own match, when you had one. */
  run(e, g, res) {
    const S = this.S, out = []; if (e.k === 'L') { for (const m of S.fx[e.r]) { const my = g && m[0] === g.h && m[1] === g.a, r = my ? res : this.sim(m[0], m[1]); m[2] = r.s[0]; m[3] = r.s[1]; this.record(m[0], m[1], r, 'L', my); out.push({ h: m[0], a: m[1], s: r.s, my }); } this.checkTitle(); }
    else { const K = S.ko[e.c], R = this.draw(K), nm = K.names[K.names.length - 1]; if (R) { for (const t of R) { const my = g && t.h === g.h && t.a === g.a, r = my ? res : this.sim(t.h, t.a, { ko: true, neutral: nm === 'Final', cup: true, et: this.extra(K, nm) }); t.s = r.s; if (r.p) t.p = r.p; if (r.et) t.et = 1; t.w = (r.p ? r.p[0] > r.p[1] : r.s[0] > r.s[1]) ? t.h : t.a; this.record(t.h, t.a, r, e.c, my); out.push({ h: t.h, a: t.a, s: r.s, p: r.p, et: r.et, my }); const pr = e.c === 'CHC' ? 4 : 1.2; S.bank[t.w] = r2(S.bank[t.w] + (nm === 'Final' ? pr * 4 : pr)); } this.settleKO(K); if (K.winner) this.news('cup', `${clubBy(K.winner).name} win the ${K.name}`, K.winner === S.club ? 'What a night. The trophy is yours.' : `They beat ${clubBy(R[0].w === R[0].h ? R[0].a : R[0].h).name} in the final.`); } }
    S.ev++; this.pass(S.ev < S.cal.length ? max(1, S.cal[S.ev].d - e.d) : 7, e); return out;
  },
  /* Put a result into the table and the players' records. */
  record(h, a, r, comp, my) {
    const S = this.S, T = S.tab, [x, y] = r.s; if (comp === 'L') for (const [c, f, g] of [[h, x, y], [a, y, x]]) { const t = T[c]; t.p++; t.gf += f; t.ga += g; const k = f > g ? 'W' : f < g ? 'L' : 'D'; t[k.toLowerCase()]++; t.pts += k === 'W' ? 3 : k === 'D' ? 1 : 0; t.f = (t.f + k).slice(-5); }
    [h, a].forEach((c, t) => {
      const f = r.s[t], g = r.s[1 - t], sheet = r.L[t], mine = c === S.club, res = f > g ? 0.35 : f < g ? -0.35 : 0; for (const [k, l] of [['xi', sheet.xi], ['on', sheet.on]]) for (const id of l) { const p = this.p(id); if (!p) continue; const gl = r.ev.filter((e) => e.t === t && e.by === id && !e.og).length, as = r.ev.filter((e) => e.t === t && e.as === id).length, back = WD[p.role] > 0.7, v = clamp(6.3 + res + gl * 0.95 + as * 0.55 + (back ? (g === 0 ? 0.55 : g > 2 ? -0.45 : 0) : 0) + gauss() * 0.28, 4, 10); p.st.ap++; p.st.g += gl; p.st.as += as; p.st.rt += v; if (g === 0 && back) p.st.cs++; p.fm = clamp(p.fm * 0.7 + (v - 6.6) * 0.8, -3, 3); if (mine) { p.idle = 0; p.mo = clamp(p.mo + (k === 'xi' ? 0.03 : 0.01) + res * 0.04, 0, 1); if (r.fit && r.fit[id] !== undefined) p.en = r.fit[id]; else p.en = max(0.35, p.en - (k === 'xi' ? 0.34 - p.at[5] * 0.0012 : 0.12)); } }
      for (const [id, k] of r.cards[t]) { const p = this.p(id); if (!p) continue; if (k === 'red') { p.st.rc++; if (mine) p.sus = 2; } else { p.st.yc++; p.yel++; if (p.yel % 5 === 0 && mine) p.sus = 1; } } if (mine) this.after(sheet, r, t, comp, h, a);
    });
  },
  after(sheet, r, t, comp, h, a) {                           // what your own match does to your squad and your job
    const S = this.S, inS = new Set([...sheet.xi, ...sheet.on]), cards = new Map(r.cards[t]), f = r.s[t], g = r.s[1 - t], opp = t ? h : a; for (const p of this.sq()) { if (p.sus && !cards.has(p.id)) p.sus--; if (!inS.has(p.id) && !p.inj) { p.idle++; if (p.idle > 3 && ovr(p) > this.strength(S.club).o - 2) p.mo = clamp(p.mo - 0.05, 0, 1); } }
    for (const id of sheet.xi) { const p = this.p(id); if (p && chance(0.016 * (1.7 - p.en))) { p.inj = 6 + floor(rnd() * rnd() * 60); this.news('injury', `${p.last} is injured`, `He will be out for about ${p.inj > 13 ? Math.round(p.inj / 7) + ' weeks' : p.inj + ' days'}.`); } }
    for (const [id, k] of r.cards[t]) { const p = this.p(id); if (p && p.sus) this.news('ban', `${p.last} is suspended`, k === 'red' ? 'A red card means he misses the next two matches.' : 'That was his fifth booking, so he misses the next match.'); }
    const A = this.strength(S.club).o, B = this.strength(opp).o, x = 1 / (1 + exp(-(A - B + (t ? -3.3 : 2)) * 0.12)), won = r.p ? r.p[t] > r.p[1 - t] : f > g, pts = won ? 1 : f === g && !r.p ? 0.42 : 0; S.conf = clamp(S.conf + (pts - x) * (comp === 'L' ? 9 : 6) * (S.short ? 1.6 : 1), 0, 100); S.tally.p++; S.tally[won ? 'w' : f === g && !r.p ? 'd' : 'l']++; S.last = { h, a, s: r.s, p: r.p, comp };
    if (S.conf < 22 && !S.warned) { S.warned = true; this.news('board', 'The board is worried', 'Results have to improve soon, or the club will look for a new manager.'); } if (S.conf > 40) S.warned = false; if (S.conf <= 4 && this.played() > (S.short ? 6 : 10)) S.sacked = 'Results never improved, and the board has run out of patience.';
  },
  checkTitle() { const S = this.S, lg = this.lg; if (lg.conf || S.champion) return; const T = this.table(), left = S.fx.length - S.tab[T[0]].p, gap = S.tab[T[0]].pts - S.tab[T[1]].pts, leftB = S.fx.length - S.tab[T[1]].p; if (gap > leftB * 3 || (left === 0 && leftB === 0)) { S.champion = T[0]; this.news('cup', `${clubBy(T[0]).name} are champions`, T[0] === S.club ? `You have won the ${lg.name}!` : `They have won the ${lg.name}${left ? ` with ${left} to play` : ''}.`); } },

  /* ---- Time passing between matches ---- */
  pass(days, e) {
    const S = this.S, fast = S.train === 3 ? 0.104 : 0.084; for (const p of this.sq()) { p.en = min(1, p.en + days * fast * (p.age > 31 ? 0.88 : 1)); if (p.inj) { p.inj = max(0, p.inj - days); if (!p.inj) { p.en = min(p.en, 0.85); this.news('fit', `${p.last} is fit again`, 'He is back in full training.'); } } p.mo += (0.6 - p.mo) * 0.03; }
    if (e.k === 'L') { S.bank[S.club] = r2(S.bank[S.club] + S.inc - this.wages() * (38 / S.fx.length)); if (e.r % 4 === 3) this.develop(); if (this.open()) { const n = 1 + floor(rnd() * 3); for (let i = 0; i < n; i++) this.aiDeal(); this.bids(); } this.fresh(); if (e.r === floor(S.fx.length * 0.45)) { const l = this.sq().filter((p) => p.ct === 1); if (l.length) this.news('contract', 'Contracts running out', `${l.map((p) => p.last).slice(0, 6).join(', ')}${l.length > 6 ? ' and others' : ''} can leave for nothing at the end of the season unless you renew.`); } } S.offers = S.offers.filter((o) => o.till >= this.day() && this.S.squads[S.club].includes(o.id));
  },
  develop() {                                                // young players grow towards their potential, faster when they play
    const S = this.S, mine = new Set(S.squads[S.club]); for (const p of this.ppl.values()) { if (p.age > 27) continue; const r = ovr(p); if (r >= p.pot) continue; const k = (p.age < 21 ? 0.85 : p.age < 24 ? 0.62 : 0.3) * sat((p.pot - r) / 7 + 0.15) * (p.st.ap > 2 ? 1.15 : 0.7) * (mine.has(p.id) && S.train === 4 ? 1.35 : 1) * (S.short ? 1.9 : 1); let n = k; while (n > 0) { if (chance(min(1, n))) { const W = WEIGH[p.role], i = +chooseBy([0, 1, 2, 3, 4, 5, 6], (q) => W[q] * (mine.has(p.id) ? (S.train === 1 && (q === 1 || q === 3) ? 1.7 : S.train === 2 && (q === 4 || q === 5) ? 1.7 : 1) : 1) + 0.02 * (q < 6)); if (i < 6 || p.role === 'GK') p.at[i] = min(97, p.at[i] + 1); } n--; } }
  },
  wages(code = this.S.club) { return r2(this.sq(code).reduce((s, p) => s + p.w, 0)); },
  m(v) { return money(v, this.cur); },
  news(k, t, b) { this.S.news.unshift({ k, t, b, d: this.S.cal.length ? this.day() : 0, y: this.S.year, n: 1 }); if (this.S.news.length > 60) this.S.news.length = 60; },

  /* ---- Transfer market ---- */
  star(p, code) { const L = this.sq(code).map((q) => ovr(q)).sort((a, b) => b - a), r = ovr(p), i = L.indexOf(r); return i < 3 ? 1.5 : i < 7 ? 1.3 : i < 12 ? 1.14 : 0.98; },
  ask(p, code) { return r2(worth(p) * (p.list ? 0.92 : this.star(p, code)) * (p.age < 22 && p.pot > ovr(p) + 6 ? 1.12 : 1)); },
  /* How much a player likes the idea of joining you, 0 to 100. */
  keen(p, code) { const A = this.strength(this.S.club).o, B = code ? this.strength(code).o : A - 4, r = ovr(p); return clamp(58 + (A - B) * 4.5 - max(0, r - A - 3) * 8 + (this.S.rep - 50) * 0.35 + (p.list ? 22 : 0) + (p.mo < 0.35 ? 15 : 0) + (code ? 0 : 20), 0, 100); },
  mood: (v) => (v >= 62 ? ['Keen to join', 'g'] : v >= 40 ? ['Open to a move', 'y'] : v >= 20 ? ['Needs convincing', 'o'] : ['Not interested', 'r']),
  terms(p, code) { const k = this.keen(p, code); return Math.round(max(p.w, wageOf(p)) * (1.04 + max(0, 60 - k) * 0.011) * 10000) / 10000; },
  offer(p, amt) {                                            // your bid for someone else's player: accepted, countered or refused
    const S = this.S, code = this.clubOf(p.id), t = S.talks[p.id] || (S.talks[p.id] = { n: 0, ask: this.ask(p, code), min: 0, off: 0 }); if (!t.min) t.min = r2(t.ask * (0.87 + rnd() * 0.08)); if (t.off) return { ok: false, off: true, msg: `${clubBy(code).name} have ended the talks. Try again in the next window.` }; if (amt > S.bank[S.club]) return { ok: false, msg: 'You do not have that much to spend.' };
    if (this.keen(p, code) < 20) return { ok: false, msg: `${p.last} has told his club he does not want to join you.` }; if (amt >= t.ask || (amt >= t.min && chance(0.35 + 0.6 * (amt - t.min) / max(0.01, t.ask - t.min)))) { t.fee = amt; return { ok: true, fee: amt, msg: `${clubBy(code).name} accept ${this.m(amt)}.` }; }
    t.n++; if (amt < worth(p) * 0.7) { if (t.n > 1) { t.off = 1; return { ok: false, off: true, msg: `${clubBy(code).name} are insulted and walk away from the table.` }; } return { ok: false, msg: `Nowhere near enough. ${clubBy(code).name} value him far higher than that.` }; } if (t.n > 3) { t.off = 1; return { ok: false, off: true, msg: `${clubBy(code).name} have lost patience and ended the talks.` }; }
    t.ask = r2(max(t.min, t.ask - (t.ask - max(amt, t.min)) * (0.25 + rnd() * 0.25))); return { ok: false, counter: t.ask, msg: `${clubBy(code).name} want ${this.m(t.ask)}.` };
  },
  sign(p, fee, wage, yrs) {
    const S = this.S, from = this.clubOf(p.id); if (S.squads[S.club].length >= 30) return 'Your squad is full. Sell or release someone first.'; if (fee > S.bank[S.club]) return 'You cannot afford him.'; this.move(p, from, S.club, fee); Object.assign(p, { w: wage, ct: yrs, list: 0, mo: 0.8, since: S.yr, idle: 0, en: max(p.en, 0.85) }); this.number(p, S.club); delete S.talks[p.id]; if (S.auto) this.autoPick(); this.news('in', `${p.first}. ${p.last} signs`, from ? `He joins from ${clubBy(from).name} for ${this.m(fee)}.` : 'He joins on a free transfer.'); return '';
  },
  number(p, code) { const used = new Set(this.sq(code).filter((q) => q !== p).map((q) => q.num)); if (used.has(p.num) || p.num > 40) { p.num = (NUMS[p.role] || []).find((n) => !used.has(n)) || 0; for (let n = 20; !p.num; n++) if (!used.has(n)) p.num = n; } },
  move(p, from, to, fee) { const S = this.S; if (from) { S.squads[from] = S.squads[from].filter((i) => i !== p.id); S.bank[from] = r2(S.bank[from] + fee); } else S.free = S.free.filter((i) => i !== p.id); if (to) { S.squads[to].push(p.id); S.bank[to] = r2(S.bank[to] - fee); } else { S.free.push(p.id); p.num = 60; } this.fresh(from); this.fresh(to); if (from && from !== S.club && p.role === 'GK') this.restock(from, false, ['GK']); },
  /* Clubs who could use a player and can pay for him. */
  buyers(p, n = 3) { const S = this.S, r = ovr(p), v = worth(p); return shuf(LGCLUBS.map((c) => c.code).filter((c) => { if (c === S.club || S.squads[c].length > 27 || S.bank[c] < v * 0.75) return false; const o = this.strength(c).o; return r > o - 6 && r < o + 5; })).slice(0, n).map((c) => ({ id: p.id, from: c, amt: r2(min(S.bank[c], v * (0.8 + rnd() * 0.32) * (p.mo < 0.3 ? 0.9 : 1))), till: this.day() + 21, n: 0 })); },
  sell(o) { const S = this.S, p = this.p(o.id); if (S.squads[S.club].length <= 16) return 'You need at least sixteen players.'; if (p.role === 'GK' && this.sq().filter((q) => q.role === 'GK').length < 2) return 'You cannot sell your only goalkeeper.'; this.move(p, S.club, o.from, o.amt); Object.assign(p, { list: 0, mo: 0.7, ct: 4, w: wageOf(p), since: 0 }); this.number(p, o.from); S.offers = S.offers.filter((q) => q.id !== p.id); this.fixXI(); this.news('out', `${p.first}. ${p.last} leaves`, `He joins ${clubBy(o.from).name} for ${this.m(o.amt)}.`); return ''; },
  haggle(o) { o.n++; const p = this.p(o.id), v = worth(p) * this.star(p, this.S.club), k = clamp(0.8 - (o.amt / v - 0.75) * 1.4 - (o.n - 1) * 0.25, 0.05, 0.85); if (chance(k)) { o.amt = r2(min(this.S.bank[o.from], o.amt * (1.08 + rnd() * 0.1))); return `${clubBy(o.from).name} raise their offer to ${this.m(o.amt)}.`; } if (chance(0.5)) return `${clubBy(o.from).name} will not go higher.`; this.S.offers = this.S.offers.filter((q) => q !== o); o.gone = true; return `${clubBy(o.from).name} have walked away.`; },
  bids() {                                                   // interest in your players: listed men attract more of it
    const S = this.S; for (const p of this.sq()) { if (S.offers.length > 5 || S.offers.some((o) => o.id === p.id)) continue; if (!chance(p.list ? 0.5 : p.fm > 1 ? 0.025 : 0.009)) continue; const o = this.buyers(p, 1)[0]; if (!o) continue; if (!p.list) o.amt = r2(min(S.bank[o.from], o.amt * (1.08 + rnd() * 0.25))); S.offers.push(o); this.news('bid', `Offer for ${p.last}`, `${clubBy(o.from).name} have offered ${this.m(o.amt)}. See Transfers to answer.`); }
  },
  aiDeal() {
    const S = this.S, B = pick(LGCLUBS).code; if (B === S.club || S.squads[B].length > 25) return; const need = chooseBy(ROLES, (r) => { const l = this.sq(B).filter((p) => p.role === r).map(ovr); return max(0.2, clubBy(B).ovr + 2 - (l.length ? max(...l) : 50)); }), o = this.strength(B).o; let best = null;
    for (let k = 0; k < 60 && !best; k++) { const A = pick(LGCLUBS).code; if (A === B || A === S.club || S.squads[A].length < 19) continue; const p = pick(this.sq(A)), r = ovr(p); if (p.role !== need || r < o - 2 || r > o + 5 || this.strength(A).o > o + 4) continue; const f = r2(worth(p) * (0.95 + rnd() * 0.35)); if (f < S.bank[B] * 0.8) best = [p, A, f]; } if (!best) return; const [p, A, f] = best; this.move(p, A, B, f); this.number(p, B); p.ct = 4; if (f > 18 || this.teams().includes(B) && f > 6) this.news('deal', `${p.first}. ${p.last} to ${clubBy(B).name}`, `The deal with ${clubBy(A).name} is worth ${this.m(f)}.`);
  },
  renew(p, yrs) { const S = this.S; if (p.mo < 0.3) return `${p.last} is unhappy and will not sign a new deal.`; const w = this.renewWage(p); p.w = w; p.ct = yrs; p.mo = min(1, p.mo + 0.12); this.news('contract', `${p.last} signs a new deal`, `He is yours for ${yrs} more year${yrs > 1 ? 's' : ''}.`); return ''; },
  renewWage(p) { return Math.round(max(p.w, wageOf(p)) * (1.05 + max(0, 0.6 - p.mo) * 0.5) * 10000) / 10000; },
  release(p) { const S = this.S; if (S.squads[S.club].length <= 16) return 'You need at least sixteen players.'; if (p.role === 'GK' && this.sq().filter((q) => q.role === 'GK').length < 2) return 'You cannot release your only goalkeeper.'; S.bank[S.club] = r2(S.bank[S.club] - p.w * 10); this.move(p, S.club, null, 0); p.ct = 0; this.fixXI(); this.news('out', `${p.last} is released`, `It cost ${this.m(p.w * 10)} to end his contract.`); return ''; },
  search(f) { const S = this.S, mine = new Set(S.squads[S.club]), where = {}; for (const c in S.squads) for (const i of S.squads[c]) where[i] = c; const L = f.lg === 'free' ? new Set(['']) : f.lg ? new Set([...S.div[f.lg].in, ...S.div[f.lg].out]) : null, o = []; for (const p of this.ppl.values()) { if (mine.has(p.id)) continue; const c = where[p.id] || ''; if (!c && !S.free.includes(p.id)) continue; if (L && !L.has(c)) continue; if (f.role && p.role !== f.role) continue; if (f.age && (f.age > 0 ? p.age > f.age : p.age < -f.age)) continue; const r = ovr(p); if (f.min && r < f.min) continue; const v = c ? worth(p) : 0; if (f.max && v > f.max) continue; o.push({ p, c, r, v }); } const k = { r: (a, b) => b.r - a.r || a.v - b.v, v: (a, b) => a.v - b.v || b.r - a.r, pot: (a, b) => b.p.pot - a.p.pot, age: (a, b) => a.p.age - b.p.age || b.r - a.r }[f.sort || 'r']; return o.sort(k); },

  /* ---- End of season ---- */
  endSeason() {
    const S = this.S, lg = this.lg, T = this.table(), pos = this.place(), won = [], prize = lg.conf ? r2(2 + (9 - pos) * 0.9) : r2(5 + (21 - pos) * 1.45), champ = lg.conf ? S.ko.PO.winner : S.champion || T[0]; if (champ === S.club) won.push(lg.conf ? 'Continental Soccer League' : lg.name); for (const k of ['CUP', 'CHC']) if (S.ko[k] && S.ko[k].winner === S.club) won.push(S.ko[k].name); S.bank[S.club] = r2(S.bank[S.club] + prize);
    const g = S.goal.k, seed = lg.conf ? S.ko.PO.rounds[0].some((t) => t.h === S.club || t.a === S.club) : false, ok = g === 'title' ? champ === S.club : g === 'po' ? seed : g === 'six' ? pos <= 6 : pos <= +g.slice(1), down = lg.down && pos > T.length - lg.down; S.conf = clamp(S.conf + (ok ? 16 : -20) + won.length * 10, 0, 100); S.rep = clamp(S.rep + (ok ? 5 : -4) + won.length * 6, 5, 99);
    const L = this.teams().flatMap((c) => this.sq(c).map((p) => ({ p, c }))), top = L.slice().sort((a, b) => b.p.st.g - a.p.st.g || a.p.st.ap - b.p.st.ap)[0], best = L.filter((q) => q.p.st.ap > S.fx.length * 0.5).sort((a, b) => b.p.st.rt / b.p.st.ap - a.p.st.rt / a.p.st.ap)[0] || top, mine = this.sq().filter((p) => p.st.ap > 5).sort((a, b) => b.st.rt / b.st.ap - a.st.rt / a.st.ap)[0] || this.sq()[0], rel = lg.down ? T.slice(-lg.down) : [], others = LEAGUES.filter((l) => l !== lg).map((l) => { const t = S.div[l.id].in.slice().sort((a, b) => this.strength(b).o + gauss() * 1.5 - this.strength(a).o); return { id: l.id, name: l.name, champ: t[0], top: t }; });
    const out = lg.down ? S.div[S.lg].out.slice().sort((a, b) => this.strength(b).o + gauss() * 2 - this.strength(a).o).slice(0, lg.down) : [];
    S.over = { pos, won, prize, ok, goal: S.goal.t, champ, rel, up: out, down, top: [top.p.id, top.c, top.p.st.g], best: [best.p.id, best.c, r2(best.p.st.rt / max(1, best.p.st.ap))], mine: [mine.id, mine.st.g, mine.st.as, r2(mine.st.rt / max(1, mine.st.ap))], others: others.map((o) => [o.name, o.champ]), pts: S.tab[S.club].pts, left: this.sq().filter((p) => p.ct <= 1).map((p) => p.id) };
    S.hist.push({ y: S.year, club: S.club, pos, won, pts: S.tab[S.club].pts }); const o = {}; for (const q of others) o[q.id] = q.top; o[S.lg] = lg.conf ? [champ, ...T.filter((c) => c !== champ)] : T; S.champs = [...o.ALB.slice(0, 5), ...o.IBE.slice(0, 5), ...o.CSL.slice(0, 4), ...WORLD.clubs]; if (down) S.sacked = `${this.club.name} are relegated, and the board has let you go.`; else if (S.conf < 12) S.sacked = `You were asked to: ${S.goal.t.toLowerCase()}. The board has decided on a change.`; this.jobs = null;
  },
  /* Clubs that would hire you: near your reputation, a step up when things went well. */
  offers2(n = 3) { const S = this.S, want = 66 + S.rep * 0.2, l = LEAGUES.flatMap((g) => S.div[g.id].in.filter((c) => c !== S.club && !(S.over && S.over.rel.includes(c))).map((c) => [c, g.id])).filter(([c]) => { const o = clubBy(c).ovr; return S.sacked ? o <= want + 1 && o > want - 9 : o > this.club.ovr && o <= want + 4; }); return shuf(l).slice(0, n); },
  take(code, lg) { const S = this.S, mid = !S.over; S.club = code; const move = lg !== S.lg; S.lg = lg; S.sacked = null; S.conf = 58; S.offers = []; S.talks = {}; S.form = clubBy(code).form; S.press = clubBy(code).press; S.ment = 0; S.auto = true; S.bank[code] = r2(max(S.bank[code], this.baseBudget(code) * 0.7)); if (mid && move) { S.year += lg === 'CSL' ? 1 : 0; this.season(); } else if (mid) { S.inc = r2(1.2 * this.wages() * 38 / S.fx.length); this.autoPick(); const rk = this.rank(code); S.goal = this.lg.conf ? { k: 'six', t: 'Finish in the top six of your conference' } : rk <= 10 ? { k: 'p10', t: 'Finish in the top half' } : { k: 'p17', t: 'Avoid relegation' }; } this.news('board', `${clubBy(code).name} appoint you`, 'A fresh start. Good luck.'); },
  nextSeason() {
    const S = this.S, lg = this.lg, o = S.over; if (o) { const D = S.div[Object.keys(S.div).find((k) => S.div[k].in.includes(o.rel[0]) || k === S.lg)]; if (o.rel.length && D) { D.in = D.in.filter((c) => !o.rel.includes(c)).concat(o.up); D.out = D.out.filter((c) => !o.up.includes(c)).concat(o.rel); } }
    S.yr++; S.year++; for (const [id, p] of [...this.ppl]) { p.age++; if (p.age > 30) { const k = p.age > 33 ? 2 : 1; p.at[0] = max(28, p.at[0] - k - floor(rnd() * 2)); p.at[5] = max(28, p.at[5] - floor(rnd() * (k + 1))); const W = WEIGH[p.role]; for (let i = 1; i < 7; i++) if (W[i] && i !== 5 && chance(0.3 * k)) p.at[i] = max(28, p.at[i] - 1); } p.pot = max(p.age > 27 ? ovr(p) : p.pot, ovr(p)); p.w = max(p.w, this.S.squads[S.club].includes(id) ? p.w : wageOf(p)); }
    for (const c of LGCLUBS) { const code = c.code, mine = code === S.club; for (const p of this.sq(code)) { if (p.age >= 35 && chance((p.age - 33) * 0.24)) { S.squads[code] = S.squads[code].filter((i) => i !== p.id); this.ppl.delete(p.id); if (mine) this.news('out', `${p.last} retires`, `He calls it a day at ${p.age}.`); } else if (mine && --p.ct <= 0) { S.squads[code] = S.squads[code].filter((i) => i !== p.id); S.free.push(p.id); p.ct = 0; this.news('out', `${p.last} leaves on a free`, 'His contract ran out.'); } } this.restock(code, mine); if (!mine) S.bank[code] = r2(S.bank[code] * 0.6 + this.baseBudget(code) * (0.7 + rnd() * 0.4)); else S.bank[code] = r2(max(0, S.bank[code]) + this.baseBudget(code) * (0.22 + S.conf * 0.0035)); }
    const keep = S.free.map((i) => this.p(i)).filter((p) => p && p.age < 35).sort(() => rnd() - 0.5).slice(0, 16); for (const i of S.free) if (!keep.some((p) => p.id === i)) this.ppl.delete(i); S.free = keep.map((p) => p.id); while (S.free.length < 12) S.free.push(this.freeAgent().id); this.fresh(); S.sacked = null; this.season(); for (let i = 0; i < 40; i++) this.aiDeal(); this.fresh();
  },
  restock(code, mine, only) {                                    // academy players keep every squad deep enough in every position
    const S = this.S, c = clubBy(code), lg = leagueOf(code), want = { GK: 2, CB: 4, FB: 4, DM: 2, CM: 3, AM: 1, W: 3, ST: 2 }, L = () => this.sq(code), names = []; const add = (role, kid) => { const pool = weighted(rnd, lg.mix), nat = lg.home[pool] && chance(0.75) ? lg.home[pool] : pick(NATIONS[pool].split(' ')), p = mkPerson(rnd, role, c.ovr - (kid ? 15 - rnd() * 7 : 5 - rnd() * 5), pool, nat, kid ? 16 + floor(rnd() * 3) : 19 + floor(rnd() * 5)); let n = 0; do { p.last = pick(NAMES[pool]); } while (n++ < 30 && L().some((q) => q.last === p.last)); p.num = 99; this.join(p, 3); S.squads[code].push(p.id); this.number(p, code); names.push(p.last); };
    for (const r of only || ROLES) while (L().filter((p) => p.role === r).length < want[r] - (mine ? (r === 'GK' ? 0 : 1) : 0)) add(r, mine); if (only) return; if (mine) { for (let i = 0; i < 2 && L().length < 29; i++) add(pick(['CB', 'FB', 'CM', 'W', 'ST', 'AM', 'DM']), true); if (names.length) this.news('youth', 'New faces from the academy', `${names.join(', ')} join the first team squad.`); } else { while (L().length < 20) add(pick(ROLES), false); while (L().length > 26) { const w = L().filter((p) => L().filter((q) => q.role === p.role).length > want[p.role]).sort((a, b) => ovr(a) - ovr(b))[0]; if (!w) break; S.squads[code] = S.squads[code].filter((i) => i !== w.id); this.ppl.delete(w.id); } }
  },
};
const money = (v, c) => { const a = abs(v), s = v < 0 ? '-' : ''; return a >= 0.9995 ? `${s}${c}${a >= 100 ? Math.round(a) : (Math.round(a * 10) / 10).toString()}M` : `${s}${c}${a >= 0.0995 ? Math.round(a * 1000 / 5) * 5 : (Math.round(a * 10000) / 10).toString()}K`; };

/* ---- A match in progress. Stored every few seconds, so a call, a flat battery or a refresh does not cost you the game. ---- */
const Live = {
  t: 0,
  peek() { return Vault.json('live'); }, clear() { Vault.del('live'); },
  /* Career players are found by id, exhibition players by their place in the club's squad. */
  ref(p, T) { const c = p.info ? p.info.cid : p.cid; return M.comp ? c : rosterOf(T.club).findIndex((q) => q.id === c); },
  who(r, code, car) { return car ? this.mg(car).p(r) : rosterOf(clubBy(code))[r]; }, mg: (car) => (car === 9 ? Nat : Car),
  save() {
    const c = Game.conf; if (!c || !M.teams.length || !['play', 'pause', 'replay', 'stats', 'scene'].includes(Game.st) || c.trophy || M.comp && !Mg.S) return; const pl = (p, T) => [this.ref(p, T), +p.fit.toFixed(3), p.cards, p.goals || 0, p.sent ? 1 : 0, p.on === undefined ? -1 : p.on, p.disc || 0];
    const o = { v: 1, at: Date.now(), car: M.comp ? Mg.slot : 0, ev: M.comp ? Mg.S.ev : 0, conf: { mode: c.mode, home: c.home, away: c.away, mins: M.mins, diff: M.diff, seats: c.seats, knock: c.knock, rain: c.rain, heat: c.heat, comp: c.comp, mgr: c.mgr }, st: M.state, score: M.score, half: M.half, clock: Math.round(M.clock), stop: Math.round(M.stop), added: M.added, first: M.first, first3: M.first3, cooled: M.cooled, poss: M.poss, bx: +ball.x.toFixed(1), bz: +ball.z.toFixed(1), last: M.lastGoal ? M.lastGoal.team : -1, pso: M.pso && { k: M.pso.k, toss: M.pso.toss, first: M.pso.first, side: M.pso.side, turn: M.pso.turn, win: M.pso.win, done: M.pso.done },
      T: M.teams.map((T) => ({ form: T.form, press: T.press, ment: T.ment, subs: T.subs, wins: T.wins, extra: T.extra, s: T.st, xi: T.players.map((p) => pl(p, T)), bn: T.bench.map((b) => [this.ref(b, T), b.fit === undefined ? 1 : +b.fit.toFixed(3)]), off: T.off.map((p) => pl(p, T)) })), goals: M.goals.map((g) => ({ team: g.team, min: g.min, og: g.og, D: g.D, by: g.by ? [g.by.team, this.ref(g.by, M.teams[g.by.team])] : null, as: g.assist ? [g.assist.team, this.ref(g.assist, M.teams[g.assist.team])] : null })) };
    Vault.set('live', JSON.stringify(o)); this.t = 0;
  },
  tick(dt) { if ((this.t += dt) > 5 && M.state !== 'goal') this.save(); },
  /* Rebuild the match description from what was stored. Null when it no longer fits the career it belongs to. */
  conf(L) {
    const c = { ...L.conf }, codes = [CLUBS[c.home], CLUBS[c.away]].map((k) => k && k.code); if (L.v !== 1 || !codes[0] || !codes[1]) return null; if (L.car) { const G = this.mg(L.car), U = L.car === 9 ? Nats : Career; if (!G.S || G.slot !== L.car || G.S.ev !== L.ev || G.S.over || G.S.sacked) return null; const g = G.next(); Mg = G; UI = U; if (!g || g.h !== codes[0] || g.a !== codes[1]) return null; U.g = g; U.hold = L.T.map((T, t) => ({ xi: T.xi.map((e) => this.who(e[0], codes[t], L.car)) })); c.done = (o) => U.after(o); }
    const F = c.mode === 7 ? FORMATIONS7 : FORMATIONS, sq = L.T.map((T, t) => { const S = F[T.form]; if (!S) return null; const xi = T.xi.map((e, i) => { const p = this.who(e[0], codes[t], L.car); return p && { ...matchInfo(p, S[i]), fit: e[1] }; }), bench = T.bn.map(([r, f]) => { const p = this.who(r, codes[t], L.car); return p && { ...matchInfo(p), fit: f }; }); return xi.every(Boolean) && bench.every(Boolean) ? { xi, bench } : null; }); if (!sq[0] || !sq[1]) return null;
    return Object.assign(c, { sqH: sq[0], sqA: sq[1], formH: L.T[0].form, formA: L.T[1].form, tacH: { press: L.T[0].press, ment: L.T[0].ment }, tacA: { press: L.T[1].press, ment: L.T[1].ment }, resume: L });
  },
  /* Put score, clock, cards, subs and tired legs back, then restart from where the ball was. */
  apply(L) {
    const F = M.mode === 7 ? FORMATIONS7 : FORMATIONS, codes = M.teams.map((T) => T.club.code), dress = (p, e) => Object.assign(p, { fit: e[1], stam: e[1], cards: e[2], goals: e[3], sent: !!e[4], out: !!e[4], disc: e[6] || undefined, ...(e[5] < 0 ? {} : { on: e[5] }) }); M.teams.forEach((T, t) => { const o = L.T[t]; T.players.forEach((p, i) => { dress(p, o.xi[i]); if (p.out) { p.x = 0; p.z = P.W / 2 + 60; } }); T.off = o.off.map((e) => dress(mkPlayer(T, 0, matchInfo(this.who(e[0], codes[t], L.car), F[T.form][1])), e)); T.subs = o.subs; Object.assign(T.st, o.s); if (L.half % 2 === 0) T.dir *= -1; T.wins = o.wins || 0; T.extra = o.extra || 0; });
    const find = (r) => { if (!r) return null; const T = M.teams[r[0]]; return [...T.players, ...T.off].find((p) => this.ref(p, T) === r[1]) || null; }; Object.assign(M, { score: L.score.slice(), half: L.half, clock: L.clock, stop: L.stop, added: L.added, first: L.first }); M.goals = L.goals.map((g) => ({ team: g.team, min: g.min, og: g.og, D: g.D, by: find(g.by), assist: find(g.as) })); M.lastGoal = M.goals[M.goals.length - 1] || null; M.heat = !!L.conf.heat; M.cooled = L.cooled || 0; M.first3 = L.first3 || 0;
    if (L.pso) { M.pso = { live: false, t: 0, ...L.pso }; if (M.pso.done) { M.state = 'full'; return; } const n = M.pso.turn === undefined ? M.pso.first : M.pso.turn; turnEnds(n); setupSet({ type: 'penalty', team: n, x: 0, z: 0 }); return; } if (['half', 'full', 'et', 'et2'].includes(L.st)) { M.state = L.st; return; } if (L.st === 'goal' || L.st === 'replay') { setupSet({ type: 'kickoff', team: 1 - L.last, x: 0, z: 0 }); return; }
    const k = P.k, deep = P.L / 2 - 26 * k; if (abs(L.bx) > deep) setupSet({ type: 'goalkick', team: M.teams.find((T) => T.dir === -sign(L.bx)).id, x: L.bx, z: L.bz }); else setupSet({ type: 'freekick', team: L.poss, x: clamp(L.bx, -deep + 10 * k, deep - 10 * k), z: clamp(L.bz, -P.W / 2 + 7 * k, P.W / 2 - 7 * k) });
  },
  text(L) { const n = [L.conf.home, L.conf.away].map((i) => CLUBS[i].name), m = min(floor(L.clock / 60) + 1, HALF_LIM[L.half] || 90); return `${n[0]} ${L.score[0]}-${L.score[1]} ${n[1]}, ${L.pso ? 'penalties' : L.st === 'half' ? 'half time' : L.st === 'full' ? 'full time' : L.st === 'et' ? 'extra time' : m + "'"}`; },
  async resume() {
    const L = this.peek(); if (!L) return false; if (L.car && !this.mg(L.car).load(L.car)) { this.clear(); return false; } const c = this.conf(L); if (!c) { this.clear(); toast('That match can no longer be resumed'); return false; }
    if (L.st === 'full' && L.car) { newMatch(c); this.apply(L); Game.conf = c; Game.finish(); return true; } if (c.seats.length > 1) { M.next2 = [CLUBS[c.home], CLUBS[c.away]]; Sides.open(() => Menu.home(), (s) => Game.start({ ...c, seats: s })); const D = Sides.devs(); Sides.pos = {}; c.seats.forEach((q, i) => { const d = D.find((e) => e.dev === q.dev) || D[i]; if (d) Sides.pos[d.dev] = q.team ? 1 : -1; }); Sides.draw(); return true; } Game.start(c); return true;
  },
};
/* ============================================================
   15b. WORLD NATIONS CUP: 48 teams, twelve groups, knock-out rounds to the final.
   Rules follow the official regulations for the 2026 finals: draw, tie-breaks, third-placed teams, cards, extra time, squads and awards.
   It borrows line-ups, simulation and squad handling from the club career.
   ============================================================ */
const GL = 'ABCDEFGHIJKL', HOSTS = { '@MEX': 0, '@CAN': 1, '@USA': 3 };                      // the three hosts top groups A, B and D
/* Which third-placed team meets which group winner, for each of the 495 ways eight groups can supply them. Eight letters per row: the opponents of 1A 1B 1D 1E 1G 1I 1K 1L. */
const THIRDS = 'EJIFHGLKHGIDJFLKEJIDHGLKEJIDHFLKEGIDJFLKEGJDHFLKEGIDHFLKEGJDHFLIEGJDHFIKHGICJFLKEJICHGLKEJICHFLKEGICJFLKEGJCHFLKEGICHFLKEGJCHFLIEGJCHFIKHGICJDLKCJIDHFLKCGIDJFLKCGJDHFLKCGIDHFLKCGJDHFLICGJDHFIKEJICHDLKEGICJDLKEGJCHDLKEGICHDLKEGJCHDLIEGJCHDIKCJEDIFLKCJEDHFLKCEIDHFLKCJEDHFLICJEDHFIKCGEDJFLKCGEDIFLKCGEDJFLICGEDJFIKCGEDHFLKCGJDHFLECGJDHFEKCGEDHFLICGEDHFIKCGJDHFEIHJBFIGLKEJIBHGLKEJBFIHLKEJBFIGLKEJBFHGLKEGBFIHLKEJBFHGLIEJBFHGIKHJBDIGLKHJBDIFLKIGBDJFLKHGBDJFLKHGBDIFLKHGBDJFLIHGBDJFIKEJBDIHLKEJBDIGLKEJBDHGLKEGBDIHLKEJBDHGLIEJBDHGIKEJBDIFLKEJBDHFLKEIBDHFLKEJBDHFLIEJBDHFIKEGBDJFLKEGBDIFLKEGBDJFLIEGBDJFIKEGBDHFLKHGBDJFLEHGBDJFEKEGBDHFLIEGBDHFIKHGBDJFEIHJBCIGLKHJBCIFLKIGBCJFLKHGBCJFLKHGBCIFLKHGBCJFLIHGBCJFIKEJBCIHLKEJBCIGLKEJBCHGLKEGBCIHLKEJBCHGLIEJBCHGIKEJBCIFLKEJBCHFLKEIBCHFLKEJBCHFLIEJBCHFIKEGBCJFLKEGBCIFLKEGBCJFLIEGBCJFIKEGBCHFLKHGBCJFLEHGBCJFEKEGBCHFLIEGBCHFIKHGBCJFEIHJBCIDLKIGBCJDLKHGBCJDLKHGBCIDLKHGBCJDLIHGBCJDIKCJBDIFLKCJBDHFLKCIBDHFLKCJBDHFLICJBDHFIKCGBDJFLKCGBDIFLKCGBDJFLICGBDJFIKCGBDHFLKCGBDHFLJHGBCJFDKCGBDHFLICGBDHFIKHGBCJFDIEJBCIDLKEJBCHDLKEIBCHDLKEJBCHDLIEJBCHDIKEGBCJDLKEGBCIDLKEGBCJDLIEGBCJDIKEGBCHDLKHGBCJDLEHGBCJDEKEGBCHDLIEGBCHDIKHGBCJDEICJBDEFLKCEBDIFLKCJBDEFLICJBDEFIKCEBDHFLKCJBDHFLECJBDHFEKCEBDHFLICEBDHFIKCJBDHFEICGBDEFLKCGBDJFLECGBDJFEKCGBDEFLICGBDEFIKCGBDJFEICGBDHFLECGBDHFEKHGBCJFDECGBDHFEIHJIFAGLKEJIAHGLKEJIFAHLKEJIFAGLKEGJFAHLKEGIFAHLKEGJFAHLIEGJFAHIKHJIDAGLKHJIDAFLKIGJDAFLKHGJDAFLKHGIDAFLKHGJDAFLIHGJDAFIKEJIDAHLKEJIDAGLKEGJDAHLKEGIDAHLKEGJDAHLIEGJDAHIKEJIDAFLKHJEDAFLKHEIDAFLKHJEDAFLIHJEDAFIKEGJDAFLKEGIDAFLKEGJDAFLIEGJDAFIKHGEDAFLKHGJDAFLEHGJDAFEKHGEDAFLIHGEDAFIKHGJDAFEIHJICAGLKHJICAFLKIGJCAFLKHGJCAFLKHGICAFLKHGJCAFLIHGJCAFIKEJICAHLKEJICAGLKEGJCAHLKEGICAHLKEGJCAHLIEGJCAHIKEJICAFLKHJECAFLKHEICAFLKHJECAFLIHJECAFIKEGJCAFLKEGICAFLKEGJCAFLIEGJCAFIKHGECAFLKHGJCAFLEHGJCAFEKHGECAFLIHGECAFIKHGJCAFEIHJICADLKIGJCADLKHGJCADLKHGICADLKHGJCADLIHGJCADIKCJIDAFLKHJFCADLKHFICADLKHJFCADLIHJFCADIKCGJDAFLKCGIDAFLKCGJDAFLICGJDAFIKHGFCADLKCGJDAFLHHGJCAFDKHGFCADLIHGFCADIKHGJCAFDIEJICADLKHJECADLKHEICADLKHJECADLIHJECADIKEGJCADLKEGICADLKEGJCADLIEGJCADIKHGECADLKHGJCADLEHGJCADEKHGECADLIHGECADIKHGJCADEICJEDAFLKCEIDAFLKCJEDAFLICJEDAFIKHEFCADLKHJFCADLEHJECAFDKHEFCADLIHEFCADIKHJECAFDICGEDAFLKCGJDAFLECGJDAFEKCGEDAFLICGEDAFIKCGJDAFEIHGFCADLEHGECAFDKHGJCAFDEHGECAFDIHJBAIGLKHJBAIFLKIJBFAGLKHJBFAGLKHGBAIFLKHJBFAGLIHJBFAGIKEJBAIHLKEJBAIGLKEJBAHGLKEGBAIHLKEJBAHGLIEJBAHGIKEJBAIFLKEJBFAHLKEIBFAHLKEJBFAHLIEJBFAHIKEJBFAGLKEGBAIFLKEJBFAGLIEJBFAGIKEGBFAHLKHJBFAGLEHJBFAGEKEGBFAHLIEGBFAHIKHJBFAGEIIJBDAHLKIJBDAGLKHJBDAGLKIGBDAHLKHJBDAGLIHJBDAGIKIJBDAFLKHJBDAFLKHIBDAFLKHJBDAFLIHJBDAFIKFJBDAGLKIGBDAFLKFJBDAGLIFJBDAGIKHGBDAFLKHGBDAFLJHGBDAFJKHGBDAFLIHGBDAFIKHGBDAFIJEJBAIDLKEJBDAHLKEIBDAHLKEJBDAHLIEJBDAHIKEJBDAGLKEGBAIDLKEJBDAGLIEJBDAGIKEGBDAHLKHJBDAGLEHJBDAGEKEGBDAHLIEGBDAHIKHJBDAGEIEJBDAFLKEIBDAFLKEJBDAFLIEJBDAFIKHEBDAFLKHJBDAFLEHJBDAFEKHEBDAFLIHEBDAFIKHJBDAFEIEGBDAFLKEGBDAFLJEGBDAFJKEGBDAFLIEGBDAFIKEGBDAFIJHGBDAFLEHGBDAFEKHGBDAFEJHGBDAFEIIJBCAHLKIJBCAGLKHJBCAGLKIGBCAHLKHJBCAGLIHJBCAGIKIJBCAFLKHJBCAFLKHIBCAFLKHJBCAFLIHJBCAFIKCJBFAGLKIGBCAFLKCJBFAGLICJBFAGIKHGBCAFLKHGBCAFLJHGBCAFJKHGBCAFLIHGBCAFIKHGBCAFIJEJBAICLKEJBCAHLKEIBCAHLKEJBCAHLIEJBCAHIKEJBCAGLKEGBAICLKEJBCAGLIEJBCAGIKEGBCAHLKHJBCAGLEHJBCAGEKEGBCAHLIEGBCAHIKHJBCAGEIEJBCAFLKEIBCAFLKEJBCAFLIEJBCAFIKHEBCAFLKHJBCAFLEHJBCAFEKHEBCAFLIHEBCAFIKHJBCAFEIEGBCAFLKEGBCAFLJEGBCAFJKEGBCAFLIEGBCAFIKEGBCAFIJHGBCAFLEHGBCAFEKHGBCAFEJHGBCAFEIIJBCADLKHJBCADLKHIBCADLKHJBCADLIHJBCADIKCJBDAGLKIGBCADLKCJBDAGLICJBDAGIKHGBCADLKHGBCADLJHGBCADJKHGBCADLIHGBCADIKHGBCADIJCJBDAFLKCIBDAFLKCJBDAFLICJBDAFIKHFBCADLKCJBDAFLHHJBCAFDKHFBCADLIHFBCADIKHJBCAFDICGBDAFLKCGBDAFLJCGBDAFJKCGBDAFLICGBDAFIKCGBDAFIJCGBDAFLHHGBCAFDKHGBCAFDJHGBCAFDIEJBCADLKEIBCADLKEJBCADLIEJBCADIKHEBCADLKHJBCADLEHJBCADEKHEBCADLIHEBCADIKHJBCADEIEGBCADLKEGBCADLJEGBCADJKEGBCADLIEGBCADIKEGBCADIJHGBCADLEHGBCADEKHGBCADEJHGBCADEICEBDAFLKCJBDAFLECJBDAFEKCEBDAFLICEBDAFIKCJBDAFEIHFBCADLEHEBCAFDKHJBCAFDEHEBCAFDICGBDAFLECGBDAFEKCGBDAFEJCGBDAFEIHGBCAFDE';
/* Knock-out ties. '2A' = runner-up of group A, '3' = a third-placed team, a number = winner of that match. */
const KO32 = ['2A 2B', '1E 3', '1F 2C', '1C 2F', '1I 3', '2E 2I', '1A 3', '1L 3', '1D 3', '1G 3', '2K 2L', '1H 2J', '1B 3', '1J 2H', '1K 3', '2D 2G'], KOT = { 89: [74, 77], 90: [73, 75], 91: [76, 78], 92: [79, 80], 93: [83, 84], 94: [81, 82], 95: [86, 88], 96: [85, 87], 97: [89, 90], 98: [93, 94], 99: [91, 92], 100: [95, 96], 101: [97, 98], 102: [99, 100], 104: [101, 102] };
const ROUNDS = [{ n: 'Group match 1', k: 'group1', d: 0 }, { n: 'Group match 2', k: 'group2', d: 7 }, { n: 'Group match 3', k: 'group3', d: 13 }, { n: 'Round of 32', k: 'r32', d: 17 }, { n: 'Round of 16', k: 'r16', d: 23 }, { n: 'Quarter-final', k: 'qf', d: 28 }, { n: 'Semi-final', k: 'semi', d: 33 }, { n: 'Final', k: 'natfinal', d: 38 }];
const NSTAT = ['ap', 'g', 'as', 'yc', 'rc', 'rt', 'cs', 'mn', 'sv'];
/* Ranks of a group. Level on points: matches between those teams decide (points, goal difference, goals), again among whoever is still level, then all matches, then conduct, then the world ranking. */
function rankGroup(codes, games, conductOf) {
  const line = (c, set) => { let p = 0, d = 0, g = 0; for (const m of games) { if (!m.s || (m.h !== c && m.a !== c) || (set && !(set.includes(m.h) && set.includes(m.a)))) continue; const [f, a] = m.h === c ? m.s : [m.s[1], m.s[0]]; p += f > a ? 3 : f === a ? 1 : 0; d += f - a; g += f; } return [p, d, g]; };
  const cmp = (a, b) => { for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return b[i] - a[i]; return 0; }, split = (l, key) => { const o = l.map((c) => [c, key(c)]).sort((x, y) => cmp(x[1], y[1])), r = []; for (const q of o) { const e = r[r.length - 1]; if (e && cmp(e[0][1], q[1]) === 0) e.push(q); else r.push([q]); } return r.map((g) => g.map((q) => q[0])); };
  const tied = (l) => { if (l.length < 2) return l; const parts = split(l, (c) => line(c, l)); if (parts.length > 1) return parts.flatMap(tied); return split(l, (c) => [...line(c).slice(1), conductOf(c), -rankOf(c)]).flat(); };
  return split(codes, (c) => line(c).slice(0, 1)).flatMap(tied);
}
const extend = (base, o) => Object.defineProperties(Object.create(base), Object.getOwnPropertyDescriptors(o));          // like a subclass, getters included
const Nat = extend(Car, {
  S: null, ppl: new Map(), slot: 9, BN: 15, cache: {}, nat: true, dirty: false, saved: true, tm: 0,
  /* ---- Saving ---- */
  peek() { const h = Vault.json('nath'); return h && Vault.get('nat') !== null ? h : null; },
  save() { const S = this.S; clearTimeout(this.tm); this.dirty = false; if (!S) return false; S.st = [...this.ppl.values()].filter((p) => p.st.ap || p.yel || p.sus || p.en < 0.999 || p.st.yc).map((p) => [p.id, r2(p.en), p.yel, p.sus, r2(p.fm), ...NSTAT.map((k) => r2(p.st[k]))]); const ok = Vault.set('nat', JSON.stringify(S)); delete S.st; Vault.set('nath', JSON.stringify({ club: S.club, boss: S.boss, ev: S.ev, stage: S.stage, at: Date.now(), txt: this.where() })); store.set('lastm', 'nat'); this.saved = ok; this.savedAt = Date.now(); if (Car.onsave) Car.onsave(); return ok; },
  valid: (S) => !!(S && S.v === 1 && S.nat && S.club && clubBy(S.club) && Array.isArray(S.groups) && S.squads),
  load() { this.flush(); const S = Vault.json('nat'); if (!this.valid(S)) return false; this.people(S.groups.flat().concat(S.club)); for (const a of S.st || []) { const p = this.ppl.get(a[0]); if (!p) continue; [p.en, p.yel, p.sus, p.fm] = a.slice(1, 5); NSTAT.forEach((k, i) => { p.st[k] = a[5 + i]; }); } delete S.st; this.S = S; for (const c in S.nums) for (const [id, n] of S.nums[c]) { const p = this.ppl.get(id); if (p) p.num = n; } this.fresh(); return true; },
  wipe() { clearTimeout(this.tm); this.dirty = false; this.S = null; Vault.del('nat'); Vault.del('nath'); const L = Live.peek(); if (L && L.car === 9) Live.clear(); },
  people(codes) { this.ppl = new Map(); for (const c of new Set(codes)) for (const q of nationOf(clubBy(c))) this.ppl.set(q.id, Object.assign({}, q, { at: q.at.slice(), en: 1, fm: 0, mo: 0.8, inj: 0, sus: 0, yel: 0, idle: 0, ct: 9, st: Object.fromEntries(NSTAT.map((k) => [k, 0])) })); },

  /* ---- Setting up ---- */
  start(o) {
    this.flush(); Vault.keep(); Live.clear(); const me = o.club; let field = NATL.clubs.slice(); if (!field.includes(me)) { const r = clubBy(me).reg, out = field.filter((c) => clubBy(c).reg === r && !(c in HOSTS)).sort((a, b) => clubBy(a).ovr - clubBy(b).ovr)[0]; field = field.filter((c) => c !== out).concat(me); this.swapped = out; } else this.swapped = null;
    this.people(field); const S = this.S = { v: 1, nat: true, club: me, boss: o.boss, diff: o.diff, mins: o.mins, stage: 'list', out: this.swapped, groups: [], R: [], ev: 0, squads: {}, nums: {}, xi: [], bn: [], form: clubBy(me).form, ment: 0, press: clubBy(me).press, auto: true, train: 0, news: [], tally: { p: 0, w: 0, d: 0, l: 0 }, alive: true, field, goal: null, sacked: null, over: null, offers: [], seen: {} };
    for (const c of field) { const L = nationOf(clubBy(c)).slice(0, 26).map((p) => this.p(p.id)); natNumbers(L); S.squads[c] = L.map((p) => p.id); } this.fresh(); const rk = 1 + field.filter((c) => clubBy(c).ovr > clubBy(me).ovr).length; S.goal = rk <= 3 ? { r: 7, t: 'Win the World Nations Cup' } : rk <= 7 ? { r: 6, t: 'Reach the semi-finals' } : rk <= 14 ? { r: 5, t: 'Reach the quarter-finals' } : rk <= 24 ? { r: 4, t: 'Reach the last sixteen' } : rk <= 36 ? { r: 3, t: 'Get out of the group' } : { r: 2, t: 'Win a match' }; this.keepNums(); return S;
  },
  keepNums() { const S = this.S; S.nums[S.club] = this.sq().map((p) => [p.id, p.num]); for (const c of S.field) if (!S.nums[c]) S.nums[c] = this.sq(c).map((p) => [p.id, p.num]); },
  /* The final list: 23 to 26 players, at least three of them goalkeepers. Returns what is wrong with it, or nothing. */
  checkList(ids) { const L = ids.map((i) => this.p(i)), gk = L.filter((p) => p.role === 'GK').length; return ids.length < 23 ? `Pick at least 23 players. You have ${ids.length}.` : ids.length > 26 ? `No more than 26 players. You have ${ids.length}.` : gk < 3 ? 'You need at least three goalkeepers.' : ''; },
  nameList(ids) { const S = this.S, e = this.checkList(ids); if (e) return e; S.squads[S.club] = ids.slice(); natNumbers(this.sq()); this.keepNums(); this.fresh(); this.autoPick(); S.stage = 'draw'; return ''; },
  /* Four pots by ranking with the hosts in the first. One team per region in a group, except Europe, which has sixteen teams and may have two. */
  draw() {
    const S = this.S, seeds = S.field.filter((c) => !(c in HOSTS)).sort((a, b) => rankOf(a) - rankOf(b)), hosts = S.field.filter((c) => c in HOSTS), pots = [[...hosts, ...seeds.splice(0, 12 - hosts.length)], seeds.splice(0, 12), seeds.splice(0, 12), seeds]; const reg = (c) => clubBy(c).reg;
    for (let tr = 0; tr < 4000; tr++) {
      const G = Array.from({ length: 12 }, () => []); for (const h of hosts) G[HOSTS[h]].push(h); let ok = true;
      for (let k = 0; k < 4 && ok; k++) { const pot = shuf(pots[k].filter((c) => !(k === 0 && c in HOSTS))); for (let g = 0; g < 12 && ok; g++) { if (G[g].length > k) continue; const fit = pot.filter((c) => { const n = G[g].filter((q) => reg(q) === reg(c)).length; return reg(c) === 0 ? n < 2 : n < 1; }); if (!fit.length) { ok = false; break; } fit.sort((a, b) => this.need(b, k) - this.need(a, k)); const top = this.need(fit[0], k), c = pick(fit.filter((q) => this.need(q, k) === top)); G[g].push(c); pot.splice(pot.indexOf(c), 1); } }
      if (ok && G.every((g) => g.some((c) => reg(c) === 0))) { S.groups = G; break; }
    }
    S.R = [[[0, 1], [2, 3]], [[0, 2], [3, 1]], [[3, 0], [1, 2]]].map((r) => S.groups.flatMap((g, i) => r.map(([a, b]) => ({ g: i, h: g[a], a: g[b] })))); S.stage = 'play'; S.ev = 0; this.autoPick(); const gi = this.groupOf(S.club), riv = S.groups[gi].filter((c) => c !== S.club).map((c) => clubBy(c).name); this.news('cup', `${this.club.name} are in Group ${GL[gi]}`, `You will play ${riv.slice(0, 2).join(', ')} and ${riv[2]}. The top two go through, and so do the eight best teams in third place.`);
    if (this.swapped) this.news('cup', 'A late invitation', `${this.club.name} take the place of ${clubBy(this.swapped).name} in the finals.`); return S.groups;
  },
  need: () => 0,
  groupOf(c) { return this.S.groups.findIndex((g) => g.includes(c)); },
  group(i) { const S = this.S; return S.R.slice(0, 3).flatMap((r) => r.filter((m) => m.g === i)); },

  /* ---- Tables ---- */
  row(c) { const o = { c, p: 0, w: 0, d: 0, l: 0, gf: 0, ga: 0, pts: 0, con: 0, f: '' }; for (const r of this.S.R.slice(0, 3)) for (const m of r) { if (!m.s || (m.h !== c && m.a !== c)) continue; const t = m.h === c ? 0 : 1, f = m.s[t], a = m.s[1 - t]; o.p++; o.gf += f; o.ga += a; o.con += m.con[t]; if (f > a) { o.w++; o.pts += 3; o.f += 'W'; } else if (f === a) { o.d++; o.pts++; o.f += 'D'; } else { o.l++; o.f += 'L'; } } return o; },
  ranked(i) { return rankGroup(this.S.groups[i], this.group(i), (c) => this.row(c).con); },
  thirds() { return GL.split('').map((_, i) => this.ranked(i)[2]).map((c) => this.row(c)).sort((a, b) => b.pts - a.pts || (b.gf - b.ga) - (a.gf - a.ga) || b.gf - a.gf || b.con - a.con || rankOf(a.c) - rankOf(b.c)); },
  place(c = this.S && this.S.club) { const S = this.S; if (!S || !S.groups.length) return 0; const i = this.groupOf(c); return i < 0 ? 0 : this.ranked(i).indexOf(c) + 1; },
  played() { return this.S.tally.p; },
  /* Is this place already safe, or already gone? Only used for wording, so a simple bound is enough. */
  build32() {
    const S = this.S, T = GL.split('').map((_, i) => this.ranked(i)), best = this.thirds().slice(0, 8).map((r) => GL[this.groupOf(r.c)]), key = best.slice().sort().join(''), all = []; for (let m = 0; m < 4096; m++) { let s = ''; for (let b = 0; b < 12; b++) if (m >> b & 1) s += GL[b]; if (s.length === 8) all.push(s); } all.sort().reverse(); const ix = all.indexOf(key), row = THIRDS.slice(ix * 8, ix * 8 + 8), vs = {}; 'ABDEGIKL'.split('').forEach((w, i) => { vs[w] = row[i]; }); S.thirds = best;
    const who = (s, o) => (s === '3' ? T[GL.indexOf(vs[o[1]])][2] : T[GL.indexOf(s[1])][+s[0] - 1]); S.R[3] = KO32.map((t, i) => { const [a, b] = t.split(' '); return { n: 73 + i, h: who(a), a: who(b, a) }; });
  },
  match(n) { for (const r of this.S.R.slice(3)) for (const m of r) if (m.n === n) return m; return null; },
  nextRound(e) {
    const S = this.S, W = (n) => this.match(n).w, L = (n) => { const m = this.match(n); return m.w === m.h ? m.a : m.h; }, mk = (a, b) => { const o = []; for (let n = a; n <= b; n++) o.push({ n, h: W(KOT[n][0]), a: W(KOT[n][1]) }); return o; };
    if (e === 2) this.build32(); else if (e === 3) S.R[4] = mk(89, 96); else if (e === 4) S.R[5] = mk(97, 100); else if (e === 5) S.R[6] = mk(101, 102); else if (e === 6) S.R[7] = [{ n: 103, h: L(101), a: L(102), third: true }, ...mk(104, 104)];
  },

  /* ---- Fixtures ---- */
  round() { return ROUNDS[min(this.S.ev, 7)]; },
  day() { const S = this.S; if (!S) return 0; const r = this.round(), gi = max(0, this.groupOf(S.club)); return r.d + (S.ev < 3 ? floor(gi / 2) : S.ev === 7 && S.R[7] && S.R[7][0] && (S.R[7][0].h === S.club || S.R[7][0].a === S.club) ? -1 : 0); },
  date(d = this.day()) { const t = new Date(Date.UTC(2026, 5, 11) + d * 864e5); return `${['Sun', 'Mon', 'Tue', 'Wed', 'Thu', 'Fri', 'Sat'][t.getUTCDay()]} ${t.getUTCDate()} ${['Jan', 'Feb', 'Mar', 'Apr', 'May', 'Jun', 'Jul'][t.getUTCMonth()]} 2026`; },
  yearName: () => '2026', get lg() { return NATL; }, get club() { return clubBy(this.S.club); }, conf: () => null, open: () => false,
  next() { const S = this.S; if (S.stage !== 'play') return null; const m = (S.R[S.ev] || []).find((q) => !q.s && (q.h === S.club || q.a === S.club)); return m ? { h: m.h, a: m.a, m, e: { k: S.ev < 3 ? 'G' : 'K', r: S.ev }, cup: S.ev > 2, name: m.third ? 'Play-off for third place' : this.round().n, neutral: true, K: null } : null; },
  title(g) { return S_TITLE(g); },
  /* ---- Playing a round ---- */
  sim1(m, ko) { return this.sim(m.h, m.a, { neutral: true, ko, et: ko }); },
  run(e, g, res) {
    const S = this.S, ev = S.ev, ko = ev > 2, out = []; for (const m of S.R[ev]) { if (m.s) continue; const my = !!(g && m === g.m), r = my ? res : S.pre && S.pre.h === m.h && S.pre.a === m.a ? S.pre.r : this.sim1(m, ko); m.s = r.s; if (r.p) m.p = r.p; if (r.et) m.et = 1; m.con = r.cards.map((l) => l.reduce((s, q) => s + (CONDUCT[q[2]] || (q[1] === 'red' ? -4 : -1)), 0)); if (ko) m.w = (r.p ? r.p[0] > r.p[1] : r.s[0] > r.s[1]) ? m.h : m.a; this.record(m, r, my, ko); out.push({ h: m.h, a: m.a, s: r.s, p: r.p, et: r.et, my, g: m.g }); } S.pre = null;
    this.after(ev, out); return out;
  },
  record(m, r, my, ko) {
    const S = this.S; [m.h, m.a].forEach((c, t) => {
      const f = r.s[t], a = r.s[1 - t], sh = r.L[t], full = r.et ? 120 : 90, inn = new Set([...sh.xi, ...sh.on]), cards = new Map(r.cards[t].map((q) => [q[0], q])), subs = sh.on.length, won = r.p ? r.p[t] > r.p[1 - t] : f > a, mine = c === S.club;
      for (const p of this.sq(c)) if (p.sus && !cards.has(p.id)) p.sus--;                   // a ban is served by missing this match
      for (const [k, l] of [['xi', sh.xi], ['on', sh.on]]) l.forEach((id, i) => { const p = this.p(id); if (!p) return; const gl = r.ev.filter((e) => e.t === t && e.by === id && !e.og).length, as = r.ev.filter((e) => e.t === t && e.as === id).length, back = WD[p.role] > 0.7, mn = r.min && r.min[id] !== undefined ? r.min[id] : k === 'on' ? 22 + (id * 7 + i * 5) % 16 : i > 0 && i <= subs ? 58 + (id * 3) % 18 : full, v = clamp(6.35 + (won ? 0.35 : f === a ? 0 : -0.35) + gl * 0.95 + as * 0.55 + (back ? (a === 0 ? 0.55 : a > 2 ? -0.45 : 0) : 0) + gauss() * 0.28 + (S.ev > 4 ? 0.1 : 0), 4, 10); p.st.ap++; p.st.g += gl; p.st.as += as; p.st.rt += v; p.st.mn += mn; if (a === 0 && back) p.st.cs++; p.fm = clamp(p.fm * 0.7 + (v - 6.6) * 0.8, -3, 3); p.en = r.fit && r.fit[id] !== undefined ? r.fit[id] : max(0.35, p.en - (k === 'xi' ? 0.31 - p.at[5] * 0.0012 : 0.1) * (r.et ? 1.3 : 1)); });
      for (const [id, k, dz] of r.cards[t]) { const p = this.p(id); if (!p) continue; let why = ''; if (k === 'red') { p.st.rc++; p.sus = 1 + (dz !== '2y' && chance(0.25) ? 1 : 0); p.yel = 0; why = 'A red card'; } else { p.st.yc++; p.yel++; if (p.yel >= 2) { p.yel = 0; p.sus = 1; why = 'A second booking of the tournament'; } } if (why && mine) { S.ban = (S.ban || []).concat(id); this.news('ban', `${p.last} is suspended`, `${why} means he misses the next match${p.sus > 1 ? ', and one more on top' : ''}.`); } }
    });
    if (my) { const t = m.h === S.club ? 0 : 1, f = r.s[t], a = r.s[1 - t], won = r.p ? r.p[t] > r.p[1 - t] : f > a; S.tally.p++; S.tally[won ? 'w' : f === a && !r.p ? 'd' : 'l']++; }
  },
  /* Between rounds: rest, cancelled bookings, the next draw, and what it all means for you. */
  after(ev, out) {
    const S = this.S, me = S.club, nm = (c) => clubBy(c).name; S.ev++; this.nextRound(ev); const rest = S.ev < 8 ? max(3, ROUNDS[S.ev].d - ROUNDS[ev].d - 1) : 5; for (const p of this.ppl.values()) p.en = min(1, p.en + rest * 0.082 * (p.age > 31 ? 0.88 : 1)); if (ev === 2 || ev === 5) for (const p of this.ppl.values()) p.yel = 0; this.fresh();
    if (ev === 2 || ev === 5) this.news('fit', 'Bookings wiped clean', `Single yellow cards are cancelled after ${ev === 2 ? 'the group stage' : 'the quarter-finals'}. Suspensions still stand.`);
    if (ev < 2) { const i = this.groupOf(me), l = this.ranked(i); this.news('cup', `Group ${GL[i]} after ${ev + 1} ${ev ? 'matches' : 'match'}`, l.map((c, k) => `${k + 1}. ${nm(c)} ${this.row(c).pts}`).join(', ')); }
    else if (ev === 2) { const i = this.groupOf(me), pos = this.ranked(i).indexOf(me) + 1; S.pos = pos; S.alive = S.R[3].some((m) => m.h === me || m.a === me); S.reach = S.alive ? 3 : 2; if (S.alive) { const m = S.R[3].find((q) => q.h === me || q.a === me); this.news('cup', pos < 3 ? `Through as ${pos === 1 ? 'group winners' : 'runners-up'}` : 'Through in third place', `Next: ${nm(m.h === me ? m.a : m.h)} in the round of 32. From here it is win or go home.`); } else this.news('cup', 'Out of the tournament', pos === 3 ? 'Third place, but eight other teams in third did better.' : 'You finish bottom of the group.'); }
    else if (S.alive && ev < 7) { const m = S.R[ev].find((q) => q.h === me || q.a === me), won = m.w === me; if (won) { S.reach = ev + 1; this.news('cup', `Through to the ${ev === 6 ? 'final' : ROUNDS[ev + 1].n.toLowerCase() + (ev < 6 && ROUNDS[ev + 1].n.endsWith('final') ? 's' : '')}`, S.ev < 8 ? `Next: ${(() => { const q = S.R[ev + 1].find((x) => !x.third && (x.h === me || x.a === me)); return nm(q.h === me ? q.a : q.h); })()}.` : ''); } else if (ev === 6) this.news('cup', 'A match for the bronze medal', 'The final is out of reach, but third place is still to play for.'); else { S.alive = false; this.news('cup', `Out in the ${ROUNDS[ev].n.toLowerCase()}`, `${nm(m.w)} go through.`); } }
    if (S.ev === 8) this.finishCup();
  },
  /* Run every remaining round without you. */
  runOut() { const S = this.S; let n = 0; while (S.stage === 'play' && S.ev < 8 && !this.next() && n++ < 9) this.run(); },

  /* ---- The end: medals and awards ---- */
  finishCup() {
    const S = this.S, F = this.match(104), T3 = this.match(103), lose = (m) => (m.w === m.h ? m.a : m.h), gold = F.w, silver = lose(F), bronze = T3.w, P0 = S.field.flatMap((c) => this.sq(c).map((p) => ({ p, c }))).filter((q) => q.p.st.ap), run = (c) => { let k = 2; for (let r = 3; r < 8; r++) if (S.R[r].some((m) => m.h === c || m.a === c)) k = r; return k + (c === gold ? 1 : 0); };
    const boot = P0.filter((q) => q.p.st.g).sort((a, b) => b.p.st.g - a.p.st.g || b.p.st.as - a.p.st.as || a.p.st.mn - b.p.st.mn).slice(0, 3), val = (q) => q.p.st.rt / q.p.st.ap + run(q.c) * 0.09 + q.p.st.g * 0.05 + q.p.st.as * 0.03, best = P0.filter((q) => q.p.st.ap >= 4).sort((a, b) => val(b) - val(a)), rt = (q) => q.p.st.rt / q.p.st.ap, deep = P0.filter((q) => q.p.role !== 'GK' && q.p.st.ap >= 5 && run(q.c) >= 5), ball3 = (deep.length > 2 ? deep : best).slice().sort((a, b) => rt(b) - rt(a)).slice(0, 3),          // the best average among those whose team went deep
       glove = P0.filter((q) => q.p.role === 'GK' && q.p.st.ap >= 3).sort((a, b) => b.p.st.cs * 1.2 + run(b.c) * 0.5 - (a.p.st.cs * 1.2 + run(a.c) * 0.5) || val(b) - val(a))[0], young = best.filter((q) => q.p.age <= 21)[0] || P0.filter((q) => q.p.age <= 21).sort((a, b) => val(b) - val(a))[0];
    /* Fair play: up to 10 points for cards, 10 for attacking play, 5 each for respect to opponents, referee, officials and crowd. Out of 40, averaged, times 1000. Only teams that left the group stage. */
    const fair = S.R[3].flatMap((m) => [m.h, m.a]).map((c) => { let s = 0, n = 0; for (const r of S.R) for (const m of r) { if (m.h !== c && m.a !== c) continue; const t = m.h === c ? 0 : 1, d = -m.con[t], h = (rankOf(c) * 7 + n * 3) % 2; s += (max(0, 10 - d) + clamp(4 + m.s[t] * 2, 1, 10) + (d > 4 ? 3 : 4) + (d > 3 ? 3 : 4 + (d === 0 ? h : 0)) + 4 + 4) / 40 * 1000; n++; } return [c, Math.round(s / n)]; }).sort((a, b) => b[1] - a[1] || rankOf(a[0]) - rankOf(b[0]))[0], id = (q) => (q ? [q.p.id, q.c, q.p.st.g, q.p.st.as, r2(q.p.st.rt / q.p.st.ap), q.p.st.cs] : null);
    S.over = { gold, silver, bronze, fourth: lose(T3), score: F.s, p: F.p, et: F.et, boot: boot.map(id), ball: ball3.map(id), glove: id(glove), young: id(young), fair, reach: S.alive && gold === S.club ? 8 : S.reach || 2, ok: S.goal.r === 2 ? S.tally.w > 0 : (gold === S.club ? 9 : S.reach || 2) >= (S.goal.r === 7 ? 9 : S.goal.r) }; S.stage = 'over'; this.news('cup', `${clubBy(gold).name} are champions of the world`, gold === S.club ? 'You have done it. The trophy is yours.' : `They beat ${clubBy(silver).name} in the final.`);
  },
  news(k, t, b) { this.S.news.unshift({ k, t, b }); if (this.S.news.length > 40) this.S.news.length = 40; },
  where() { const S = this.S; return S.stage === 'list' ? 'naming the squad' : S.stage === 'draw' ? 'waiting for the draw' : S.stage === 'over' ? (S.over.gold === S.club ? 'champions of the world' : 'tournament over') : S.alive ? this.round().n.toLowerCase() : 'knocked out'; },
});
const S_TITLE = (g) => (g.cup ? `World Nations Cup \u00b7 ${g.name}` : `World Nations Cup \u00b7 Group ${GL[g.m.g]}, match ${g.e.r + 1} of 3`);
/* Whose data the manager's screens and saved matches use: the club career or the national team. */
let Mg = Car;
/* ============================================================
   16. BROADCAST HUD & MENUS
   ============================================================ */
const $ = (id) => document.getElementById(id), esc = (s) => String(s).replace(/[<>&"]/g, (c) => ({ '<': '&lt;', '>': '&gt;', '&': '&amp;', '"': '&quot;' })[c]);
const text = (el, s) => { if (el.__t !== s) { el.__t = s; el.textContent = s; } };
const hudCol = (h) => (hexLum(h) < 0.16 ? '#5b677d' : h);
const PHASE = { attack: 'Building attack', counter: 'Counter-attack', highpress: 'High press', counterpress: 'Counter-press', midblock: 'Mid block', lowblock: 'Low block' };
const SEATC = ['#c8ff3a', '#35c8ff'];                          // the colour that follows each player around the pitch
const HUD = {
  bT: 0, rT: 0, pT: 0, hT: 0,
  setup() {
    const [H, A2] = M.teams, rs = document.documentElement.style; rs.setProperty('--hc', hudCol(H.kit.a)); rs.setProperty('--ac', hudCol(A2.kit.a)); $('cH').src = crestURL(H.club); $('cA').src = crestURL(A2.club); text($('nH'), tagOf(H.club)); text($('nA'), tagOf(A2.club)); $('add').hidden = true; $('gline').classList.remove('on'); $('banner').classList.remove('on'); this.score(); this.pso();
    const c = this.rb = document.createElement('canvas'); c.width = 420; c.height = 282; const g = c.getContext('2d'), k = this.rk = min(396 / P.L, 262 / P.W), X = (x) => 210 + x * k, Y = (z) => 141 + z * k; g.fillStyle = 'rgba(10,30,22,.62)'; g.fillRect(X(-P.L / 2) - 5, Y(-P.W / 2) - 5, P.L * k + 10, P.W * k + 10); g.strokeStyle = 'rgba(255,255,255,.5)'; g.lineWidth = 2; g.strokeRect(X(-P.L / 2), Y(-P.W / 2), P.L * k, P.W * k); g.beginPath(); g.moveTo(X(0), Y(-P.W / 2)); g.lineTo(X(0), Y(P.W / 2)); g.stroke(); g.beginPath(); g.arc(X(0), Y(0), P.circ * k, 0, TAU); g.stroke(); for (const s of [-1, 1]) { g.strokeRect(s > 0 ? X(P.L / 2 - P.box) : X(-P.L / 2), Y(-P.boxW / 2), P.box * k, P.boxW * k); g.strokeRect(s > 0 ? X(P.L / 2 - P.six) : X(-P.L / 2), Y(-P.sixW / 2), P.six * k, P.sixW * k); }
  },
  score() { text($('sc'), `${M.score[0]} - ${M.score[1]}`); },
  pso() {                                                    // shoot-out card: a row of dots per side
    const e = $('psoh'), S = M.pso; e.classList.toggle('on', !!S); if (!S) return; const n = max(5, S.k[0].length, S.k[1].length); e.innerHTML = '<h4>PENALTIES</h4>' + M.teams.map((T, t) => `<div style="--tc:var(--${t ? 'ac' : 'hc'})"><b>${esc(tagOf(T.club))}</b>${Array.from({ length: n }, (_, i) => `<i class="${S.k[t][i] === 1 ? 'y' : S.k[t][i] === 0 ? 'n' : ''}"></i>`).join('')}<u>${S.k[t].reduce((a, b) => a + b, 0)}</u></div>`).join('');
  },
  banner(t, sub = '', ms = 1700, card) { const b = $('banner'); b.innerHTML = (card ? `<span class="card" style="background:${card === 'red' ? '#ff2638' : '#ffd21f'}"></span>` : '') + esc(t) + (sub ? `<small>${esc(sub)}</small>` : ''); b.classList.add('on'); clearTimeout(this.bh); this.bh = setTimeout(() => b.classList.remove('on'), ms); },
  goal(g) { const e = $('gline'), T = M.teams[g.team]; e.style.setProperty('--gc', hudCol(T.kit.a)); e.querySelector('img').src = crestURL(T.club, 192); e.querySelector('h2').textContent = g.og ? 'OWN GOAL' : 'GOAL!'; e.querySelector('p').innerHTML = `<span>${g.min}'</span> ${g.by ? esc(`${g.by.info.first}. ${g.by.name}`) : ''}${g.og ? ' (o.g.)' : g.by && g.by.goals > 1 ? ` — ${g.by.goals === 2 ? 'second' : g.by.goals === 3 ? 'hat-trick' : g.by.goals + ' goals'}` : ''}${g.assist ? ` · assist ${esc(g.assist.name)}` : ''}${g.D > 20 ? ` · ${Math.round(g.D)} m` : ''}`; e.classList.add('on'); this.score(); },
  tech(t, sub, ms, wait) { const e = $('tech'); clearTimeout(this.th); setTimeout(() => { e.innerHTML = `<b>${esc(t)}</b><span>${esc(sub)}</span>`; e.classList.add('on'); this.th = setTimeout(() => e.classList.remove('on'), ms); }, wait); },
  sub(e) { this.banner(e.on.name.toUpperCase(), `On for ${e.off.name}, ${e.T.club.name}`, 2200); },
  hint(list, ms = 6000) { const h = $('hint'); if (!list) { h.classList.remove('on'); return; } h.innerHTML = list.map(([k, t]) => `<span>${k ? (k[0] === '<' ? k : `<kbd>${esc(k)}</kbd>`) : ''}${esc(t)}</span>`).join(''); h.classList.add('on'); clearTimeout(this.hh); if (ms) this.hh = setTimeout(() => h.classList.remove('on'), ms); },
  tch: (s) => IS_TOUCH && (s && s.dev !== 'any' ? s.dev === 'touch' : In.last !== 'pad'),
  labels(s = M.seats[0]) {                                   // button names for the device this player is holding
    const d = s ? s.dev : 'any'; if (HALF[d]) return HALF[d].show; const j = d === 'any' ? (In.last === 'pad' ? Pad.cur : null) : [...Pad.all.values()].find((k) => k.dev === d); if (j) { const A = (a) => Pad.act(a, j.kind); return { pass: A('pass'), shoot: A('shoot'), lob: A('lob'), through: A('through'), m1: j.glyph(5), m2: j.glyph(4), run: j.glyph(7) }; }
    return In.scheme === 'arrows' ? { pass: 'S', shoot: 'D', lob: 'A', through: 'W', m1: 'E', m2: 'Q', run: 'Shift' } : { pass: 'J', shoot: 'K', lob: 'U', through: 'L', m1: 'E', m2: 'Q', run: 'Shift' };
  },
  skip() { $('skip').innerHTML = this.tch() ? 'Tap to skip' : In.last === 'pad' ? `${Pad.glyph(0)}Skip` : '<kbd>Space</kbd>Skip'; },
  tick(dt) {
    const s = max(0, M.clock), base = HALF_LIM[M.half] * 60, shown = s > base ? base + (M.added ? s - base : 0) : s, mm = floor(shown / 60), ss = floor(shown % 60); text($('clk'), `${mm < 10 ? '0' : ''}${mm}:${ss < 10 ? '0' : ''}${ss}`); const ad = $('add'), showA = M.added > 0 && !['half', 'full', 'et', 'et2'].includes(M.state); if (ad.hidden === showA) ad.hidden = !showA; if (showA) text(ad, `+${M.added}`);
    this.pT -= dt; if (this.pT <= 0) { this.pT = 0.12; this.plates(); } this.rT -= dt; if (this.rT <= 0) { this.rT = Gfx.Q.tier > 0 ? 0.045 : 0.09; this.radar(); }
    if (IS_TOUCH) { const ts = seatBy('touch'), at = !!ts && (M.state === 'set' ? !!(M.sp && M.sp.T.id === ts.team) : userAttacks(ts)); if (this.at !== at) { this.at = at; document.body.classList.toggle('atk', at); const l = at ? ['PASS', 'SHOOT', 'LOB', 'THRU'] : ['CONTAIN', 'TACKLE', 'SLIDE', 'KEEPER']; ['bA', 'bB', 'bX', 'bY'].forEach((i, n) => text($(i), l[n])); } }
  },
  plates() {
    const S = M.seats, who = (t) => { const s = S.find((q) => q.team === t); return s ? s.active : ball.owner && ball.owner.team === t ? ball.owner : M.teams[t].best; }, co = S.length > 1 && S[0].team === S[1].team, two = [co ? S[0].active : who(0), co ? S[1].active : who(1)];
    two.forEach((p, i) => {
      if (!p) return; const e = $(i ? 'pr' : 'pl'), s = seatOf(p), tag = S.length > 1 && s ? `<b class="ptag s${s.i}">P${s.i + 1}</b>` : '', nm = `${p.info.first}. ${p.name}`, n = e.children[0], k = p.id + nm + tag; if (n.__k !== k) { n.__k = k; n.innerHTML = i ? `${tag}${esc(nm)}<i>${p.num}</i>` : `<i>${p.num}</i>${esc(nm)}${tag}`; e.style.setProperty('--tc', p.team ? 'var(--ac)' : 'var(--hc)'); }
      text(e.children[1].children[0], `${p.role}${p.cards ? ' \u00b7 booked' : ''}`); text(e.children[1].children[1], PHASE[p.T.phase] || ''); e.children[2].firstChild.style.transform = `scaleX(${p.stam.toFixed(2)})`;
    });
    const ts = IS_TOUCH && seatBy('touch'), me = ts && ts.active; if (me) { const t = $('tname'); text(t.firstChild, `${me.num} ${me.name}`); t.lastChild.style.transform = `scaleX(${me.stam.toFixed(2)})`; }
  },
  radar() {
    const c = $('radar'), g = c.getContext('2d'), k = this.rk, X = (x) => 210 + x * k, Y = (z) => 141 + z * k; g.clearRect(0, 0, 420, 282); g.drawImage(this.rb, 0, 0); const cols = M.teams.map((t) => t.kit.a); if (hexDist(cols[0], cols[1]) < 110) cols[1] = '#ffffff';
    for (const p of M.players) { if (p.out || p.gone) continue; const q = seatOf(p), a = q !== null; g.beginPath(); g.arc(X(p.x), Y(p.z), a ? 8.5 : 6.5, 0, TAU); g.fillStyle = p.gk ? p.T.club.gk : cols[p.team]; g.fill(); g.lineWidth = a ? 4 : 1.6; g.strokeStyle = a ? SEATC[q.i] : 'rgba(0,0,0,.65)'; g.stroke(); } g.beginPath(); g.arc(X(ball.x), Y(ball.z), 5, 0, TAU); g.fillStyle = '#fff'; g.fill(); g.lineWidth = 2; g.strokeStyle = '#000'; g.stroke();
  },
  stats(title) {
    const [H, A2] = M.teams, a = H.st, b = A2.st, t = a.poss + b.poss || 1, pc = (x) => (x.pass ? Math.round(100 * x.passOk / x.pass) : 0), rows = [['Possession %', Math.round(100 * a.poss / t), 100 - Math.round(100 * a.poss / t)], ['Shots', a.shots, b.shots], ['On target', a.target, b.target], ['Pass accuracy %', pc(a), pc(b)], ['Tackles won', a.tack, b.tack], ['Saves', a.saves, b.saves], ['Corners', a.corners, b.corners], ['Fouls', a.fouls, b.fouls], ['Offsides', a.offs, b.offs]]; text($('sttl'), title); $('shH').src = crestURL(H.club); $('shA').src = crestURL(A2.club); text($('snH'), H.club.name); text($('snA'), A2.club.name); text($('ssc'), `${M.score[0]} - ${M.score[1]}`); { const S = M.pso, q = S && S.k.map((l) => l.reduce((x, y) => x + y, 0)); text($('spen'), S ? `${M.teams[S.win].club.name} win ${max(...q)}-${min(...q)} on penalties` : ''); } const gl = (i) => M.goals.filter((g) => g.team === i).map((g) => `${esc(g.by ? g.by.name : '')} ${g.min}'${g.og ? ' (og)' : ''}`).join('<br>'); $('scl').children[0].innerHTML = gl(0); $('scl').children[1].innerHTML = gl(1);
    $('stt').innerHTML = rows.map(([n, x, y]) => { const s = x + y, a1 = s ? x / s + 0.02 : 0.5, b1 = s ? y / s + 0.02 : 0.5; return `<div><b>${x}</b><i>${n}</i><b>${y}</b></div><div class="b"${s ? '' : ' style="opacity:.35"'}><u style="flex:${a1} 1 0;background:var(--hc)"></u><u style="flex:${b1} 1 0;background:var(--ac)"></u></div>`; }).join('');
  },
};
/* ============================================================
   16b. MENUS: home, match setup, choose sides, team sheet, settings
   ============================================================ */
/* Stepper rows shared by every sheet. */
function steppers(el, rows) {
  el.innerHTML = ''; for (const r of rows) { const d = document.createElement('div'); d.className = 'row nav'; d.tabIndex = 0; const opts = typeof r.opts === 'function' ? r.opts() : r.opts; d.innerHTML = `<span>${esc(r.label)}</span><div class="st"><button tabindex="-1" aria-label="Previous">‹</button><b></b><button tabindex="-1" aria-label="Next">›</button></div>`; const [p, b, n] = d.lastChild.children, i = () => max(0, opts.findIndex((o) => o[0] === r.get())), show = () => { b.textContent = opts[i()][1]; }, go2 = (s) => { r.set(opts[(i() + s + opts.length) % opts.length][0]); show(); Snd.ui(520); saveCfg(); if (Game.st === 'hub') Mg.later(); }; p.onclick = () => go2(-1); n.onclick = () => go2(1); stepNav(d, go2); show(); el.append(d); }
}
/* Anything you can focus and change with left and right. */
function stepNav(e, step) { e.classList.add('nav'); e.tabIndex = 0; e.step = step; e.onkeydown = (q) => { if (q.code === 'ArrowLeft') step(-1); else if (q.code === 'ArrowRight' || q.code === 'Enter') step(1); }; return e; }
const bind = (k, label, opts, after) => ({ label, opts, get: () => CFG[k], set: (v) => { CFG[k] = v; if (after) after(v); } }), YN = [[true, 'On'], [false, 'Off']], names = (o) => Object.keys(o).map((k) => [k, k]);
const LENGTHS = [3, 4, 5, 6, 8, 10].map((v) => [v, `${v} minutes`]), MENT = [[-2, 'Park the bus'], [-1, 'Cautious'], [0, 'Balanced'], [1, 'Attacking'], [2, 'All-out attack']], PRESS = [[0.15, 'Drop off'], [0.4, 'Normal'], [0.65, 'High press'], [0.95, 'Relentless']];
const near = (l, v) => l.reduce((a, b) => (abs(b[0] - v) < abs(a[0] - v) ? b : a))[0];
const Menu = {
  backs: { menu: () => Menu.home(), sides: () => Menu.show('menu'), sett: () => $('bBack').click(), pause: () => Game.resume(), team: () => $('bTeamOk').click() },
  starts: { menu: 'bGo', sides: 'bSideGo', pause: 'bRes', stats: 'bNext', sett: 'bBack', team: 'bTeamOk' },
  show(id) { if (id && !['home', 'sett'].includes(id)) Game.warm(); for (const s of document.querySelectorAll('.scr')) s.classList.toggle('on', s.id === id); this.cur = id; const f = id && $(id).querySelector('.first, .btn.go'); if (f && (!IS_TOUCH || In.last === 'pad')) f.focus({ preventScroll: true }); else if (document.activeElement) document.activeElement.blur(); this.prompts(); },
  focus(e, quiet) { if (!e) return; e.focus({ preventScroll: true }); e.scrollIntoView({ block: 'nearest', inline: 'nearest' }); if (!quiet) Snd.ui(420); },
  /* Move the focus to the nearest item in a direction, whatever the layout. Left and right change a value when the item holds one. */
  nav(i) {
    const s = document.querySelector('.scr.on'); if (!s) return; const f = document.activeElement, side = i > 13, d = i === 13 || i === 15 ? 1 : -1; if (this.cur === 'sett' && this.tab === 'k' && !side) { $('sopts').scrollBy({ top: d * 90, behavior: 'smooth' }); return; }
    const l = [...s.querySelectorAll('.nav')].filter((e) => !e.disabled && e.offsetParent !== null); if (!l.includes(f)) { this.focus(s.querySelector('.first') || s.querySelector('.btn.go') || l[0]); return; } if (side && f.step) { f.step(d); return; }
    const a = f.getBoundingClientRect(), ax = (a.left + a.right) / 2, ay = (a.top + a.bottom) / 2; let b = null, bs = 1e9; for (const e of l) { if (e === f) continue; const r = e.getBoundingClientRect(), gap = side ? (d > 0 ? r.left - a.right : a.left - r.right) : d > 0 ? r.top - a.bottom : a.top - r.bottom, cx = (r.left + r.right) / 2, cy = (r.top + r.bottom) / 2; if (gap < -4 || (side ? (cx - ax) * d : (cy - ay) * d) <= 1) continue; const over = side ? max(0, max(a.top, r.top) - min(a.bottom, r.bottom)) : max(0, max(a.left, r.left) - min(a.right, r.right)), off = side ? abs(cy - ay) : abs(cx - ax), v = max(0, gap) + over * 3 + off * 0.12; if (v < bs) { bs = v; b = e; } } if (b) this.focus(b);
  },
  ok() { const f = document.activeElement, s = document.querySelector('.scr.on'); if (!s) return; if (f && s.contains(f)) { if (f.step) f.step(1); else f.click(); } else this.focus(s.querySelector('.first') || s.querySelector('.btn.go')); },
  back() { const f = this.backs[this.cur]; if (f) { Snd.ui(380); f(); } }, alt() { const f = document.activeElement; if (f && f.alt) f.alt(); },
  start() { const b = this.starts[this.cur]; if (b) $(b).click(); },
  flips: { sett: (d) => { const t = ['g', 'a', 'k']; Menu.settings(t[(t.indexOf(Menu.tab) + d + 3) % 3]); }, menu: (d) => Menu.focus($(d < 0 ? 'clH' : 'clA'), true) },
  flip(d) { const f = this.flips[this.cur]; if (f) { f(d); Snd.ui(560); } },
  tips: { home: '', menu: () => `<span>${Pad.glyph(4)}${Pad.glyph(5)}Clubs</span><span>${Pad.glyph(9)}Continue</span>`, sett: () => `<span>${Pad.glyph(4)}${Pad.glyph(5)}Tabs</span>`, sides: () => `<span>${Pad.glyph(9)}Kick off</span>` },
  prompts() { const pad = In.last === 'pad', id = this.cur, t = this.tips[id]; for (const e of document.querySelectorAll('.pads')) e.innerHTML = pad ? `<span>${Pad.glyph(0)}Select</span>${id !== 'home' && this.backs[id] ? `<span>${Pad.glyph(1)}Back</span>` : ''}${t ? t() : ''}` : ''; if ($('skip').firstChild) HUD.skip(); },

  /* ---- Home: whatever you left unfinished comes first ---- */
  home() {
    const L = Live.peek(), n = Car.last(), h = n ? Car.peek(n) : null, q = Nat.peek(), b = $('bCont'), t = $('bLive'), k = $('bNat'), nat = store.get('lastm', '') === 'nat'; b.hidden = !h; t.hidden = !L; k.hidden = !q || q.stage === 'over'; if (h) b.innerHTML = `${crest(h.club, 96)}<span><b>CONTINUE CAREER</b><small>${esc(clubBy(h.club).name)}, season ${h.yr}${h.pos ? `, ${ordinal(h.pos)}` : ''}</small></span>`; if (!k.hidden) k.innerHTML = `${crest(q.club, 96)}<span><b>CONTINUE NATIONS CUP</b><small>${esc(clubBy(q.club).name)}, ${esc(q.txt)}</small></span>`; if (L) t.innerHTML = `<i>\u25b6</i><span><b>RESUME MATCH</b><small>${esc(Live.text(L))}</small></span>`;
    const l = [L && t, ...(nat ? [k.hidden ? null : k, h && b] : [h && b, k.hidden ? null : k])].filter(Boolean); l.forEach((e, i) => { e.style.order = i; e.classList.toggle('sec', i > 0); }); $('conts').hidden = !l.length; for (const e of $('home').querySelectorAll('.first')) e.classList.remove('first'); (l[0] || $('hCar')).classList.add('first'); this.show('home');
  },

  /* ---- Match setup ---- */
  two: false,
  setup(two) { this.two = two; if (two && CFG.side < 0) CFG.side = 0; this.main(); this.show('menu'); },
  main() {
    const F = CFG.mode === 7 ? FORMATIONS7 : FORMATIONS, k = Object.keys(F), w = CFG.side < 0; if (!F[CFG.formH]) CFG.formH = k[0]; if (!F[CFG.formA]) CFG.formA = k[1]; const me = CFG.side === 1 ? 'formA' : 'formH', op = CFG.side === 1 ? 'formH' : 'formA', vs = this.two || w;
    text($('mttl'), this.two ? 'TWO PLAYERS' : 'QUICK MATCH'); text($('bGo'), this.two ? 'CHOOSE SIDES' : 'KICK OFF');
    steppers($('mopts'), [...(this.two ? [] : [bind('side', 'You play as', [[0, 'Home side'], [1, 'Away side'], [-1, 'Watch CPU v CPU']], () => this.main())]), bind('mode', 'Match type', [[11, '11 v 11'], [7, '7 v 7 fast pitch']], () => this.main()), bind('ends', 'If it is a draw', [['draw', 'It stays a draw'], ['et', 'Extra time, then penalties'], ['pens', 'Straight to penalties']]), bind('diff', this.two ? 'Computer level' : 'Difficulty', DIFFS.map((d, i) => [i, d.name])), bind('mins', 'Match length', LENGTHS), bind(vs ? 'formH' : me, vs ? 'Home formation' : 'Your formation', names(F)), bind(vs ? 'formA' : op, vs ? 'Away formation' : 'Rival formation', names(F)), bind('cam', 'Camera', CAMS.map((c, i) => [i, c])), bind('rain', 'Weather', [[false, 'Clear, damp turf'], [true, 'Rain']])]);
    for (const [id, key, i] of [['clH', 'home', 0], ['clA', 'away', 1]]) this.club(id, key, i); text($('mfoot'), `Graphics: ${CFG.quality === 'auto' ? `auto, ${TIER[HW_TIER]}` : CFG.quality}`);
  },
  /* A club card: league on top, club below. Every club in every league is available. */
  club(id, key, i) {
    const had = document.activeElement, inL = had && had.id === id + 'l', e = $(id), c = CLUBS[CFG[key]], who = this.two ? (i ? 'AWAY' : 'HOME') : CFG.side === i ? 'YOU' : 'CPU', kt = i ? awayKit(CLUBS[CFG.home], c) : c.home, L = leagueOf(c.code), pool = [...L.clubs, ...L.reserve];
    e.style.setProperty('--c', hudCol(kt.a)); e.innerHTML = `<div class="who ${who === 'CPU' ? 'cpu' : ''}">${who}</div><div class="lg" id="${id}l"><button class="ar" tabindex="-1" aria-label="Previous league">‹</button><b>${esc(L.short)}</b><button class="ar" tabindex="-1" aria-label="Next league">›</button></div><div class="cw"><button class="ar" tabindex="-1" aria-label="Previous club">‹</button><img alt="" src="${crestURL(c, 192)}"><button class="ar" tabindex="-1" aria-label="Next club">›</button></div><h3>${esc(c.name)}</h3><div class="kits"><s style="background:${kt.a}"></s><s style="background:${kt.b}"></s><s style="background:${kt.sh}"></s></div><p>Rating ${c.ovr} · ${c.press > 0.55 ? 'High press' : c.press < 0.35 ? 'Deep block' : 'Balanced'}</p><div class="bar"><b style="width:${clamp((c.ovr - 66) * 4.8, 4, 100)}%"></b></div>`;
    const set = (code) => { CFG[key] = CLUBS.indexOf(clubBy(code)); if (CFG.mode === 11) CFG[key === 'home' ? 'formH' : 'formA'] = CLUBS[CFG[key]].form; Snd.ui(600); saveCfg(); this.main(); };
    const go2 = (s) => { let n = pool.indexOf(c.code); do n = (n + s + pool.length) % pool.length; while (CLUBS.indexOf(clubBy(pool[n])) === CFG[key === 'home' ? 'away' : 'home']); set(pool[n]); };
    const lgo = (s) => { const g = MGROUPS[(MGROUPS.indexOf(L) + s + MGROUPS.length) % MGROUPS.length], o = CFG[key === 'home' ? 'away' : 'home']; set(g.clubs.find((q) => CLUBS.indexOf(clubBy(q)) !== o)); };
    const b = e.querySelectorAll('.ar'); b[0].onclick = (q) => { q.stopPropagation(); lgo(-1); }; b[1].onclick = (q) => { q.stopPropagation(); lgo(1); }; b[2].onclick = () => go2(-1); b[3].onclick = () => go2(1); stepNav(e, go2); const lg = $(id + 'l'); stepNav(lg, lgo); const kd = lg.onkeydown; lg.onkeydown = (q) => { q.stopPropagation(); if (/ArrowLeft|ArrowRight|Enter/.test(q.code)) kd(q); else if (/ArrowUp|ArrowDown/.test(q.code)) Menu.nav(q.code === 'ArrowUp' ? 12 : 13); }; if (inL) lg.focus({ preventScroll: true });
  },
  pause() {
    const F = M.mode === 7 ? FORMATIONS7 : FORMATIONS, S = M.seats, vs = S.length > 1 && S[0].team !== S[1].team, mine = mgrTeam(), form = (T, l) => ({ label: l, opts: names(F), get: () => T.form, set: (v) => Game.formation(T, v) }), ment = (T, l) => ({ label: l, opts: MENT, get: () => T.ment, set: (v) => { T.ment = v; T.tT = 0; } });
    steppers($('popts'), [...(vs ? [form(M.teams[0], 'Home formation'), form(M.teams[1], 'Away formation')] : [form(mine, 'Formation'), ment(mine, 'Approach'), { label: 'Pressing', opts: PRESS, get: () => near(PRESS, mine.press), set: (v) => { mine.press = v; } }]), ...(vs || M.comp ? [] : [{ label: 'Difficulty', opts: DIFFS.map((d, i) => [i, d.name]), get: () => M.diff, set: (v) => { M.diff = CFG.diff = v; } }]), bind('cam', 'Camera', CAMS.map((c, i) => [i, c]), () => { Cam.cut = true; })]);
    $('bRst').hidden = !!M.comp; text($('bQuit'), M.comp ? 'FORFEIT 0-3' : 'QUIT MATCH');
  },
  keys() {                                                   // the sheet names the buttons on the pad you are actually holding
    const G = (i) => Pad.glyph(i), A = (a) => Pad.act(a), K = (...k) => k.map((q) => `<kbd>${q}</kbd>`).join(' '), R = (rows) => rows.map(([t, k, p]) => `<div><span>${t}</span><b>${k || ''}</b><em>${p}</em></div>`).join('');
    const touch = `<h4>TOUCH</h4>${[['Move', 'Left stick'], ['Shoot or tackle', 'Red button'], ['Curl a shot', 'Slide SHOOT sideways'], ['Chip a shot', 'Slide SHOOT up'], ['Switch player', 'SWAP'], ['Send a team-mate', 'Hold PRESS']].map(([a, b]) => `<div><span>${a}</span><b></b><em>${b}</em></div>`).join('')}`;
    return `<div class="keys">${IS_TOUCH ? touch : ''}<h4>WITH THE BALL<i>Keyboard</i><i>${esc(PADS[Pad.kind].n.replace(' controller', ''))} pad${Pad.on ? ', connected' : ''}</i></h4>${R([['Move', `${K('W', 'A', 'S', 'D')} or arrows`, 'Left stick'], ['Sprint', K('Shift'), G(7)], ['Close control', K('C'), G(6)], ['Pass, hold for power', K('S', 'J'), A('pass')], ['Through ball', K('W', 'L'), A('through')], ['Lob or cross', K('A', 'U'), A('lob')], ['Shoot, hold for power', K('D', 'K'), A('shoot')], ['Curl modifier', K('E'), G(5)], ['Chip modifier', K('Q'), G(4)], ['Feint past a defender', '', 'Flick right stick']])}<h4>WITHOUT THE BALL<i>Keyboard</i><i>Pad</i></h4>${R([['Contain (hold), tap to tackle', K('S', 'J'), A('pass')], ['Standing tackle', K('D', 'K'), A('shoot')], ['Slide tackle', K('A', 'U'), A('lob')], ['Rush keeper (hold)', K('W', 'L'), A('through')], ['Switch player', K('Q'), `${G(4)} or right stick`], ['Second man press (hold)', K('E'), G(5)], ['Change camera', K('V'), G(8)], ['Pause', K('Esc'), G(9)], ['Skip replay', K('Space'), G(0)]])}<h4>TWO ON ONE KEYBOARD<i>Left half</i><i>Right half</i></h4>${R([['Move', K('W', 'A', 'S', 'D'), K('\u2191', '\u2190', '\u2193', '\u2192')], ['Sprint / close control', `${K('Left Shift')} ${K('C')}`, `${K('Right Shift')} ${K('/')}`], ['Pass', K('G'), K('K')], ['Shoot', K('H'), K('L')], ['Lob or cross', K('T'), K('I')], ['Through ball', K('Y'), K('O')], ['Curl or press', K('E'), K('P')], ['Chip or switch', K('Q'), K('U')]])}<p>Steer with the arrows and WASD becomes pass, through, lob and shoot. Steer with WASD and J K L U do that job. The game detects which one you use. Plug in or pair a controller at any time and press a button to wake it.</p></div>`;
  },
  settings(tab = 'g', from) {
    if (from) this.from = from; this.tab = tab; for (const b of document.querySelectorAll('#sett .tabs button')) b.classList.toggle('on', b.dataset.t === tab); const o = $('sopts'); text($('settT'), tab === 'k' ? 'CONTROLS' : 'SETTINGS'); text($('ginfo'), tab === 'g' ? `${HW.gpu.replace(/^ANGLE \(|\)$/g, '').split(',').slice(0, 2).pop().trim().slice(0, 60)} · detected: ${TIER[HW_TIER]}` : '');
    if (tab === 'g') steppers(o, [bind('quality', 'Quality', [['auto', `Auto (${TIER[HW_TIER]})`], ...TIER.map((t) => [t, t[0].toUpperCase() + t.slice(1)])], () => { this.dirty = true; Gfx.scale = 1; }), bind('fps', 'Frame rate', [['auto', 'Auto (match screen)'], [60, '60 FPS'], [120, 'Up to 120 FPS'], [30, '30 FPS, saves battery']], () => { DRS.cap = 0; }), bind('drs', 'Dynamic resolution', YN, (v) => { if (!v) { Gfx.scale = 1; resizeGfx(); } }), bind('shadows', 'Soft shadows', YN), bind('bloom', 'Floodlight bloom', YN), bind('mblur', 'Motion blur', YN), bind('dof', 'Background blur', [[0, 'Off'], [1, 'Light'], [2, 'Strong']]), bind('beams', 'Volumetric light', YN), bind('crowd', 'Crowd', YN), bind('scenes', 'Cutscenes', YN), bind('parts', 'Turf particles', YN), bind('showFps', 'FPS counter', YN)]);
    else if (tab === 'a') steppers(o, [bind('vol', 'Volume', [0, 0.2, 0.4, 0.6, 0.8, 1].map((v) => [v, `${v * 100}%`]), () => Snd.volume()), bind('mute', 'Mute', YN, () => Snd.volume()), bind('music', 'Music in menus', YN), bind('mvol', 'Music volume', [0.2, 0.4, 0.6, 0.8, 1].map((v) => [v, `${v * 100}%`])), ...(Music.el ? [{ label: 'Song', opts: Music.L.map((n, i) => [i, Music.title(n)]), get: () => Music.i, set: (i) => Music.play(i) }] : []), bind('crv', 'Crowd volume', [[0.4, '40%'], [0.7, '70%'], [1, '100%'], [1.4, '140%']], () => Snd.volume()), bind('comm', 'Commentary', YN, (v) => { Snd.volume(); if (v) Com.load(); else Com.hush(); }), bind('cvol', 'Commentary volume', [[0.5, '50%'], [0.75, '75%'], [1, '100%'], [1.3, '130%']], () => Snd.volume()), bind('capt', 'Commentary captions', YN), bind('keys', 'Keyboard layout', [['auto', 'Auto detect'], ['arrows', 'Arrows + WASD'], ['wasd', 'WASD + JKLU']], (v) => { if (v !== 'auto') In.scheme = v; }), bind('pad', 'Controller layout', [['fifa', 'FIFA style'], ['pes', 'PES style']], () => this.prompts()), bind('vib', 'Vibration', YN)]);
    else o.innerHTML = this.keys(); this.show('sett');
  },
};
/* The side whose dugout you are in: your own team, or the one you are managing from the touchline. */
const mgrTeam = () => M.teams[M.seats.length ? M.seats[0].team : M.mgr || 0];

/* ---- Choose sides: every device is a row, and each player pushes his own towards home or away ---- */
const Sides = {
  pos: {}, done: null,
  devs() { const l = [...Pad.all.values()].map((j) => ({ dev: j.dev, name: j.name.replace(' controller', ''), sub: `Controller ${j.i + 1}`, ic: 'pad', kind: j.kind })); if (IS_TOUCH) l.push({ dev: 'touch', name: 'Touch', sub: 'This screen', ic: 'touch' }); if (l.length) l.push({ dev: 'kb', name: 'Keyboard', sub: 'Usual keys', ic: 'kb' }); if (!l.length || (l.length === 2 && !Pad.all.size)) return l.filter((d) => d.dev !== 'kb').concat([{ dev: 'kbL', name: 'Keyboard, left', sub: 'W A S D to move, G H T Y to play', ic: 'kb' }, { dev: 'kbR', name: 'Keyboard, right', sub: 'Arrows to move, K L I O to play', ic: 'kb' }]); return l; },
  open(back, done) { this.back = back; this.done = done; const D = this.devs(); this.pos = {}; const first = D.slice(0, 2); if (first[0]) this.pos[first[0].dev] = -1; if (first[1]) this.pos[first[1].dev] = 1; Menu.backs.sides = back; this.draw(); Menu.show('sides'); },
  move(dev, d) { const p = this.pos[dev] || 0, n = clamp(p + d, -1, 1); if (n && !p && this.seated().length >= 2) { toast('Two players at most. Move someone to the middle first.'); return; } if (n === p) return; this.pos[dev] = n; Snd.ui(n ? 640 : 460); this.draw(); },
  key(code) { const h = { KeyA: ['kbL', -1], KeyD: ['kbL', 1], ArrowLeft: ['kbR', -1], ArrowRight: ['kbR', 1] }[code]; if (!h) return false; const D = this.devs(), dev = D.some((d) => d.dev === h[0]) ? h[0] : D.some((d) => d.dev === 'kb') ? 'kb' : null; if (dev) this.move(dev, h[1]); return !!dev; },
  seated() { return this.devs().filter((d) => this.pos[d.dev]); },
  draw() {
    const D = this.devs(), H = M.next2 ? M.next2[0] : CLUBS[CFG.home], A = M.next2 ? M.next2[1] : CLUBS[CFG.away]; for (const k of Object.keys(this.pos)) if (!D.some((d) => d.dev === k)) delete this.pos[k];
    $('sideH').innerHTML = `<img alt="" src="${crestURL(H, 192)}"><b>${esc(H.name)}</b><small>HOME</small>`; $('sideA').innerHTML = `<img alt="" src="${crestURL(A, 192)}"><b>${esc(A.name)}</b><small>AWAY</small>`; const S = this.seated();
    $('sdevs').innerHTML = D.map((d) => { const p = this.pos[d.dev] || 0, n = S.findIndex((q) => q.dev === d.dev); return `<div class="sd p${p}" data-dev="${d.dev}"><button tabindex="-1" data-d="-1" aria-label="Towards home">‹</button><div class="chip${n >= 0 ? ' s' + n : ''}">${ICON[d.ic]}<span><b>${n >= 0 ? `P${n + 1} · ` : ''}${esc(d.name)}</b><small>${esc(d.sub)}</small></span></div><button tabindex="-1" data-d="1" aria-label="Towards away">›</button></div>`; }).join('');
    for (const e of $('sdevs').children) for (const b of e.querySelectorAll('button')) b.onclick = () => this.move(e.dataset.dev, +b.dataset.d);
    const sm = S.length > 1 && this.pos[S[0].dev] === this.pos[S[1].dev]; text($('sidemsg'), S.length === 2 ? (sm ? 'Same team: you play together against the computer.' : 'Head to head.') : S.length === 1 ? `Only one player so far. ${Pad.all.size + (IS_TOUCH ? 1 : 0) < 2 ? 'Connect another controller, or bring in the keyboard.' : ''}` : 'Push left or right to pick a side.'); $('bSideGo').disabled = !S.length; Menu.prompts();
  },
  go() { const S = this.seated(); if (!S.length) return; const seats = S.map((d) => ({ team: this.pos[d.dev] < 0 ? 0 : 1, dev: S.length === 1 ? 'any' : d.dev })); this.done(seats); },
};
const ICON = {
  pad: '<svg viewBox="0 0 48 32" fill="none" stroke="currentColor" stroke-width="2.4"><path d="M13 5h22c7 0 10 9 10 17 0 6-5 7-8 3l-4-5H15l-4 5c-3 4-8 3-8-3C3 14 6 5 13 5z"/><path d="M12 12v6M9 15h6"/><circle cx="33" cy="13" r="1.4" fill="currentColor"/><circle cx="37" cy="16" r="1.4" fill="currentColor"/></svg>',
  kb: '<svg viewBox="0 0 48 32" fill="none" stroke="currentColor" stroke-width="2.4"><rect x="3" y="6" width="42" height="20" rx="3"/><path d="M9 12h2M16 12h2M23 12h2M30 12h2M37 12h2M9 17h2M16 17h2M23 17h2M30 17h2M37 17h2M14 22h20"/></svg>',
  touch: '<svg viewBox="0 0 48 32" fill="none" stroke="currentColor" stroke-width="2.4"><rect x="6" y="4" width="36" height="24" rx="3"/><circle cx="16" cy="16" r="4"/><circle cx="33" cy="16" r="4" fill="currentColor"/></svg>',
};

/* ---- Team sheet during a match: substitutions, positions and tactics ---- */
const Team = {
  T: null, sel: null,
  open(T) { this.T = T || mgrTeam(); this.sel = null; this.draw(); Menu.show('team'); },
  bar: (v) => `<i class="en"><u style="width:${Math.round(v * 100)}%;background:${v > 0.66 ? '#7fe04a' : v > 0.5 ? '#ffd23f' : '#ff6257'}"></u></i>`,
  rate: (p) => (p.src ? Math.round(rateIn(p.src, p.slot ? p.slot[0] : p.role)) : Math.round((p.pace + p.pass + p.drib + p.phys) / 4)),
  draw() {
    const T = this.T, vs = M.seats.length > 1 && M.seats[0].team !== M.seats[1].team, left = subLeft(T), stops = winLeft(T), brk = atBreak(), F = M.mode === 7 ? FORMATIONS7 : FORMATIONS; $('tteams').innerHTML = vs ? M.teams.map((q) => `<button class="nav${q === T ? ' on' : ''}" data-t="${q.id}">${esc(q.club.name)}</button>`).join('') : ''; for (const b of $('tteams').children) b.onclick = () => this.open(M.teams[+b.dataset.t]);
    text($('tmttl'), vs ? 'TEAM SHEET' : T.club.name.toUpperCase()); text($('tmsub'), this.sel ? (this.sel.on ? `Who comes on for ${this.sel.p.name}? Or pick a team-mate to swap positions.` : `Who makes way for ${this.sel.b.last}?`) : left > 0 && (brk || stops > 0) ? `${left} substitution${left > 1 ? 's' : ''} left${brk ? '. Changes at the break do not use up a stoppage.' : `, in ${stops} more stoppage${stops > 1 ? 's' : ''}. Changing two at once saves one.`}` : left > 0 ? 'All three stoppages are used, so no more changes until a break. You can still swap positions.' : 'No substitutions left. You can still swap positions.');
    steppers($('ttac'), [{ label: 'Formation', opts: names(F), get: () => T.form, set: (v) => { Game.formation(T, v); this.draw(); } }, { label: 'Approach', opts: MENT, get: () => T.ment, set: (v) => { T.ment = v; T.tT = 0; } }, { label: 'Pressing', opts: PRESS, get: () => near(PRESS, T.press), set: (v) => { T.press = v; } }]);
    const row = (o, on) => { const p = on ? o : null, I = on ? o.info : o, q = T.subQ.find((k) => k.out === o || k.inn === o), s = this.sel && (this.sel.p === o || this.sel.b === o); return `<button class="pl nav${s ? ' sel' : ''}${q ? ' q' : ''}${on && (p.out || p.sent) ? ' gone' : ''}"><b class="ro r-${on ? p.role : I.role}">${on ? p.role : I.role}</b><span>${I.num} ${esc(I.last)}${on && p.cards ? '<em class="yc"></em>' : ''}</span><small>${q ? (on ? 'off next' : 'on next') : ''}</small>${this.bar(on ? p.fit : I.fit === undefined ? 1 : I.fit)}<u class="rt">${this.rate(I)}</u></button>`; };
    $('txi').innerHTML = T.players.map((p) => row(p, true)).join(''); $('tbn').innerHTML = T.bench.length ? T.bench.map((b) => row(b, false)).join('') : '<p>Nobody left on the bench.</p>'; [...$('txi').children].forEach((e, i) => { e.onclick = () => this.pick({ on: true, p: T.players[i], i }); }); if (T.bench.length) [...$('tbn').children].forEach((e, i) => { e.onclick = () => this.pick({ on: false, b: T.bench[i], i }); });
  },
  pick(k) {
    const T = this.T, brk = atBreak(), s = this.sel, at = [k.on ? 'txi' : 'tbn', k.i], o = k.on ? k.p : k.b, qd = T.subQ.findIndex((q) => q.out === o || q.inn === o); if (k.on && (o.out || o.sent)) return; if (qd >= 0) { T.subQ.splice(qd, 1); this.sel = null; toast('Change cancelled'); } else if (!s || s.on === k.on && !k.on || (s.p || s.b) === o) this.sel = s && (s.p || s.b) === o ? null : k;
    else if (s.on && k.on) { const a = s.p, b = k.p; if ((a.gk || b.gk)) toast('The goalkeeper stays in goal'); else { [a.slot, b.slot] = [b.slot, a.slot]; [a.role, b.role] = [b.role, a.role]; [T.players[s.i], T.players[k.i]] = [b, a]; T.players.forEach((p, i) => { p.i = i; }); T.tT = 0; Game.reshirt(); toast(`${a.name} and ${b.name} swap positions`); } this.sel = null; }
    else { const out = s.on ? s.p : k.p, inn = s.on ? k.b : s.b; if (out.gk !== (inn.role === 'GK')) toast(out.gk ? 'Only a goalkeeper can replace the goalkeeper' : `${inn.last} is a goalkeeper`); else if (queueSub(T, out, inn)) toast(brk || M.state === 'set' ? `${inn.last} is coming on` : `${inn.last} comes on at the next stoppage`); else toast(subLeft(T) ? 'All three stoppages are used' : 'No substitutions left'); this.sel = null; }
    Snd.ui(600); this.draw(); if (!IS_TOUCH || In.last === 'pad') { const e = $(at[0]).children[min(at[1], $(at[0]).children.length - 1)]; if (e) e.focus({ preventScroll: true }); }
  },
};

/* ============================================================
   16c. CAREER SCREENS: save slots, new career, the manager's hub, player cards and match day
   ============================================================ */
const plural = (n, w) => `${n} ${w}${n === 1 ? '' : 's'}`, dots = (f) => [...f].map((c) => `<i class="f${c}">${c}</i>`).join('');
const crest = (code, s = 96) => `<img alt="" src="${crestURL(clubBy(code), s)}">`;
const Career = {
  hint: 'Pick two players to swap them. Press i for contracts and transfers.',
  tab: 'home', sub: {}, sel: null, f: { role: '', lg: '', age: 0, min: 0, max: 0, sort: 'r' },
  busy: false,
  /* ---- Save slots ---- */
  open() { this.use(); this.slots(); Menu.show('car'); }, use() { Mg = Car; UI = Career; }, backNew() { this.open(); },
  slots() {
    $('cslots').innerHTML = [1, 2, 3].map((n) => { const s = Car.peek(n); if (!s) return `<div class="slot"><button class="nav sb new" data-n="${n}"><b>+</b><h3>New career</h3><p>Slot ${n} is empty</p></button><div class="sl2"><button class="nav del" data-u="${n}">Load a backup file</button></div></div>`; const L = LEAGUES.find((l) => l.id === s.lg); return `<div class="slot"><button class="nav sb" data-n="${n}">${crest(s.club, 192)}<h3>${esc(clubBy(s.club).name)}</h3><p>${esc(s.boss)} \u00b7 season ${s.yr}</p><p>${esc(L.short)}${s.pos ? `, ${ordinal(s.pos)}` : ''}${s.cups ? ` \u00b7 ${plural(s.cups, 'trophy').replace('trophys', 'trophies')}` : ''}</p><p class="when">Saved ${this.ago(s.at)}</p></button><div class="sl2"><button class="nav del" data-b="${n}">Back up to a file</button><button class="nav del" data-d="${n}">Delete</button></div></div>`; }).join('');
    for (const b of $('cslots').querySelectorAll('[data-n]')) b.onclick = () => { const n = +b.dataset.n; Snd.start(); if (Car.peek(n)) { if (Car.load(n)) this.hub('home'); else toast('This save could not be opened'); } else this.create(n); };
    for (const b of $('cslots').querySelectorAll('[data-b]')) b.onclick = () => this.download(+b.dataset.b); for (const b of $('cslots').querySelectorAll('[data-u]')) b.onclick = () => { this.up = +b.dataset.u; $('cfile').value = ''; $('cfile').click(); };
    for (const b of $('cslots').querySelectorAll('[data-d]')) b.onclick = () => { if (b.dataset.sure) { Car.wipe(+b.dataset.d); this.slots(); Menu.focus($('cslots').querySelector('.nav'), true); } else { b.dataset.sure = 1; b.textContent = 'Press again to delete'; setTimeout(() => { if (b.isConnected) { delete b.dataset.sure; b.textContent = 'Delete'; } }, 2600); } };
  },
  ago(t) { const m = (Date.now() - t) / 6e4; return m < 2 ? 'just now' : m < 60 ? `${floor(m)} minutes ago` : m < 1440 ? plural(floor(m / 60), 'hour') + ' ago' : plural(floor(m / 1440), 'day') + ' ago'; },
  download(n) { Car.flush(); const f = Car.backup(n); if (!f) return; const u = URL.createObjectURL(new Blob([f.text], { type: 'application/json' })), a = document.createElement('a'); a.href = u; a.download = f.name; document.body.append(a); a.click(); a.remove(); setTimeout(() => URL.revokeObjectURL(u), 4000); toast('Backup file saved to your downloads'); },
  async upload(file) { if (!file) return; const e = Car.bring(this.up, await file.text()); if (e) { toast(e); return; } toast('Career restored'); this.last = null; this.hub('home'); },
  /* A quiet line in the header that tells you your progress is safe. */
  mark() { const e = $('hsv'); if (!e) return; e.className = Car.saved ? '' : 'wr'; text(e, Car.dirty ? 'Saving\u2026' : Car.saved ? '\u2713 Saved' : 'Not saved. This browser is blocking storage, so use Back up in Office.'); },

  /* ---- New career ---- */
  create(slot) { this.nw = { slot, lg: 'ALB', club: 'AUR', boss: store.get('boss', ''), short: false, diff: CFG.diff, mins: CFG.mins }; $('cnname').value = this.nw.boss; this.drawNew(); Menu.show('cnew'); },
  drawNew() {
    const o = this.nw, L = LEAGUES.find((l) => l.id === o.lg), had = document.activeElement && document.activeElement.dataset.k; if (!L.clubs.includes(o.club)) o.club = L.clubs[0]; text($('cnew').querySelector('h2'), 'NEW CAREER'); text($('bBegin'), 'START CAREER'); $('cnl').innerHTML = LEAGUES.map((l) => `<button class="nav${l === L ? ' on' : ''}" data-k="lg${l.id}">${esc(l.name)}</button>`).join(''); [...$('cnl').children].forEach((b, i) => { b.onclick = () => { o.lg = LEAGUES[i].id; this.drawNew(); Snd.ui(560); }; }); text($('cnabout'), L.about);
    const by = L.clubs.slice().sort((a, b) => clubBy(b).ovr - clubBy(a).ovr), c = clubBy(o.club), rk = by.indexOf(o.club) + 1, n = by.length; $('cngrid').innerHTML = by.map((k) => `<button class="nav cg${k === o.club ? ' on' : ''}" data-k="${k}">${crest(k)}<span>${esc(clubBy(k).name)}</span><u>${clubBy(k).ovr}</u></button>`).join(''); for (const b of $('cngrid').children) b.onclick = () => { o.club = b.dataset.k; this.drawNew(); Snd.ui(600); };
    const job = L.conf ? (rk <= 3 ? 'Expected to win it all' : rk <= 9 ? 'Expected in the play-offs' : 'A rebuilding job') : rk <= 2 ? 'Expected to win the league' : rk <= 6 ? 'Chasing the top four' : rk <= 13 ? 'Comfortably mid-table' : 'A fight to stay up', K = c.home;
    $('cninfo').innerHTML = `<div class="ci" style="--c:${hudCol(K.a)}">${crest(o.club, 192)}<div><h3>${esc(c.name)}</h3><p>Rating ${c.ovr} \u00b7 ${ordinal(rk)} strongest of ${n}</p><p>Transfer budget ${money(Car.baseBudget(o.club), L.cur)}</p><p class="lime">${job}</p></div></div>`;
    const rounds = L.conf ? [22, 15] : [38, 19]; steppers($('cnopts'), [{ label: 'Season length', opts: [[false, `Full, ${rounds[0]} rounds`], [true, `Short, ${rounds[1]} rounds`]], get: () => o.short, set: (v) => { o.short = v; } }, { label: 'Difficulty', opts: DIFFS.map((d, i) => [i, d.name]), get: () => o.diff, set: (v) => { o.diff = v; } }, { label: 'Match length', opts: LENGTHS, get: () => o.mins, set: (v) => { o.mins = v; } }]); if (had) { const e = $('cnew').querySelector(`[data-k="${had}"]`); if (e) e.focus({ preventScroll: true }); }
  },
  begin() { const o = this.nw; { const L = Live.peek(); if (L && L.car === o.slot) Live.clear(); } o.boss = ($('cnname').value || '').trim().slice(0, 18) || 'The Boss'; store.set('boss', o.boss); Car.start(o); Car.save(); this.hub('home'); },

  /* ---- The hub ---- */
  TABS: [['home', 'Home'], ['squad', 'Squad'], ['market', 'Transfers'], ['league', 'League'], ['cups', 'Cups'], ['office', 'Office']],
  hub(tab, keep) { if (tab) this.tab = tab; if (Game.st !== 'hub') Game.set('hub'); if (!keep) this.sel = null; this.draw(); if (Menu.cur !== 'hub') Menu.show('hub'); else if (!keep) { const f = $('hbody').querySelector('.first') || $('htabs').querySelector('.on'); if (f && (!IS_TOUCH || In.last === 'pad')) f.focus({ preventScroll: true }); } },
  /* Redraw in place and put the focus back where it was. */
  re() { Mg.later(); this.mark(); const f = document.activeElement, k = f && f.dataset && f.dataset.k, box = $('hbody').querySelector('.scl'), y = box ? box.scrollTop : 0; this.draw(); const b2 = $('hbody').querySelector('.scl'); if (b2) b2.scrollTop = y; const e = k && document.querySelector(`#hub [data-k="${k}"]`); if (e) e.focus({ preventScroll: true }); },
  draw() {
    const S = Mg.S; if (S.sacked || S.over) { if (this.tab !== 'home' && S.sacked) this.tab = 'home'; } const c = Mg.club, open = S.offers.length; $('hcr').src = crestURL(c, 192); text($('hcl'), c.name); this.mark(); text($('hbs'), `${S.boss} \u00b7 ${Mg.lg.short} ${Mg.yearName()}`); const g = S.over || S.sacked ? null : (this.nextG = Mg.next());
    $('hst').innerHTML = `<span><small>Date</small><b>${Mg.date().slice(4)}</b></span><span><small>To spend</small><b>${Mg.m(S.bank[S.club])}</b></span><span><small>League</small><b>${S.tab[S.club] && Mg.played() ? ordinal(Mg.place()) : '\u2013'}</b></span><span class="cf"><small>Board</small><i class="en"><u style="width:${S.conf}%;background:${S.conf > 55 ? '#7fe04a' : S.conf > 28 ? '#ffd23f' : '#ff6257'}"></u></i></span>`;
    $('htabs').innerHTML = this.TABS.map(([k, n]) => `<button class="nav${k === this.tab ? ' on' : ''}" data-k="t${k}">${n}${k === 'market' && open ? `<em>${open}</em>` : ''}</button>`).join(''); [...$('htabs').children].forEach((b, i) => { b.onclick = () => { Snd.ui(560); this.hub(this.TABS[i][0]); }; });
    $('hbody').className = 'hb ' + this.tab; $('hbody').innerHTML = ''; if (S.sacked) this.sackedView(); else if (S.over && this.tab === 'home') this.review(); else this[this.tab](S, g); $('hub').style.setProperty('--c', hudCol(c.home.a));
  },
  html(s) { $('hbody').innerHTML = s; }, on(sel, f) { for (const e of $('hbody').querySelectorAll(sel)) e.onclick = () => { Snd.ui(600); f(e.dataset, e); }; },

  /* Home: next match, latest results, news */
  comp(g) { const lg = Mg.lg; return g.cup ? `${g.K.name} \u00b7 ${g.name}` : `${lg.short} \u00b7 matchday ${Mg.S.cal[Mg.S.ev].r + 1} of ${Mg.S.fx.length}`; },
  home(S, g) {
    if (!g) { this.review(); return; } const me = g.h === S.club ? 0 : 1, opp = me ? g.h : g.a, side = (code) => { const t = S.tab[code], p = Mg.strength(code).o; return `<div class="nm">${crest(code, 192)}<h3>${esc(clubBy(code).name)}</h3><p>${t && t.p ? `${ordinal(Mg.place(code))}, ${plural(t.pts, 'point')}` : 'Season opener'}</p><p class="fm">${t ? dots(t.f) : ''}</p><p class="rtg">${Math.round(p)}</p></div>`; };
    const st = Mg.sq(opp).filter(Mg.avail).sort((a, b) => ovr(b) + b.fm - ovr(a) - a.fm)[0], out = Mg.sq().filter((p) => !Mg.avail(p)), tired = S.xi.map((i) => Mg.p(i)).filter((p) => p.en < 0.75), fixed = Mg.fixXI(), near = Mg.table(Mg.conf() ? Mg.conf().clubs : null), pos = near.indexOf(S.club), from = clamp(pos - 3, 0, max(0, near.length - 7)), last = this.last;
    this.html(`<section class="nx"><div class="cmp">${esc(this.comp(g))}<small>${Mg.date()} \u00b7 ${g.neutral ? 'Neutral ground' : me ? 'Away' : 'At home'}</small></div><div class="vs2">${side(g.h)}<b>v</b>${side(g.a)}</div>
      <ul class="nt"><li>One to watch: <b>${esc(st.first)}. ${esc(st.last)}</b>, ${ROLEN[st.role].toLowerCase()}, ${ovr(st)}</li>${out.length ? `<li class="wr">Missing: ${esc(out.map((p) => p.last).join(', '))}</li>` : ''}${tired.length ? `<li class="wr">Tired: ${esc(tired.map((p) => p.last).join(', '))}</li>` : ''}${fixed.length ? `<li>Your side was changed: ${esc(fixed.map(([a, b]) => `${b} for ${a}`).join(', '))}</li>` : ''}</ul>
      <div class="go3"><button class="btn go nav first" data-k="play">PLAY MATCH</button><button class="btn nav" data-k="watch">MANAGE</button><button class="btn nav" data-k="two">TWO PLAYERS</button><button class="btn nav" data-k="sim">SIMULATE</button></div><p class="hint2">Play it yourself, manage from the touchline while your team plays, or get the result now.</p></section>
      <section class="mid2"><h4>${Mg.conf() ? esc(Mg.conf().name) : 'Table'}</h4><div class="tb">${near.slice(from, from + 7).map((k, i) => this.trow(k, from + i + 1)).join('')}</div>${last ? `<h4>${esc(last.t)}</h4><div class="rs">${last.l.slice(0, 10).map((r) => this.rrow(r)).join('')}</div>` : ''}</section>
      <section class="nw"><h4>News</h4><div class="scl">${S.news.slice(0, 14).map((n) => this.nrow(n)).join('')}</div></section>`); this.on('[data-k=play]', () => this.play('play')); this.on('[data-k=watch]', () => this.play('watch')); this.on('[data-k=sim]', () => this.play('sim')); this.on('[data-k=two]', () => { M.next2 = [clubBy(g.h), clubBy(g.a)]; Sides.open(() => this.hub('home'), (s) => this.play('play', s)); const D = Sides.devs(); if (D[0]) Sides.pos[D[0].dev] = me ? 1 : -1; if (D[1]) Sides.pos[D[1].dev] = me ? 1 : -1; Sides.draw(); });
  },
  trow(k, i) { const t = Mg.S.tab[k], z = this.zone(i); return `<div class="tr${k === Mg.S.club ? ' me' : ''}${z ? ' z' + z : ''}"><b>${i}</b>${crest(k)}<span>${esc(clubBy(k).name)}</span><i>${t.p}</i><i>${t.gf - t.ga > 0 ? '+' : ''}${t.gf - t.ga}</i><u>${t.pts}</u></div>`; },
  zone(i) { const l = Mg.lg, n = l.conf ? 8 : Mg.teams().length; return l.conf ? (i <= l.through ? 'u' : '') : i <= 5 ? 'u' : i > n - l.down ? 'd' : ''; },
  rrow(r) { const me = r.h === Mg.S.club || r.a === Mg.S.club; return `<div class="rr${me ? ' me' : ''}"><span>${esc(clubBy(r.h).name)}</span><b>${r.s ? `${r.s[0]} - ${r.s[1]}` : 'v'}${r.p ? `<small>${r.p[0]}-${r.p[1]} pens</small>` : r.et ? '<small>after extra time</small>' : ''}</b><span>${esc(clubBy(r.a).name)}</span></div>`; },
  nrow(n) { return `<div class="ne k-${n.k}"><b>${esc(n.t)}</b><p>${esc(n.b)}</p></div>`; },

  /* Squad: the side on a pitch, everyone else beside it */
  squad(S) {
    Mg.fixXI(); const F = FORMATIONS[S.form], K = Mg.club.home, L = Mg.sq().sort((a, b) => ROLES.indexOf(a.role) - ROLES.indexOf(b.role) || ovr(b) - ovr(a)), sel = this.sel, inX = new Map(S.xi.map((id, i) => [id, i])), inB = new Set(S.bn);
    const dep = F.map((s) => (s.length > 1 ? s[1] : -0.35)), lines = []; for (const d of [...dep].sort((a, b) => a - b)) { const l = lines[lines.length - 1]; if (l && d - l[l.length - 1] < 0.11) l.push(d); else lines.push([d]); } const lineY = (d) => { const k = lines.findIndex((l) => l.includes(d)), l = lines[k]; return 86.5 - k * (75.5 / (lines.length - 1)) - (l.length > 1 && l[l.length - 1] > l[0] ? (d - l[0]) / (l[l.length - 1] - l[0]) * 2.4 : 0); };
    const man = (id, i) => { const p = Mg.p(id), s = F[i], x = s.length > 1 ? 50 + s[2] * 43 : 50, y = lineY(dep[i]), q = Math.round(rateIn(p, s[0])); return `<button class="nav mn${sel === id ? ' sel' : ''}${Mg.avail(p) ? '' : ' na'}" data-k="p${id}" data-id="${id}" style="left:${x}%;top:max(${y}%,var(--mt,4.5rem))">${Face.img(p, S.club)}<b class="${p.role === s[0] ? '' : 'oop'}">${s[0]}</b><u>${q}</u><span>${esc(p.last)}</span>${Team.bar(p.en)}</button>`; };
    const row = (p) => `<div class="pr${inX.has(p.id) ? ' x' : inB.has(p.id) ? ' b' : ''}${sel === p.id ? ' sel' : ''}"><button class="nav pb" data-k="p${p.id}" data-id="${p.id}"><b class="ro r-${p.role}">${p.role}</b><span>${p.num} ${esc(p.last)}</span>${this.flags(p)}<i>${p.age}</i>${Team.bar(p.en)}<u>${ovr(p)}</u></button><button class="nav inf" data-k="i${p.id}" data-inf="${p.id}" aria-label="About ${esc(p.last)}">i</button></div>`;
    this.html(`<section class="pch"><div class="grass${lines.length > 4 ? ' five' : ''}" style="--k:${K.a}"><s></s>${S.xi.map(man).join('')}</div></section><section class="sql"><div class="opts" id="stac"></div><p class="hint2">${sel ? `Now pick who ${esc(Mg.p(sel).last)} swaps with.` : this.hint} <em class="lg1">In the team</em> <em class="lg2">On the bench</em></p><div class="scl">${L.map(row).join('')}</div></section>`);
    steppers($('stac'), [{ label: 'Formation', opts: names(FORMATIONS), get: () => S.form, set: (v) => { S.form = v; const { xi } = bestXI(S.xi.map((i) => Mg.p(i)), FORMATIONS[v], Mg.score); S.xi = xi.map((p) => p.id); if (S.auto) Mg.autoPick(); this.later(); } }, { label: 'Approach', opts: MENT, get: () => S.ment, set: (v) => { S.ment = v; } }, { label: 'Pressing', opts: PRESS, get: () => near(PRESS, S.press), set: (v) => { S.press = v; } }, ...(Mg === Car ? [{ label: 'Training focus', opts: TRAIN.map((t, i) => [i, t]), get: () => S.train, set: (v) => { S.train = v; } }] : []), { label: 'Team selection', opts: [[true, 'Assistant picks'], [false, 'I pick the team']], get: () => S.auto, set: (v) => { S.auto = v; if (v) Mg.autoPick(); this.later(); } }]);
    [...$('stac').children].forEach((e, i) => { e.dataset.k = 'st' + i; }); this.on('[data-id]', (d) => this.swap(+d.id)); this.on('[data-inf]', (d) => this.sheet(+d.inf)); for (const e of $('hbody').querySelectorAll('[data-id]')) e.alt = () => this.sheet(+e.dataset.id);
  },
  later() { setTimeout(() => { if (Menu.cur === 'hub') this.re(); }, 0); },
  flags(p) { return `${p.inj ? `<em class="inj" title="Injured">${p.inj}d</em>` : ''}${p.sus ? '<em class="ban" title="Suspended"></em>' : ''}${p.fm > 1.1 ? '<em class="up" title="In form">\u25b2</em>' : p.fm < -1.1 ? '<em class="dn" title="Out of form">\u25bc</em>' : ''}${p.mo < 0.32 ? '<em class="sad" title="Unhappy">!</em>' : ''}`; },
  swap(id) {
    const S = Mg.S, a = this.sel; if (!a) { this.sel = id; this.re(); return; } this.sel = null; if (a === id) { this.re(); return; } const ia = S.xi.indexOf(a), ib = S.xi.indexOf(id), P1 = Mg.p(a), P2 = Mg.p(id), F = FORMATIONS[S.form], gkOk = (p, i) => (p.role === 'GK') === (F[i][0] === 'GK'); if (ia < 0 && ib < 0) { const x = S.bn.indexOf(a), y = S.bn.indexOf(id); if (x >= 0 && y < 0) S.bn[x] = id; else if (y >= 0 && x < 0) S.bn[y] = a; this.re(); return; }
    if ((ib < 0 && !Mg.avail(P2)) || (ia < 0 && !Mg.avail(P1))) { toast(`${(ib < 0 ? P2 : P1).last} is not available`); this.re(); return; } if ((ia >= 0 && !gkOk(P2, ia)) || (ib >= 0 && !gkOk(P1, ib))) { toast('Goalkeepers only swap with goalkeepers'); this.re(); return; }
    if (ia >= 0) S.xi[ia] = id; if (ib >= 0) S.xi[ib] = a; const bench = (o, n) => { const k = S.bn.indexOf(n); if (k >= 0) S.bn[k] = o; }; if (ib < 0) bench(a, id); if (ia < 0) bench(id, a); S.auto = false; this.re();
  },

  /* Transfers */
  market(S) {
    const v = this.sub.market || 'search', n = S.offers.length; const head = `<div class="tabs sm"><button class="nav${v === 'search' ? ' on' : ''}" data-k="mse" data-v="search">Find players</button><button class="nav${v === 'offers' ? ' on' : ''}" data-k="mof" data-v="offers">Offers for your players${n ? ` (${n})` : ''}</button><small>${Mg.windowText()}</small></div>`;
    if (v === 'offers') this.html(`<section class="full">${head}<div class="scl of">${n ? S.offers.map((o, i) => { const p = Mg.p(o.id); return `<div class="ofr"><div class="fc">${Face.img(p, S.club)}</div><div><b>${esc(p.first)}. ${esc(p.last)}</b><p>${p.role}, ${p.age}, rated ${ovr(p)} \u00b7 worth ${Mg.m(worth(p))}</p></div><div>${crest(o.from)}<p>${esc(clubBy(o.from).name)}</p></div><strong>${Mg.m(o.amt)}</strong><div class="b3"><button class="btn nav" data-k="oa${i}" data-a="${i}">ACCEPT</button><button class="btn nav" data-k="oh${i}" data-h="${i}">ASK FOR MORE</button><button class="btn nav" data-k="or${i}" data-r="${i}">REJECT</button></div></div>`; }).join('') : '<p class="none">No offers right now. To attract some, open a player from the Squad screen and put him on the transfer list.</p>'}</div></section>`);
    else {
      const f = this.f, L = Mg.search(f), show = L.slice(0, this.more || 40); this.html(`<section class="fil">${head}<div class="opts" id="mfil"></div></section><section class="res"><p class="hint2">${plural(L.length, 'player')} found. Pick one to see him and make an offer.</p><div class="scl">${show.map(({ p, c, r, v: w }) => { const k = Mg.mood(Mg.keen(p, c || null)); return `<button class="nav mr" data-k="m${p.id}" data-id="${p.id}"><b class="ro r-${p.role}">${p.role}</b><span>${esc(p.last)}<small>${p.nat}</small></span>${c ? crest(c) : '<img alt="" class="nocl">'}<small class="cl">${c ? esc(clubBy(c).name) : 'Free agent'}</small><i>${p.age}</i><i class="dt k${k[1]}" title="${k[0]}"></i><em>${c ? Mg.m(w) : 'Free'}</em><u>${r}</u></button>`; }).join('')}${L.length > show.length ? '<button class="btn nav" data-k="more" data-more="1">SHOW MORE</button>' : ''}</div></section>`);
      const bank = S.bank[S.club], P$ = [0, bank, 2, 5, 10, 20, 40, 80], go2 = (k) => ({ get: () => f[k], set: (v2) => { f[k] = v2; this.more = 40; this.later(); } });
      steppers($('mfil'), [{ label: 'Position', opts: [['', 'Any'], ...ROLES.map((r) => [r, ROLEN[r]])], ...go2('role') }, { label: 'League', opts: [['', 'Everywhere'], ...GROUPS.map((l) => [l.id, l.short]), ['free', 'Free agents']], ...go2('lg') }, { label: 'Age', opts: [[0, 'Any'], [20, '20 or under'], [23, '23 or under'], [27, '27 or under'], [-30, '30 and over']], ...go2('age') }, { label: 'Rating', opts: [[0, 'Any'], ...[68, 72, 76, 80, 84].map((v2) => [v2, `${v2} or better`])], ...go2('min') }, { label: 'Price', opts: P$.map((v2, i) => [v2, i === 0 ? 'Any' : i === 1 ? 'What I can afford' : `Up to ${Mg.m(v2)}`]), ...go2('max') }, { label: 'Sort by', opts: [['r', 'Best rated'], ['pot', 'Most promising'], ['v', 'Cheapest'], ['age', 'Youngest']], ...go2('sort') }]); [...$('mfil').children].forEach((e, i) => { e.dataset.k = 'mf' + i; if (i === 0) e.classList.add('first'); });
    }
    this.on('[data-v]', (d) => { this.sub.market = d.v; this.re(); }); this.on('[data-id]', (d) => this.sheet(+d.id)); this.on('[data-more]', () => { this.more = (this.more || 40) + 60; this.re(); });
    this.on('[data-a]', (d) => { const o = S.offers[+d.a], e = Mg.open() ? Mg.sell(o) : 'You can only sell while the transfer window is open.'; toast(e || 'Sold'); Mg.save(); this.re(); }); this.on('[data-h]', (d) => { toast(Mg.haggle(S.offers[+d.h])); Mg.save(); this.re(); }); this.on('[data-r]', (d) => { S.offers.splice(+d.r, 1); toast('Offer rejected'); this.re(); });
  },

  /* League: table, results and fixtures, scorers */
  league(S) {
    const v = this.sub.league || 'table', lg = Mg.lg, seg = `<div class="tabs sm">${[['table', 'Table'], ['games', 'Results and fixtures'], ['stats', 'Player stats']].map(([k, n]) => `<button class="nav${v === k ? ' on' : ''}" data-k="l${k}" data-v="${k}">${n}</button>`).join('')}</div>`; let b = '';
    if (v === 'table') { const one = (L, t) => `<div class="tw">${t ? `<h4>${esc(t)}</h4>` : ''}<div class="th"><b></b><span>Club</span><i>P</i><i>W</i><i>D</i><i>L</i><i class="w">Goals</i><i>+/-</i><u>Pts</u><em>Form</em></div>${L.map((k, i) => { const q = S.tab[k], z = this.zone(i + 1); return `<div class="tr${k === S.club ? ' me' : ''}${z ? ' z' + z : ''}"><b>${i + 1}</b>${crest(k)}<span>${esc(clubBy(k).name)}</span><i>${q.p}</i><i>${q.w}</i><i>${q.d}</i><i>${q.l}</i><i class="w">${q.gf}:${q.ga}</i><i>${q.gf - q.ga > 0 ? '+' : ''}${q.gf - q.ga}</i><u>${q.pts}</u><em class="fm">${dots(q.f)}</em></div>`; }).join('')}</div>`; b = `<div class="scl tbl${lg.conf ? ' c2' : ''}">${lg.conf ? lg.conf.map((c) => one(Mg.table(c.clubs), c.name)).join('') : one(Mg.table())}<p class="key"><em class="zu"></em>${lg.conf ? 'Play-offs' : 'Champions Cup'}${lg.down ? '<em class="zd"></em>Relegation' : ''}</p></div>`; }
    else if (v === 'games') { const cur = S.cal.slice(0, S.ev).filter((e) => e.k === 'L').length, r = this.rd = clamp(this.rd === undefined || this.rdAt !== S.ev ? min(cur, S.fx.length - 1) : this.rd, 0, S.fx.length - 1); this.rdAt = S.ev; const e = S.cal.find((q) => q.k === 'L' && q.r === r), mine = S.fx.map((g, i) => { const m = g.find((x) => x[0] === S.club || x[1] === S.club); return m && { i, h: m[0], a: m[1], s: m[2] === undefined ? null : [m[2], m[3]] }; }).filter(Boolean); b = `<div class="gm"><div><div class="row nav" id="rdst" tabindex="0" data-k="rdst"><span>Matchday ${r + 1}</span><div class="st"><button tabindex="-1">\u2039</button><b>${Mg.date(e.d).slice(4, -5)}</b><button tabindex="-1">\u203a</button></div></div><div class="scl">${S.fx[r].map((m) => this.rrow({ h: m[0], a: m[1], s: m[2] === undefined ? null : [m[2], m[3]] })).join('')}</div></div><div><h4>Your season</h4><div class="scl">${mine.map((m) => `<div class="ys"><b>${m.i + 1}</b>${crest(m.h === S.club ? m.a : m.h)}<span>${esc(clubBy(m.h === S.club ? m.a : m.h).name)}<small>${m.h === S.club ? 'home' : 'away'}</small></span>${m.s ? `<u class="${m.s[0] === m.s[1] ? 'D' : (m.s[0] > m.s[1]) === (m.h === S.club) ? 'W' : 'L'}">${m.s[0]} - ${m.s[1]}</u>` : '<u></u>'}</div>`).join('')}</div></div></div>`; }
    else { const P0 = Mg.teams().flatMap((c) => Mg.sq(c).map((p) => ({ p, c }))), col = (t, k, f) => `<div><h4>${t}</h4>${P0.filter((a) => k(a.p) > 0).length ? '' : '<p class="none">Nothing yet. The season has only just begun.</p>'}${P0.filter((a) => k(a.p) > 0).sort((a, x) => k(x.p) - k(a.p)).slice(0, 10).map(({ p, c }, i) => `<button class="nav st1${c === S.club ? ' me' : ''}" data-k="${t[0]}${p.id}" data-id="${p.id}"><b>${i + 1}</b>${crest(c)}<span>${esc(p.first)}. ${esc(p.last)}</span><u>${f(p)}</u></button>`).join('')}</div>`; b = `<div class="scl s3">${col('Goals', (p) => p.st.g + p.st.ap * -0.001, (p) => p.st.g)}${col('Assists', (p) => p.st.as + p.st.ap * -0.001, (p) => p.st.as)}${col('Average rating', (p) => (p.st.ap > max(2, Mg.played() * 0.5) ? p.st.rt / p.st.ap : 0), (p) => (p.st.ap ? (p.st.rt / p.st.ap).toFixed(2) : '-'))}</div>`; }
    this.html(`<section class="full">${seg}${b}</section>`); this.on('[data-v]', (d) => { this.sub.league = d.v; this.re(); }); this.on('[data-id]', (d) => this.sheet(+d.id)); const rd = $('rdst'); if (rd) { const go2 = (d) => { this.rd = clamp(this.rd + d, 0, S.fx.length - 1); this.re(); }; stepNav(rd, go2); const [p, , n] = rd.querySelector('.st').children; p.onclick = () => go2(-1); n.onclick = () => go2(1); }
  },
  cups(S) {
    this.html(`<section class="full"><div class="scl cu">${Object.values(S.ko).map((K) => { const here = K.left ? K.left.includes(S.club) : null, out = K.rounds.length && !here, R = K.rounds; return `<div class="cup1 ${K.metal}"><h3>${esc(K.name)}</h3><p>${K.winner ? `Winners: <b>${esc(clubBy(K.winner).name)}</b>` : K.left === null ? `Top ${Mg.lg.through} in each conference qualify` : here ? `<b class="lime">You are still in it</b>, ${plural(K.left.length, 'club')} left` : R.length ? `You are out. ${plural(K.left.length, 'club')} left` : 'You did not qualify this season'}</p>${R.map((r, i) => `<h4>${K.names[i]}</h4>${r.map((t) => this.rrow(t)).join('')}`).reverse().join('') || `<p class="hint2">The first round is on ${Mg.date((S.cal.find((e) => S.ko[e.c] === K) || { d: 0 }).d)}.</p>`}</div>`; }).join('')}</div></section>`);
  },
  office(S) {
    const w = Mg.wages(), sp = S.fx.length, t = S.tally; this.html(`<section class="of1"><h4>The board</h4><p>Target: <b>${esc(S.goal.t)}</b></p><p>Confidence: <b>${S.conf > 75 ? 'Delighted' : S.conf > 55 ? 'Happy' : S.conf > 38 ? 'Satisfied' : S.conf > 20 ? 'Worried' : 'Your job is at risk'}</b></p>${Team.bar(S.conf / 100)}<h4>Money</h4><dl><dt>Transfer budget</dt><dd>${Mg.m(S.bank[S.club])}</dd><dt>Income per matchday</dt><dd>${Mg.m(S.inc)}</dd><dt>Wages per week</dt><dd>${Mg.m(w)}</dd><dt>Squad value</dt><dd>${Mg.m(Mg.sq().reduce((a, p) => a + worth(p), 0))}</dd></dl><h4>Your record</h4><p>${t.w} won, ${t.d} drawn, ${t.l} lost. ${plural(S.hist.reduce((a, h) => a + h.won.length, 0), 'trophy').replace('trophys', 'trophies')}.</p>${S.hist.slice().reverse().map((h) => `<div class="hi"><b>${Mg.yearName(h.y)}</b>${crest(h.club)}<span>${ordinal(h.pos)}${h.won.length ? `, <em>${esc(h.won.join(', '))}</em>` : ''}</span></div>`).join('')}</section>
      <section class="nw"><h4>Inbox</h4><div class="scl">${S.news.map((n) => this.nrow(n)).join('')}</div></section><section class="of2"><div class="opts" id="ofo"></div><button class="btn go nav first" data-k="sv" data-s="1">SAVE AND EXIT</button><button class="btn nav" data-k="se" data-e="1">SETTINGS</button><button class="btn nav" data-k="rs" data-q="1">RESIGN</button><button class="btn nav" data-k="bk" data-bk="1">BACK UP TO A FILE</button><p class="hint2">Everything saves by itself in this browser, as you go. A backup file lets you carry on in another browser or on another device.</p></section>`);
    steppers($('ofo'), [{ label: 'Difficulty', opts: DIFFS.map((d, i) => [i, d.name]), get: () => S.diff, set: (v) => { S.diff = v; } }, { label: 'Match length', opts: LENGTHS, get: () => S.mins, set: (v) => { S.mins = v; } }]); [...$('ofo').children].forEach((e, i) => { e.dataset.k = 'oo' + i; });
    this.on('[data-s]', () => this.leave()); this.on('[data-bk]', () => this.download(Mg.slot)); this.on('[data-e]', () => Menu.settings('g', 'hub')); this.on('[data-q]', (d, e) => { if (!d.sure) { d.sure = 1; e.textContent = 'PRESS AGAIN TO RESIGN'; return; } S.sacked = 'You have resigned. Time for a new challenge.'; Mg.jobs = null; Mg.save(); this.hub('home'); });
  },
  leave() { if (Mg.save()) toast('Career saved'); else toast('This browser would not save. Private windows often block it.'); Game.menu(); },

  /* Season review and the job market */
  review() {
    const S = Mg.S, o = S.over, P1 = (id) => Mg.p(id) || { last: 'Retired', first: '', st: emptyStat() }, nm = (id) => { const p = P1(id); return `${p.first}. ${p.last}`; }, left = o.left.map((i) => Mg.p(i)).filter((p) => p && p.ct <= 1), J = Mg.jobs || (Mg.jobs = Mg.offers2(S.rep > 45 ? 2 : 1));
    this.html(`<section class="rv"><h2>${o.won.length ? esc(o.won.join(' and ')).toUpperCase() : `SEASON ${Mg.yearName()} IS OVER`}</h2><p class="big2">${ordinal(o.pos)}${Mg.conf() ? ` in the ${Mg.conf().name}` : ''}, ${plural(o.pts, 'point')}. The board asked you to: ${esc(o.goal.toLowerCase())}. <b class="${o.ok ? 'lime' : 'wr'}">${o.ok ? 'Done.' : 'Not this time.'}</b></p><dl><dt>Champions</dt><dd>${esc(clubBy(o.champ).name)}</dd><dt>Top scorer</dt><dd>${esc(nm(o.top[0]))}, ${esc(clubBy(o.top[1]).name)}, ${plural(o.top[2], 'goal')}</dd><dt>Player of the season</dt><dd>${esc(nm(o.best[0]))}, ${esc(clubBy(o.best[1]).name)}, ${o.best[2]}</dd><dt>Your best player</dt><dd>${esc(nm(o.mine[0]))}, ${plural(o.mine[1], 'goal')}, average ${o.mine[3]}</dd><dt>Prize money</dt><dd>${Mg.m(o.prize)}</dd>${o.rel.length ? `<dt>Relegated</dt><dd>${esc(o.rel.map((c) => clubBy(c).name).join(', '))}</dd><dt>Promoted</dt><dd>${esc(o.up.map((c) => clubBy(c).name).join(', '))}</dd>` : ''}${o.others.map(([l, c]) => `<dt>${esc(l)}</dt><dd>${esc(clubBy(c).name)}</dd>`).join('')}</dl><button class="btn go nav first" data-k="nx" data-nx="1">NEXT SEASON</button></section>
      <section class="ct"><h4>${left.length ? 'Leaving for free unless you renew' : 'Contracts'}</h4><div class="scl">${left.map((p) => `<button class="nav pb" data-k="c${p.id}" data-id="${p.id}"><b class="ro r-${p.role}">${p.role}</b><span>${esc(p.last)}</span><i>${p.age}</i><u>${ovr(p)}</u></button>`).join('') || '<p class="none">Nobody is out of contract.</p>'}</div>${J.length ? `<h4>Other clubs want you</h4>${J.map(([c, l], i) => `<button class="nav job" data-k="j${i}" data-j="${i}">${crest(c)}<span>${esc(clubBy(c).name)}<small>${esc(LEAGUES.find((q) => q.id === l).short)}</small></span></button>`).join('')}` : ''}</section>`);
    this.on('[data-nx]', async () => { if (this.busy) return; this.busy = true; Mg.nextSeason(); Mg.save(); this.busy = false; this.last = null; this.hub('home'); }); this.on('[data-id]', (d) => this.sheet(+d.id)); this.on('[data-j]', (d, e) => { if (!d.sure) { d.sure = 1; e.querySelector('small').textContent = 'Press again to take the job'; return; } const [c, l] = J[+d.j]; Mg.take(c, l); Mg.jobs = []; Mg.nextSeason(); Mg.save(); this.last = null; this.hub('home'); });
  },
  sackedView() {
    const S = Mg.S, J = Mg.jobs && Mg.jobs.length ? Mg.jobs : (Mg.jobs = Mg.offers2(3)); this.html(`<section class="rv"><h2>A NEW CHAPTER</h2><p class="big2">${esc(S.sacked)}</p><p class="hint2">These clubs would like to talk to you. ${S.over ? '' : 'Moving to another league starts that league\'s new season.'}</p><div class="jobs">${J.map(([c, l], i) => `<button class="nav job${i ? '' : ' first'}" data-k="j${i}" data-j="${i}">${crest(c, 192)}<span>${esc(clubBy(c).name)}<small>${esc(LEAGUES.find((q) => q.id === l).name)} \u00b7 rating ${clubBy(c).ovr}</small></span></button>`).join('')}</div><button class="btn nav" data-k="sv" data-s="1">SAVE AND EXIT</button></section>`);
    this.on('[data-j]', (d) => { const [c, l] = J[+d.j], over = !!S.over; Mg.take(c, l); Mg.jobs = null; if (over) Mg.nextSeason(); this.last = null; Mg.save(); this.hub('home'); }); this.on('[data-s]', () => this.leave());
  },

  /* ---- Player card: bids, contracts, sales ---- */
  sheet(id) { const p = Mg.p(id); if (!p) return; const own = Mg.S.squads[Mg.S.club].includes(id), code = own ? Mg.S.club : Mg.clubOf(id); this.pc = { p, own, code, bid: null, yrs: 3, terms: false, msg: '' }; this.drawSheet(); Menu.show('psheet'); },
  drawSheet() {
    $('psbars').parentNode.classList.remove('two'); const q = this.pc, { p, own, code } = q, S = Mg.S, win = Mg.open(), W = WEIGH[p.role], n = p.role === 'GK' ? [6, 5, 2, 0] : [0, 1, 2, 3, 4, 5], st = p.st, pot = p.age < 26 && p.pot > ovr(p) ? (p.pot - ovr(p) > 9 ? 'Huge potential' : p.pot - ovr(p) > 4 ? 'Plenty more to come' : 'Still improving') : p.age > 32 ? 'Past his peak' : 'In his prime', k = own ? null : Mg.mood(Mg.keen(p, code)), val = code ? worth(p) : 0, had = document.activeElement && document.activeElement.dataset.k;
    $('pscard').innerHTML = `<div class="pcrd" style="--c:${hudCol(code ? clubBy(code).home.a : '#4a566e')}"><div class="pt">${Face.img(p, code, 1)}<b>${ovr(p)}</b><i>${p.role}</i>${code ? crest(code) : ''}</div><h3>${esc(p.first)}. ${esc(p.last)}</h3><p>${ROLEN[p.role]} \u00b7 ${p.nat} \u00b7 ${p.age}</p><p>${code ? esc(clubBy(code).name) : 'Free agent'}</p></div>`;
    $('psbars').innerHTML = `${n.map((i) => `<div class="at"><span>${ATTR[i]}</span><i class="en"><u style="width:${p.at[i]}%;background:${p.at[i] > 82 ? '#7fe04a' : p.at[i] > 68 ? '#c8ff3a' : p.at[i] > 54 ? '#ffd23f' : '#ff8a57'}"></u></i><b>${p.at[i]}</b></div>`).join('')}<dl><dt>Outlook</dt><dd>${pot}</dd><dt>This season</dt><dd>${plural(st.ap, 'game')}, ${plural(st.g, 'goal')}, ${plural(st.as, 'assist')}${st.ap ? `, ${(st.rt / st.ap).toFixed(2)}` : ''}</dd>${code ? `<dt>Value</dt><dd>${Mg.m(val)}</dd>` : ''}<dt>Wage</dt><dd>${Mg.m(p.w)} a week</dd>${own ? `<dt>Contract</dt><dd>${p.ct <= 1 ? 'Ends this season' : plural(p.ct, 'season') + ' left'}</dd><dt>Mood</dt><dd>${p.mo > 0.7 ? 'Loves it here' : p.mo > 0.45 ? 'Settled' : p.mo > 0.3 ? 'Wants to play more' : 'Wants to leave'}</dd>` : `<dt>Joining you</dt><dd class="k${k[1]}">${k[0]}</dd>`}${p.inj ? `<dt>Injury</dt><dd class="wr">Out for ${plural(p.inj, 'day')}</dd>` : ''}</dl>`;
    let a = '', rows = []; const B = (id, t, go2, dis) => `<button class="btn nav${go2 ? ' go first' : ''}" data-k="${id}" ${dis ? 'disabled' : ''}>${t}</button>`;
    if (own) { rows = [{ label: 'New contract', opts: [1, 2, 3, 4, 5].map((v) => [v, plural(v, 'year')]), get: () => q.yrs, set: (v) => { q.yrs = v; } }]; a = B('renew', `RENEW FOR ${Mg.m(Mg.renewWage(p))} A WEEK`, 1) + B('list', p.list ? 'TAKE OFF TRANSFER LIST' : 'PUT ON TRANSFER LIST') + B('rel', q.sure ? `SURE? IT COSTS ${Mg.m(p.w * 10)}` : 'RELEASE'); }
    else if (q.terms) { rows = [{ label: 'Contract length', opts: [1, 2, 3, 4, 5].map((v) => [v, plural(v, 'year')]), get: () => q.yrs, set: (v) => { q.yrs = v; } }]; a = B('sign', `SIGN FOR ${Mg.m(q.wage)} A WEEK`, 1); }
    else if (!code) a = B('free', 'TALK TERMS', 1, Mg.keen(p, null) < 20); else { if (q.bid === null) q.bid = r2(val); const step = max(0.05, r2(val * 0.05)); rows = [{ bid: 1, step }]; a = B('bid', 'SEND OFFER', 1, !win); }
    $('psact').innerHTML = '<div class="opts" id="psopts"></div>' + a; if (rows[0] && rows[0].bid) { const e = $('psopts'); e.innerHTML = `<div class="row nav" tabindex="0" data-k="amt"><span>Your offer</span><div class="st"><button tabindex="-1">\u2039</button><b>${Mg.m(q.bid)}</b><button tabindex="-1">\u203a</button></div></div>`; const r = e.firstChild, go2 = (d) => { q.bid = r2(clamp(q.bid + d * rows[0].step, 0.05, S.bank[S.club])); r.querySelector('.st b').textContent = Mg.m(q.bid); Snd.ui(520); }; stepNav(r, go2); const [l, , m] = r.querySelector('.st').children; l.onclick = () => go2(-1); m.onclick = () => go2(1); } else if (rows.length) { steppers($('psopts'), rows); $('psopts').firstChild.dataset.k = 'yrs'; }
    text($('psmsg'), q.msg || (!own && code && !win ? 'You can only buy while the transfer window is open.' : own && !win && p.list ? 'He is listed. Clubs can bid once the window opens.' : '')); const on = (id, f) => { const e = $('psact').querySelector(`[data-k=${id}]`); if (e) e.onclick = () => { f(); Mg.save(); if (Menu.cur === 'psheet') this.drawSheet(); }; };
    on('renew', () => { const e = Mg.renew(p, q.yrs); q.msg = e || `${p.last} signs until ${S.year + q.yrs}.`; }); on('list', () => { p.list = p.list ? 0 : 1; if (p.list) p.mo = max(0.25, p.mo - 0.1); q.msg = p.list ? 'Clubs have been told he is available.' : 'He is off the list.'; }); on('rel', () => { if (!q.sure) { q.sure = 1; return; } const e = Mg.release(p); if (e) q.msg = e; else { toast(`${p.last} has been released`); this.closeSheet(); } });
    on('bid', () => { const r = Mg.offer(p, q.bid); q.msg = r.msg; if (r.ok) { q.terms = true; q.fee = r.fee; q.wage = Mg.terms(p, code); q.msg += ' Now agree his contract.'; } else if (r.counter) q.bid = min(r.counter, S.bank[S.club]); }); on('free', () => { q.terms = true; q.fee = 0; q.wage = Mg.terms(p, null); q.msg = `${p.last} is ready to talk.`; }); on('sign', () => { const e = Mg.sign(p, q.fee, q.wage, q.yrs); if (e) q.msg = e; else { toast(`${p.last} has signed`); if (Snd.ready) Snd.burst('goal', 0.5); this.sheet(p.id); } });
    if (!IS_TOUCH || In.last === 'pad') { const e = (had && $('psheet').querySelector(`[data-k="${had}"]`)) || $('psact').querySelector('.first') || $('psheet').querySelector('.nav'); if (e && Menu.cur === 'psheet') e.focus({ preventScroll: true }); }
  },
  closeSheet() { Menu.show('hub'); this.re(); if (this.pc) { const e = $('hub').querySelector(`[data-k="p${this.pc.p.id}"],[data-k="m${this.pc.p.id}"]`); if (e && (!IS_TOUCH || In.last === 'pad')) Menu.focus(e, true); } },

  /* ---- Match day ---- */
  play(how, seats) {
    if (this.busy) return; const S = Mg.S, g = this.nextG || Mg.next(); if (!g) return; this.g = g; const me = g.h === S.club ? 0 : 1; Mg.fixXI(); if (S.xi.some((i) => !Mg.avail(Mg.p(i)))) { toast('You do not have eleven fit players. Sign or recall someone first.'); return; }
    if (how === 'sim') { this.finish(Mg.sim(g.h, g.a, { ko: g.cup, neutral: g.neutral, cup: g.cup, et: g.cup && Mg.extra(g.K, g.name) })); return; }
    const L = [g.h, g.a].map((c) => (c === S.club ? Mg.mySide() : Mg.lineup(c, g.cup ? 3 : 0))), tac = [g.h, g.a].map((c) => (c === S.club ? { press: S.press, ment: S.ment } : {})), T = Mg.table(), left = S.fx.length - Mg.played(), pi = Mg.place(g.h), pj = Mg.place(g.a), n = T.length, flag = {};
    if (!g.cup) { const lp = Mg.played(); if (lp === 0) flag.k = 'opening'; else if (left === 1) flag.k = 'lastday'; else if (lp > 5 && pi && pj && pi <= 4 && pj <= 4 && !Mg.lg.conf) flag.k = 'topclash'; else if (lp > 5 && Mg.lg.down && pi > n - 6 && pj > n - 6) flag.k = 'bottomclash'; if (lp > 5 && !S.champion && !Mg.lg.conf && Mg.place() === 1 && T[1]) { const gap = S.tab[S.club].pts - S.tab[T[1]].pts; if (gap + 3 > (S.fx.length - S.tab[T[1]].p) * 3) flag.k = 'titleon'; } } else flag.k = g.name === 'Final' ? 'final' : g.name === 'Semi-final' ? 'semi' : g.K === S.ko.PO ? 'playoff' : 'cupnight';
    this.hold = L; Mg.save(); Game.start({ mode: 11, home: CLUBS.indexOf(clubBy(g.h)), away: CLUBS.indexOf(clubBy(g.a)), mins: S.mins, diff: S.diff, formH: L[0].form, formA: L[1].form, sqH: Mg.toMatch(L[0]), sqA: Mg.toMatch(L[1]), tacH: tac[0], tacA: tac[1], seats: how === 'watch' ? [] : seats || [{ team: me }], mgr: me, knock: g.cup ? (Mg.extra(g.K, g.name) ? 'et' : 'pens') : null, rain: chance(0.22), comp: { title: this.comp(g), sub: Mg.date(), lg: S.lg, cup: g.cup, ...flag }, done: (o) => this.after(o) });
  },
  after(o) {                                                 // back from the pitch with a result
    const S = Mg.S, g = this.g, me = g.h === S.club ? 0 : 1; let r; if (o.forfeit) { const L = this.hold; r = { s: me ? [3, 0] : [0, 3], p: null, ev: [], L: L.map((l) => ({ xi: l.xi.map((p) => p.id), on: [] })), cards: [[], []] }; }
    else r = this.fromMatch(); this.finish(r);
  },
  fromMatch() {
    const id = (p) => p.info.cid, all = M.teams.map((T) => [...T.players, ...T.off]), fit = {}; for (const p of all[M.mgr]) fit[id(p)] = clamp(p.fit, 0.3, 1); return { s: M.score.slice(), et: M.half > 2, min: Object.fromEntries(all.flat().map((p) => [id(p), max(1, min(120, (p.offAt === undefined ? (M.half > 2 ? 120 : 90) : p.offAt) - (p.on || 0)))])), p: M.pso ? M.pso.k.map((l) => l.reduce((a, b) => a + b, 0)) : null, fit, ev: M.goals.map((g) => ({ t: g.team, m: g.min, by: g.by ? id(g.by) : 0, as: g.assist ? id(g.assist) : 0, og: g.og })), L: all.map((l) => ({ xi: l.filter((p) => p.on === undefined).map(id), on: l.filter((p) => p.on !== undefined).map(id) })), cards: all.map((l) => l.filter((p) => p.cards || p.sent).map((p) => [id(p), p.sent ? 'red' : 'yellow', p.disc || 'y'])) };
  },
  finish(r) {                                                // store it, play the rest of the round, then celebrate or move on
    const S = Mg.S, g = this.g, me = g.h === S.club ? 0 : 1, was = S.champion, t = this.comp(g), pos0 = Mg.place(), l = Mg.run(g.e, g, r); this.nextG = null; l.sort((a, b) => (b.my ? 1 : 0) - (a.my ? 1 : 0)); this.last = { t, l }; Live.clear(); const cup = g.cup && g.K.winner === S.club, lg = !was && S.champion === S.club; this.res = { g, r, t, l, pos0, pos: Mg.place() }; Mg.save(); const show = () => { this.result(); };
    if ((cup || lg) && Gfx.ready && (Game.st === 'stats' || Game.st === 'pause')) Game.ceremony({ mine: me, trophy: cup ? { title: g.K.name, head: 'WINNERS', sub: Mg.yearName(), metal: g.K.metal } : { title: Mg.lg.name, head: 'CHAMPIONS', sub: Mg.yearName(), metal: 'gold', league: true }, done: show }); else show();
  },
  result() {
    const { g, r, t, l, pos0, pos } = this.res, S = Mg.S, nm = (i) => { const p = Mg.p(i); return p ? p.last : 'Own goal'; }, gl = (k) => r.ev.filter((e) => e.t === k).map((e) => `${esc(e.og ? `${nm(e.by)} (og)` : nm(e.by))} ${e.m}'`).join('<br>'), won = r.p ? (r.p[0] > r.p[1]) === (g.h === S.club) : (r.s[0] > r.s[1]) === (g.h === S.club) && r.s[0] !== r.s[1], dr = !r.p && r.s[0] === r.s[1]; Game.set('hub'); text($('rttl'), t);
    $('rmain').innerHTML = `<div class="rm">${crest(g.h, 192)}<h3>${esc(clubBy(g.h).name)}</h3><p>${gl(0)}</p></div><div class="rsc"><b>${r.s[0]} - ${r.s[1]}</b>${r.p ? `<small>${r.p[0]}-${r.p[1]} on penalties</small>` : r.et ? '<small>after extra time</small>' : ''}<em class="${dr ? 'D' : won ? 'W' : 'L'}">${dr ? 'DRAW' : won ? 'WIN' : 'DEFEAT'}</em></div><div class="rm">${crest(g.a, 192)}<h3>${esc(clubBy(g.a).name)}</h3><p>${gl(1)}</p></div>`;
    $('rothers').innerHTML = `<h4>${g.cup ? 'Also in this round' : 'Around the grounds'}</h4>${l.filter((q) => !q.my).map((q) => this.rrow(q)).join('')}`; text($('rpos'), g.cup || !pos ? '' : pos === pos0 || !pos0 ? `You are ${ordinal(pos)} in the table.` : `You ${pos < pos0 ? 'climb' : 'drop'} from ${ordinal(pos0)} to ${ordinal(pos)}.`); Menu.show('result');
  },
};
/* Portraits come from the 3D engine in the next module. Until one is ready, a plain card in the club colours stands in. */
const Face = { img: (p, code, big) => (typeof Portrait === 'undefined' ? '<i class="nof"></i>' : Portrait.img(p, code, big)) };
Object.assign(Menu.backs, { car: () => Menu.home(), cnew: () => UI.backNew(), psheet: () => UI.closeSheet(), hub: () => { if (UI.sel) { UI.sel = null; UI.re(); } else if (UI.tab !== 'home') UI.hub('home'); else UI.leave(); } });
Object.assign(Menu.starts, { cnew: 'bBegin', result: 'bResOk' });
Object.assign(Menu.flips, { hub: (d) => { const T = UI.TABS.map((t) => t[0]), i = T.indexOf(UI.tab); if (UI === Career || Nat.S.stage !== 'list' && Nat.S.stage !== 'draw') UI.hub(T[(i + d + T.length) % T.length]); }, cnew: (d) => { if (UI !== Career) { UI.nw.reg = (UI.nw.reg + 1 + d + REGIONS.length + 1) % (REGIONS.length + 1) - 1; UI.drawNew(); return; } const i = LEAGUES.findIndex((l) => l.id === Career.nw.lg); Career.nw.lg = LEAGUES[(i + d + 3) % 3].id; Career.drawNew(); } });
Object.assign(Menu.tips, { hub: () => `<span>${Pad.glyph(4)}${Pad.glyph(5)}Pages</span>${UI.tab === 'squad' ? `<span>${Pad.glyph(2)}Player info</span>` : ''}`, cnew: () => `<span>${Pad.glyph(4)}${Pad.glyph(5)}${UI === Career ? 'League' : 'Region'}</span><span>${Pad.glyph(9)}Start</span>` });
Car.onsave = () => UI.mark();
/* ============================================================
   16d. WORLD NATIONS CUP SCREENS: choose a country, name the squad, the draw, groups, bracket and awards.
   Shares the squad page, player cards, match day and results with the club career.
   ============================================================ */
const flagRow = (c, x = '') => `${crest(c)}<span>${esc(clubBy(c).name)}</span>${x}`;
const Nats = extend(Career, {
  tab: 'home', sub: {}, sel: null, busy: false, last: null, nw: null,
  TABS: [['home', 'Home'], ['squad', 'Squad'], ['groups', 'Groups'], ['bracket', 'Knock-outs'], ['players', 'Top players'], ['rules', 'Rules']],
  on2() { Mg = Nat; UI = Nats; Com.nations(); },
  /* From the home screen: carry on with the tournament you have, or start one. */
  open() { this.on2(); const h = Nat.peek(); if (h && h.stage !== 'over' && Nat.load()) { this.last = null; this.hub('home'); } else this.create(); },
  cont() { this.on2(); if (Nat.load()) { Snd.start(); Vault.keep(); this.last = null; this.hub('home'); } else { toast('This save could not be opened'); Nat.wipe(); Menu.home(); } },

  /* ---- New tournament ---- */
  create() { this.on2(); this.nw = this.nw || { reg: -1, club: '@BRA', diff: CFG.diff, mins: CFG.mins }; $('cnname').value = store.get('boss', ''); this.drawNew(); Menu.show('cnew'); },
  drawNew() {
    const o = this.nw, had = document.activeElement && document.activeElement.dataset.k, R = [[-1, 'All'], ...REGIONS.map((n, i) => [i, n.replace('North and Central America', 'North America')])]; text($('cnew').querySelector('h2'), 'WORLD NATIONS CUP'); text($('bBegin'), 'CHOOSE THE SQUAD'); $('cnl').innerHTML = R.map(([i, n]) => `<button class="nav${o.reg === i ? ' on' : ''}" data-k="rg${i}">${n}</button>`).join(''); [...$('cnl').children].forEach((b, i) => { b.onclick = () => { o.reg = R[i][0]; this.drawNew(); Snd.ui(560); }; });
    const l = WRANK.map(clubBy).filter((c) => o.reg < 0 || c.reg === o.reg), c = clubBy(o.club), rk = rankOf(o.club), K = c.home, best = nationOf(c).slice(0, 26).sort((a, b) => ovr(b) - ovr(a))[0], inn = NATL.clubs.includes(o.club), out = inn ? null : NATS.filter((q) => q.reg === c.reg && NATL.clubs.includes(q.code) && !(q.code in HOSTS)).sort((a, b) => a.ovr - b.ovr)[0]; text($('cnabout'), 'Twelve groups of four, then knock-out rounds to the final. The countries are real, the players are invented.');
    $('cngrid').innerHTML = l.map((k) => `<button class="nav cg fl${k.code === o.club ? ' on' : ''}" data-k="${k.code}">${crest(k.code)}<span>${esc(k.name)}</span><u>${k.ovr}</u></button>`).join(''); for (const b of $('cngrid').children) b.onclick = () => { o.club = b.dataset.k; this.drawNew(); Snd.ui(600); };
    const job = rk <= 3 ? 'Favourites. Anything but the trophy is a failure.' : rk <= 8 ? 'Contenders with a real chance' : rk <= 16 ? 'Dangerous on their day' : rk <= 32 ? 'Hoping to get out of the group' : 'Nobody expects much. Prove them wrong.';
    $('cninfo').innerHTML = `<div class="ci" style="--c:${hudCol(K.a)}">${crest(o.club, 192)}<div><h3>${esc(c.name)}</h3><p>World ranking ${rk} \u00b7 rating ${c.ovr}</p><p>Star player: ${esc(best.first)}. ${esc(best.last)}, ${ROLEN[best.role].toLowerCase()}, ${ovr(best)}</p><p class="lime">${job}</p>${out ? `<p>They take the place of ${esc(out.name)}.</p>` : ''}</div></div>`;
    steppers($('cnopts'), [{ label: 'Difficulty', opts: DIFFS.map((d, i) => [i, d.name]), get: () => o.diff, set: (v) => { o.diff = v; } }, { label: 'Match length', opts: LENGTHS, get: () => o.mins, set: (v) => { o.mins = v; } }]); if (had) { const e = $('cnew').querySelector(`[data-k="${had}"]`); if (e) e.focus({ preventScroll: true }); }
  },
  backNew() { UI = Career; Mg = Car; Menu.home(); },
  begin() { const o = this.nw, boss = ($('cnname').value || '').trim().slice(0, 18) || 'The Boss'; store.set('boss', boss); Nat.start({ club: o.club, boss, diff: o.diff, mins: o.mins }); this.pickL = null; this.last = null; Nat.save(); this.hub('home'); },

  /* ---- The hub ---- */
  draw() {
    const S = Nat.S, c = Nat.club, st = S.stage; if (st === 'list' || st === 'draw') this.tab = 'home'; $('hcr').src = crestURL(c, 192); text($('hcl'), c.name); this.mark(); text($('hbs'), `${S.boss} \u00b7 World Nations Cup 2026`); const g = this.nextG = Nat.next(), gi = S.groups.length ? Nat.groupOf(S.club) : -1;
    $('hst').innerHTML = `<span><small>Date</small><b>${st === 'list' || st === 'draw' ? 'Before the finals' : Nat.date().slice(4)}</b></span>${gi >= 0 ? `<span><small>${S.ev > 2 ? 'Stage' : 'Group ' + GL[gi]}</small><b>${st === 'over' ? 'Finished' : S.ev > 2 ? (S.alive ? Nat.round().n : 'Out') : S.tally.p ? ordinal(Nat.place()) : '\u2013'}</b></span>` : ''}<span><small>Target</small><b>${esc(S.goal.t)}</b></span>`;
    $('htabs').innerHTML = this.TABS.map(([k, n]) => `<button class="nav${k === this.tab ? ' on' : ''}" data-k="t${k}"${st === 'list' || st === 'draw' ? ' disabled' : ''}>${n}</button>`).join(''); [...$('htabs').children].forEach((b, i) => { b.onclick = () => { Snd.ui(560); this.hub(this.TABS[i][0]); }; });
    const v = st === 'list' ? 'pickv' : st === 'draw' ? 'drawv' : st === 'over' && this.tab === 'home' ? 'awards' : this.tab; $('hbody').className = 'hb ' + v + (v === 'squad' ? '' : ' nat'); $('hbody').innerHTML = ''; this[v](S, g); $('hub').style.setProperty('--c', hudCol(c.home.a));
  },

  /* Naming the final squad: 23 to 26 players from a list of forty, at least three goalkeepers. */
  pickv(S) {
    const all = nationOf(Nat.club).map((q) => Nat.p(q.id)), sel = this.pickL || (this.pickL = new Set(S.squads[S.club])), n = sel.size, err = Nat.checkList([...sel]), cols = [['Goalkeepers', ['GK']], ['Defenders', ['CB', 'FB']], ['Midfielders', ['DM', 'CM', 'AM']], ['Forwards', ['W', 'ST']]]; const row = (p) => `<button class="nav pk${sel.has(p.id) ? ' on' : ''}" data-k="k${p.id}" data-id="${p.id}"><i class="ck"></i><b class="ro r-${p.role}">${p.role}</b><span>${esc(p.first)}. ${esc(p.last)}<small>${p.age}, ${plural(p.caps, 'cap')}</small></span><u>${ovr(p)}</u></button>`;
    this.html(`<section class="full"><div class="pkh"><div><h4>Name your final squad</h4><p>23 to 26 players from the provisional list of 40, at least three of them goalkeepers. Everyone you name can sit on the bench.</p></div><strong class="${err ? 'wr' : 'lime'}">${n} of 26</strong><button class="btn nav" data-k="as" data-as="1">ASSISTANT'S CHOICE</button><button class="btn go nav first" data-k="ok" data-ok="1">CONFIRM SQUAD</button></div><div class="pk4">${cols.map(([t, R]) => { const L = all.filter((p) => R.includes(p.role)).sort((a, b) => R.indexOf(a.role) - R.indexOf(b.role) || ovr(b) - ovr(a)); return `<div><h4>${t} <small>${L.filter((p) => sel.has(p.id)).length}</small></h4><div class="scl">${L.map(row).join('')}</div></div>`; }).join('')}</div></section>`);
    this.on('[data-id]', (d) => { const i = +d.id; if (sel.has(i)) sel.delete(i); else if (sel.size >= 26) { toast('Your squad is full. Leave somebody out first.'); return; } else sel.add(i); const y = [...$('hbody').querySelectorAll('.scl')].map((e) => e.scrollTop); this.re(); [...$('hbody').querySelectorAll('.scl')].forEach((e, k) => { e.scrollTop = y[k]; }); }); for (const e of $('hbody').querySelectorAll('[data-id]')) e.alt = () => this.sheet(+e.dataset.id);
    this.on('[data-as]', () => { this.pickL = new Set(all.slice(0, 26).map((p) => p.id)); this.re(); }); this.on('[data-ok]', () => { const e = Nat.nameList([...sel]); if (e) { toast(e); return; } this.pickL = null; Nat.save(); this.hub('home'); });
  },

  /* The draw, one team at a time. */
  drawv(S) {
    const seeds = S.field.filter((c) => !(c in HOSTS)).sort((a, b) => rankOf(a) - rankOf(b)), hosts = S.field.filter((c) => c in HOSTS), pots = [[...hosts, ...seeds.slice(0, 12 - hosts.length)], seeds.slice(12 - hosts.length, 24 - hosts.length), seeds.slice(24 - hosts.length, 36 - hosts.length), seeds.slice(36 - hosts.length)];
    this.html(`<section class="full"><div class="pkh"><div><h4>The draw</h4><p>Four pots by world ranking. Mexico, Canada and the United States are hosts and head groups A, B and D. No group may hold two teams from one region, or three from Europe.</p></div><button class="btn go nav first" data-k="dr" data-dr="1">MAKE THE DRAW</button></div><div class="pots" id="pots">${pots.map((p, i) => `<div><h4>Pot ${i + 1}</h4>${p.map((c) => `<p class="${c === S.club ? 'me' : ''}">${flagRow(c)}</p>`).join('')}</div>`).join('')}</div></section>`);
    this.on('[data-dr]', (d, e) => {
      if (this.drawing) { this.fastDraw = true; return; } this.drawing = true; this.fastDraw = false; Nat.draw(); Nat.save(); e.textContent = 'SKIP'; const G = Nat.S.groups, box = $('pots'); box.className = 'g12 dr'; box.innerHTML = G.map((g, i) => `<div class="gp" id="dg${i}"><h4>Group ${GL[i]}</h4>${g.map(() => '<p></p>').join('')}</div>`).join(''); let k = 0; const total = 48, put = () => { const pot = floor(k / 12), gi = k % 12, c = G[gi][pot], p = $('dg' + gi).children[pot + 1]; p.innerHTML = flagRow(c); p.className = 'in' + (c === S.club ? ' me' : ''); k++; };
      const step = () => { if (Menu.cur !== 'hub' || !$('dg0')) { this.drawing = false; return; } if (this.fastDraw) while (k < total) put(); else if (k < total) { const pot = floor(k / 12), mine = G[k % 12][pot] === S.club; put(); Snd.ui(mine ? 980 : 420 + pot * 60); if (k < total) { setTimeout(step, mine ? 700 : k % 12 === 0 ? 420 : 95); return; } } this.drawing = false; const i = Nat.groupOf(S.club); $('dg' + i).classList.add('mine'); if (Snd.ready) Snd.burst('ooh', 0.5); const b = $('hbody').querySelector('[data-dr]'); b.textContent = 'GO TO YOUR FIRST MATCH'; b.onclick = () => { Snd.ui(600); this.hub('home'); }; }; setTimeout(step, 250);
    });
  },

  comp: (g) => S_TITLE(g),
  tbl(i, big) { const S = Nat.S, l = Nat.ranked(i), done = Nat.group(i).every((m) => m.s), th = S.ev > 2 ? S.thirds || [] : null; return `<div class="gp${l.includes(S.club) ? ' mine' : ''}"><h4>Group ${GL[i]}</h4><div class="gr hd"><b></b><i></i><span></span><i>P</i>${big ? '<i>W</i><i>D</i><i>L</i>' : ''}<i>+/-</i><u>Pts</u></div>${l.map((c, k) => { const r = Nat.row(c), z = k < 2 ? 'q' : k === 2 ? (th ? (th.includes(GL[i]) ? 'q' : '') : 't') : ''; return `<div class="gr${c === S.club ? ' me' : ''}${r.p ? ' z' + z : ''}"><b>${k + 1}</b>${flagRow(c)}<i>${r.p}</i>${big ? `<i>${r.w}</i><i>${r.d}</i><i>${r.l}</i>` : ''}<i>${r.gf - r.ga > 0 ? '+' : ''}${r.gf - r.ga}</i><u>${r.pts}</u></div>`; }).join('')}${done ? '' : ''}</div>`; },
  home(S, g) {
    const me = S.club, last = this.last, gi = Nat.groupOf(me), news = `<section class="nw"><h4>News</h4><div class="scl">${S.news.slice(0, 14).map((n) => this.nrow(n)).join('')}</div></section>`, path = () => { const l = []; for (let r = 3; r < 8; r++) { const m = S.R[r] && S.R[r].find((q) => q.h === me || q.a === me); if (m) l.push([m.third ? 'Third place' : ROUNDS[r].n, m]); } return l.length && `<h4>Your road</h4><div class="tw2">${l.map(([n, m]) => `<h5>${n}</h5>${this.rrow(m)}`).join('')}</div>`; }, mid = `<section class="mid2">${S.ev < 3 ? this.tbl(gi) : path() || ''}${last ? `<h4>${esc(last.t)}</h4><div class="rs">${last.l.slice(0, 16).map((r) => this.rrow(r)).join('')}</div>` : ''}</section>`;
    if (!g) { this.html(`<section class="nx"><div class="cmp">${S.ev > 2 && S.reach === 2 ? 'Out in the group stage' : `Out in the ${ROUNDS[min(7, S.reach)].n.toLowerCase()}`}<small>${Nat.date()}</small></div><p class="big2">Your tournament is over, but the World Nations Cup goes on. See who lifts the trophy.</p><div class="go3 two"><button class="btn go nav first" data-k="nr" data-nr="1">PLAY THE NEXT ROUND</button><button class="btn nav" data-k="fi" data-fi="1">GO TO THE FINAL</button></div><p class="hint2">${esc(Nat.round().n)} is next.</p></section>${mid}${news}`); this.on('[data-nr]', () => { const t = Nat.round().n, l = Nat.run(); this.last = { t, l }; Nat.save(); this.hub('home'); }); this.on('[data-fi]', () => { Nat.runOut(); this.last = null; Nat.save(); this.hub('home'); }); return; }
    const opp = g.h === me ? g.a : g.h, side = (c) => { const r = S.ev < 3 ? Nat.row(c) : null; return `<div class="nm">${crest(c, 192)}<h3>${esc(clubBy(c).name)}</h3><p>Ranked ${rankOf(c)}</p><p class="fm">${r ? dots(r.f) : ''}</p><p class="rtg">${Math.round(Nat.strength(c).o)}</p></div>`; }, st = Nat.sq(opp).filter(Nat.avail).sort((a, b) => ovr(b) + b.fm - ovr(a) - a.fm)[0], ban = Nat.sq().filter((p) => p.sus), warn = Nat.sq().filter((p) => p.yel && !p.sus), miss = Nat.sq(opp).filter((p) => p.sus), fixed = Nat.fixXI(), tired = S.xi.map((i) => Nat.p(i)).filter((p) => p.en < 0.75);
    const need = S.ev === 2 ? (() => { const r = Nat.row(me); return r.pts >= 6 ? 'You are already through. Rest a few tired legs.' : r.pts >= 4 ? 'A draw is enough to go through.' : r.pts >= 1 ? 'Win, and you should go through.' : 'You have to win tonight.'; })() : g.cup ? 'If it is level after ninety minutes there is extra time, then penalties.' : '';
    this.html(`<section class="nx"><div class="cmp">${esc(this.comp(g))}<small>${Nat.date()} \u00b7 Neutral ground</small></div><div class="vs2">${side(g.h)}<b>v</b>${side(g.a)}</div><ul class="nt">${need ? `<li class="lime">${need}</li>` : ''}${ban.length ? `<li class="wr">Suspended: ${esc(ban.map((p) => p.last).join(', '))}</li>` : ''}${warn.length ? `<li>One booking from a ban: ${esc(warn.map((p) => p.last).join(', '))}</li>` : ''}<li>One to watch: <b>${esc(st.first)}. ${esc(st.last)}</b>, ${ROLEN[st.role].toLowerCase()}, ${ovr(st)}${miss.length ? `. They are without ${esc(miss.map((p) => p.last).join(', '))}` : ''}</li>${tired.length ? `<li class="wr">Tired: ${esc(tired.map((p) => p.last).join(', '))}</li>` : ''}${fixed.length ? `<li>Your side was changed: ${esc(fixed.map(([a, b]) => `${b} for ${a}`).join(', '))}</li>` : ''}</ul>
      <div class="go3"><button class="btn go nav first" data-k="play">PLAY MATCH</button><button class="btn nav" data-k="watch">MANAGE</button><button class="btn nav" data-k="two">TWO PLAYERS</button><button class="btn nav" data-k="sim">SIMULATE</button></div><p class="hint2">Play it yourself, manage from the touchline while your team plays, or get the result now.</p></section>${mid}${news}`);
    const m0 = g.h === me ? 0 : 1; this.on('[data-k=play]', () => this.play('play')); this.on('[data-k=watch]', () => this.play('watch')); this.on('[data-k=sim]', () => this.play('sim')); this.on('[data-k=two]', () => { M.next2 = [clubBy(g.h), clubBy(g.a)]; Sides.open(() => this.hub('home'), (s) => this.play('play', s)); const D = Sides.devs(); if (D[0]) Sides.pos[D[0].dev] = m0 ? 1 : -1; if (D[1]) Sides.pos[D[1].dev] = m0 ? 1 : -1; Sides.draw(); });
  },
  groups(S) {
    const T = Nat.thirds(), any = T.some((r) => r.p); this.html(`<section class="full"><div class="scl"><div class="g12">${GL.split('').map((_, i) => this.tbl(i)).join('')}</div><h4 class="mt">Teams in third place</h4><p class="hint2">The best eight also reach the round of 32: points first, then goal difference, goals, fewest cards and world ranking.</p><div class="t3">${T.map((r, i) => `<div class="gr${r.c === S.club ? ' me' : ''}${any ? (i < 8 ? ' zq' : '') : ''}"><b>${i + 1}</b>${flagRow(r.c)}<i>${GL[Nat.groupOf(r.c)]}</i><i>${r.gf - r.ga > 0 ? '+' : ''}${r.gf - r.ga}</i><i>${r.gf}</i><i>${r.con}</i><u>${r.pts}</u></div>`).join('')}</div><p class="key"><em class="zu"></em>Through to the knock-out rounds &nbsp; Columns for third place: group, goal difference, goals, card points, points. Level teams are split by the matches between them first.</p></div></section>`);
  },
  bracket(S) {
    const C = [[74, 77, 73, 75, 83, 84, 81, 82, 76, 78, 79, 80, 86, 88, 85, 87], [89, 90, 93, 94, 91, 92, 95, 96], [97, 98, 99, 100], [101, 102], [104]], seed = (s) => (s === '3' ? 'Third-placed team' : s[0] === '1' ? `Winner, group ${s[1]}` : `Runner-up, group ${s[1]}`), side = (m, n, t) => { if (m) { const c = t ? m.a : m.h, w = m.w === c; return `<p class="${m.w ? (w ? 'w' : 'l') : ''}${c === S.club ? ' me' : ''}">${flagRow(c)}<b>${m.s ? m.s[t] : ''}${m.p ? `<small>${m.p[t]}</small>` : ''}</b></p>`; } const k = n < 89 ? seed(KO32[n - 73].split(' ')[t]) : `Winner, match ${KOT[n][t]}`; return `<p class="tbd"><span>${k}</span><b></b></p>`; }, tie = (n) => { const m = Nat.match(n); return `<div class="tie${m && (m.h === S.club || m.a === S.club) ? ' mine' : ''}"><i>${n === 104 ? 'Final' : n}${m && m.et ? (m.p ? ' \u00b7 pens' : ' \u00b7 extra time') : ''}</i>${side(m, n, 0)}${side(m, n, 1)}</div>`; };
    const T = Nat.match(103), last = S.R[7] ? 4 : S.R[6] ? 3 : S.R[5] ? 2 : S.R[4] ? 1 : 0; this.html(`<section class="full"><div class="scl brk" id="brk">${C.map((l, i) => `<div class="col"><h4>${ROUNDS[i + 3].n}</h4><div>${l.map(tie).join('')}${i === 4 ? `<div class="tie tp${T && (T.h === S.club || T.a === S.club) ? ' mine' : ''}"><i>Third place</i>${T ? side(T, 103, 0) + side(T, 103, 1) : '<p class="tbd"><span>Loser, match 101</span><b></b></p><p class="tbd"><span>Loser, match 102</span><b></b></p>'}</div>` : ''}</div></div>`).join('')}</div></section>`); const b = $('brk'); if (b && last > 1) b.scrollLeft = (last - 1) * b.scrollWidth / 5;
  },
  players(S) {
    const P0 = S.field.flatMap((c) => Nat.sq(c).map((p) => ({ p, c }))).filter((q) => q.p.st.ap), col = (t, l, f) => `<div><h4>${t}</h4>${l.length ? l.slice(0, 10).map(({ p, c }, i) => `<button class="nav st1${c === S.club ? ' me' : ''}" data-k="${t[0] + t[1]}${p.id}" data-id="${p.id}"><b>${i + 1}</b>${crest(c)}<span>${esc(p.first)}. ${esc(p.last)}</span><u>${f(p)}</u></button>`).join('') : '<p class="none">Nothing yet. The tournament has only just begun.</p>'}</div>`, mn = min(3, max(1, S.ev - 1));
    this.html(`<section class="full"><div class="scl s4">${col('Golden boot', P0.filter((q) => q.p.st.g).sort((a, b) => b.p.st.g - a.p.st.g || b.p.st.as - a.p.st.as || a.p.st.mn - b.p.st.mn), (p) => `${p.st.g}<small>${p.st.as}</small>`)}${col('Best rated', P0.filter((q) => q.p.st.ap >= mn).sort((a, b) => b.p.st.rt / b.p.st.ap - a.p.st.rt / a.p.st.ap), (p) => (p.st.rt / p.st.ap).toFixed(2))}${col('Clean sheets', P0.filter((q) => q.p.role === 'GK' && q.p.st.cs).sort((a, b) => b.p.st.cs - a.p.st.cs || b.p.st.rt / b.p.st.ap - a.p.st.rt / a.p.st.ap), (p) => p.st.cs)}${col('Young players', P0.filter((q) => q.p.age <= 21 && q.p.st.ap >= mn).sort((a, b) => b.p.st.rt / b.p.st.ap - a.p.st.rt / a.p.st.ap), (p) => (p.st.rt / p.st.ap).toFixed(2))}</div><p class="hint2">Level on goals, assists decide the golden boot, then fewer minutes played. The small number is assists. Young players were born in 2005 or later.</p></section>`); this.on('[data-id]', (d) => this.sheet(+d.id));
  },
  rules(S) {
    const B = [['Format', 'Forty-eight teams in twelve groups of four. Three points for a win, one for a draw. The top two in each group and the eight best third-placed teams reach the round of 32.'], ['Level on points', 'The matches between the level teams come first: points, then goal difference, then goals. After that all group matches count: goal difference, goals, fewest cards, and finally the world ranking.'], ['Knock-out rounds', 'Level after ninety minutes means extra time: two periods of 15 minutes, with the players staying on the pitch. Still level, and it goes to penalties. One toss picks the goal, another decides who chooses to go first.'], ['Substitutions', 'Five changes in no more than three stoppages. Half time does not count as one. Extra time gives you one more change and one more stoppage. A head injury brings a free change, and the other side gets an extra one too.'], ['Cards', 'Two bookings in different matches mean a one-match ban. So does a red card, sometimes with another match on top. Single bookings are wiped after the group stage and after the quarter-finals.'], ['Card points', 'Booking: minus 1. Two bookings in one match: minus 3. Straight red: minus 4. Booking and then a straight red: minus 5.'], ['Squads', 'You name 23 to 26 players, at least three of them goalkeepers, with shirts 1 to 26. Eleven start and everyone else who is available can sit on the bench.'], ['Warm nights', 'When it is hot the referee allows a cooling break in each half.'], ['Awards', 'Golden, silver and bronze boot and ball, the golden glove, best young player and the fair play award.']];
    this.html(`<section class="full rl"><div class="scl"><div class="rgrid">${B.map(([h, t]) => `<div><h4>${h}</h4><p>${t}</p></div>`).join('')}</div></div></section><section class="of2"><div class="opts" id="ofo"></div><button class="btn go nav first" data-k="sv" data-s="1">SAVE AND EXIT</button><button class="btn nav" data-k="se" data-e="1">SETTINGS</button><button class="btn nav" data-k="nt" data-n="1">NEW TOURNAMENT</button><p class="hint2">Everything saves by itself in this browser, as you go.</p></section>`);
    steppers($('ofo'), [{ label: 'Difficulty', opts: DIFFS.map((d, i) => [i, d.name]), get: () => S.diff, set: (v) => { S.diff = v; } }, { label: 'Match length', opts: LENGTHS, get: () => S.mins, set: (v) => { S.mins = v; } }]); [...$('ofo').children].forEach((e, i) => { e.dataset.k = 'oo' + i; }); this.on('[data-s]', () => this.leave()); this.on('[data-e]', () => Menu.settings('g', 'hub')); this.on('[data-n]', (d, e) => { if (!d.sure) { d.sure = 1; e.textContent = 'PRESS AGAIN, THIS ONE IS LOST'; return; } Nat.wipe(); this.create(); });
  },
  leave() { if (Nat.save()) toast('Tournament saved'); else toast('This browser would not save. Private windows often block it.'); Game.menu(); },

  /* Medals and awards once the final has been played. */
  awards(S) {
    const o = S.over, nm = (c) => clubBy(c).name, P1 = (q, f) => { if (!q) return ''; const p = Nat.p(q[0]); return `<button class="nav aw${q[1] === S.club ? ' me' : ''}" data-k="a${q[0]}" data-id="${q[0]}"><div class="fc">${Face.img(p, q[1])}</div><span>${esc(p.first)}. ${esc(p.last)}<small>${esc(nm(q[1]))}</small></span><u>${f(q)}</u></button>`; }, W = o.gold === S.club, pod = [['silver', o.silver, 2], ['gold', o.gold, 1], ['bronze', o.bronze, 3]];
    this.html(`<section class="rv"><h2>${W ? 'CHAMPIONS OF THE WORLD' : `${esc(nm(o.gold)).toUpperCase()} WIN THE CUP`}</h2><p class="big2">Final: ${esc(nm(o.gold))} beat ${esc(nm(o.silver))} ${max(...o.score)}-${min(...o.score)}${o.p ? `, ${max(...o.p)}-${min(...o.p)} on penalties` : o.et ? ' after extra time' : ''}. You were asked to: ${esc(S.goal.t.toLowerCase())}. <b class="${o.ok ? 'lime' : 'wr'}">${o.ok ? 'Done.' : 'Not this time.'}</b></p><div class="pod">${pod.map(([m, c, n]) => `<div class="${m}${c === S.club ? ' me' : ''}">${crest(c, 192)}<b>${esc(nm(c))}</b><i>${n}</i></div>`).join('')}</div><p class="hint2">Fair play award: <b>${esc(nm(o.fair[0]))}</b>, ${o.fair[1]} points. Your record: ${S.tally.w} won, ${S.tally.d} drawn, ${S.tally.l} lost.</p><div class="two2"><button class="btn go nav first" data-k="nt" data-n="1">NEW TOURNAMENT</button><button class="btn nav" data-k="sv" data-s="1">SAVE AND EXIT</button></div></section>
      <section class="ct"><div class="scl"><h4>Golden, silver and bronze ball</h4>${o.ball.map((q) => P1(q, (r) => r[4].toFixed(2))).join('')}<h4>Golden, silver and bronze boot</h4>${o.boot.map((q) => P1(q, (r) => `${r[2]}<small>${r[3]}</small>`)).join('')}<h4>Golden glove</h4>${P1(o.glove, (r) => `${r[5]}<small>clean sheets</small>`)}<h4>Best young player</h4>${P1(o.young, (r) => r[4].toFixed(2))}</div></section>`); this.on('[data-id]', (d) => this.sheet(+d.id)); this.on('[data-n]', () => { this.create(); }); this.on('[data-s]', () => this.leave());
  },

  /* ---- Player card: a look, not a deal ---- */
  sheet(id) { const p = Nat.p(id); if (!p) return; const code = Nat.S.field.find((c) => id >= 1e5 && NATS[floor((id - 1e5) / 100)].code === c) || Nat.S.club; this.pc = { p, code }; this.drawSheet(); Menu.show('psheet'); }, hint: 'Pick two players to swap them. Press i to read about a player.',
  drawSheet() {
    const { p, code } = this.pc, n = p.role === 'GK' ? [6, 5, 2, 0] : [0, 1, 2, 3, 4, 5], st = p.st; $('pscard').innerHTML = `<div class="pcrd" style="--c:${hudCol(clubBy(code).home.a)}"><div class="pt">${Face.img(p, code, 1)}<b>${ovr(p)}</b><i>${p.role}</i>${crest(code)}</div><h3>${esc(p.first)}. ${esc(p.last)}</h3><p>${ROLEN[p.role]} \u00b7 ${p.age}</p><p>${esc(clubBy(code).name)}${p.num ? `, number ${p.num}` : ''}</p></div>`;
    $('psbars').innerHTML = `${n.map((i) => `<div class="at"><span>${ATTR[i]}</span><i class="en"><u style="width:${p.at[i]}%;background:${p.at[i] > 82 ? '#7fe04a' : p.at[i] > 68 ? '#c8ff3a' : p.at[i] > 54 ? '#ffd23f' : '#ff8a57'}"></u></i><b>${p.at[i]}</b></div>`).join('')}<dl><dt>Plays for</dt><dd>${esc(clubBy(p.cl).name)}</dd><dt>For his country</dt><dd>${plural(p.caps + st.ap, 'cap')}, ${plural(p.ig + st.g, 'goal')}</dd><dt>This tournament</dt><dd>${st.ap ? `${plural(st.ap, 'match').replace('matchs', 'matches')}, ${plural(st.g, 'goal')}, ${plural(st.as, 'assist')}, ${(st.rt / st.ap).toFixed(2)}` : 'Not played yet'}</dd>${p.sus ? '<dt>Cards</dt><dd class="wr">Suspended for the next match</dd>' : p.yel ? '<dt>Cards</dt><dd class="wr">One more booking means a ban</dd>' : ''}</dl>`; $('psact').innerHTML = ''; text($('psmsg'), ''); $('psbars').parentNode.classList.add('two'); $('bPsBack').focus({ preventScroll: true });
  },

  /* ---- Match day ---- */
  play(how, seats) {
    if (this.busy) return; const S = Nat.S, g = this.nextG = Nat.next(); if (!g) return; this.g = g; const me = g.h === S.club ? 0 : 1; Nat.fixXI(); if (S.xi.some((i) => !Nat.avail(Nat.p(i)))) { toast('You do not have eleven available players.'); return; } if (how === 'sim') { this.finish(Nat.sim(g.h, g.a, { neutral: true, ko: g.cup, et: g.cup })); return; }
    const L = [g.h, g.a].map((c) => (c === S.club ? Nat.mySide() : Nat.lineup(c))), tac = [g.h, g.a].map((c) => (c === S.club ? { press: S.press, ment: S.ment } : {})), heat = chance(0.32); let live = null;
    /* The last two matches of a group kick off together, so goals from the other one come in while you play. */
    if (S.ev === 2) { const m = S.R[2].find((q) => q.g === g.m.g && q !== g.m); if (m && !m.s) { const r = Nat.sim1(m, false); S.pre = { h: m.h, a: m.a, r }; live = { h: m.h, a: m.a, s: [0, 0], ev: r.ev.map((e) => [min(e.m, 93), e.t]) }; } }
    this.hold = L; Nat.save(); Game.start({ mode: 11, home: CLUBS.indexOf(clubBy(g.h)), away: CLUBS.indexOf(clubBy(g.a)), mins: S.mins, diff: S.diff, formH: L[0].form, formA: L[1].form, sqH: Nat.toMatch(L[0]), sqA: Nat.toMatch(L[1]), tacH: tac[0], tacA: tac[1], seats: how === 'watch' ? [] : seats || [{ team: me }], mgr: me, knock: g.cup ? 'et' : null, heat, rain: !heat && chance(0.2), comp: { title: S_TITLE(g), sub: Nat.date(), nat: true, cup: g.cup, k: g.m.third ? 'third' : Nat.round().k, live }, done: (o) => this.after(o) });
  },
  finish(r) {
    const S = Nat.S, g = this.g, me = g.h === S.club ? 0 : 1, t = this.comp(g), l = Nat.run(g.e, g, r); this.nextG = null; const same = (q) => (q.my ? 2 : 0) + (q.g !== undefined && q.g === g.m.g ? 1 : 0); l.sort((a, b) => same(b) - same(a)); this.last = { t: g.cup ? g.name : `Matchday ${g.e.r + 1}`, l }; Live.clear(); this.res = { g, r, t, l, pos0: 0, pos: 0 }; Nat.save(); const show = () => this.result(), gold = g.m.n === 104 && g.m.w === S.club, br = g.m.n === 103 && g.m.w === S.club;
    if ((gold || br) && Gfx.ready && (Game.st === 'stats' || Game.st === 'pause')) Game.ceremony({ mine: me, trophy: gold ? { title: 'World Nations Cup', head: 'CHAMPIONS OF THE WORLD', sub: '2026', metal: 'world', world: true } : { title: 'World Nations Cup', head: 'THIRD PLACE', sub: 'Bronze medal', metal: 'bronze', small: true }, done: show }); else show();
  },
  /* What the final whistle means, before the round has been settled: for the commentator. */
  fate() {
    const S = Nat.S, g = this.g; if (!g) return null; const me = g.h === S.club ? 0 : 1; if (g.cup) { const w = winner(); if (w < 0 || g.m.n > 102) return null; return w === me ? 'progress' : g.e.r === 6 ? null : 'knocked'; } if (g.e.r !== 2 || !S.pre) return null;
    const o = S.R[2].find((q) => q.g === g.m.g && q !== g.m), a = [g.m.s, o.s, g.m.con, o.con]; g.m.s = M.score.slice(); g.m.con = [0, 0]; o.s = S.pre.r.s; o.con = [0, 0]; const pos = Nat.ranked(g.m.g).indexOf(S.club); [g.m.s, o.s, g.m.con, o.con] = a; for (const m of [g.m, o]) if (!m.s) { delete m.s; delete m.con; } return pos === 0 ? 'topgroup' : pos === 1 ? 'through2' : pos === 3 ? 'knocked' : null;
  },
  result() { Object.getPrototypeOf(Nats).result.call(this); const { g } = this.res, S = Nat.S, w = g.m.w === S.club; text($('rpos'), g.cup ? (g.m.n === 104 ? (w ? 'You are champions of the world.' : 'So close. The silver medal is yours.') : g.m.n === 103 ? (w ? 'The bronze medal is yours.' : 'You finish fourth.') : w ? `You are through to the ${ROUNDS[g.e.r + 1].n.toLowerCase()}.` : g.e.r === 6 ? 'You will play for the bronze medal.' : 'You are out of the tournament.') : g.e.r === 2 ? (S.alive ? `You finish ${ordinal(S.pos)} in Group ${GL[g.m.g]} and go through.` : `You finish ${ordinal(S.pos)} in Group ${GL[g.m.g]} and go home.`) : `You are ${ordinal(Nat.place())} in Group ${GL[g.m.g]}.`); },
});
/* The screens currently in use: club career or national team. */
let UI = Career;
/* Scores from the other match in your group, as they happen. */
function otherGround() {
  const c = M.comp && M.comp.live; if (!c || M.state !== 'play') return; const m = M.clock / 60; for (const e of c.ev) if (!e[2] && m >= e[0]) { e[2] = 1; c.s[e[1]]++; toast(`Also in your group: ${clubBy(c.h).name} ${c.s[0]}-${c.s[1]} ${clubBy(c.a).name}`, 3600); }
}
/* ============================================================
   17. GAME FLOW & MAIN LOOP
   ============================================================ */
const load = { async tick(t, f) { text($('ltxt'), t); $('lbar').style.width = `${Math.round(4 + f * 96)}%`; await new Promise((r) => { let d = 0; const g = () => { if (!d) { d = 1; r(); } }; requestAnimationFrame(() => setTimeout(g, 0)); setTimeout(g, 120); }); }, show() { $('load').classList.remove('off'); }, hide() { $('load').classList.add('off'); } };
const FX = { goal: 0, goalT: 0, fk: null, shot: null, rb: { x: 0, y: BR, z: 0, q: [0, 0, 0, 1], inGoal: 0 }, dip: 0, slow: 1 };
/* Controllers do not count as activity, so without this the screen would dim or lock in the middle of a match. */
const Wake = { l: null, async on() { try { if (!this.l && navigator.wakeLock) { this.l = await navigator.wakeLock.request('screen'); this.l.addEventListener('release', () => { this.l = null; }); } } catch (e) { /* needs https, or battery saver said no */ } }, off() { if (this.l) this.l.release().catch(() => {}); this.l = null; } };
const Game = {
  st: 'boot', t: 0, conf: null,
  async build() { load.show(); await buildGfx((t, f) => load.tick(t, f)); HUD.setup(); Replay.init(); Cam.cut = true; Menu.dirty = false; },
  set(st) { this.st = st; this.t = 0; const b = document.body.classList; b.toggle('playing', ['play', 'pause', 'replay', 'intro', 'scene'].includes(st)); b.toggle('scene', st === 'scene'); b.toggle('replay', st === 'replay'); b.toggle('intro', st === 'intro'); b.toggle('cup', st === 'trophy'); b.toggle('hub', st === 'hub'); b.toggle('watch', !M.seats.length && M.mgr !== undefined && st !== 'menu'); if (st !== 'play' && st !== 'replay' && st !== 'pause') this.pace(1); b.toggle('tseat', M.seats.length > 1 && M.seats.some((s) => s.dev === 'touch')); if (st !== 'play') b.remove('scored'); Snd.stage(st); },
  demo() { Scene.stop(); M.next2 = null; newMatch({ mode: CFG.mode, home: CFG.home, away: CFG.away, mins: 10, diff: 3, formH: CFG.formH, formA: CFG.formA, user: -1, rain: CFG.rain }); cpuSet(M.sp); },
  async menu() { Wake.off(); Com.hush(); this.conf = null; if (this.st !== 'boot') load.show(); this.demo(); await this.build(); this.set('menu'); Menu.main(); await Vault.restore(); Menu.home(); load.hide(); dispatchEvent(new Event('fl-ready')); if (this.keen) this.warm(); },
  /* Anyone who leaves the front page is about to play, so the crowd and the commentary are fetched then. */
  warm() { this.keen = true; Snd.fetch(); Com.load(); },
  /* Everything that can start a match goes through one description: who, where, how long, who is holding the controllers, and what happens afterwards. */
  quick(seats) { return { mode: CFG.mode, home: CFG.home, away: CFG.away, mins: CFG.mins, diff: CFG.diff, formH: CFG.formH, formA: CFG.formA, seats: seats || (CFG.side < 0 ? [] : [{ team: CFG.side }]), knock: { pens: 'pens', et: 'et' }[CFG.ends] || null, rain: CFG.rain }; },
  async start(c) {
    if (this.busy) return; this.busy = true; this.conf = c = c || this.conf || this.quick(); Wake.on(); Snd.start(); saveCfg(); Menu.show(null); load.show(); await load.tick('Walking out of the tunnel', 0.04); Scene.stop(); newMatch(c); const R = c.resume; if (R) { Live.apply(R); delete c.resume; } else Live.clear(); await this.build(); Com.reset(); if (R) { this.lined = false; this.ii = 1; this.live(); HUD.score(); if (['half', 'full', 'et', 'et2'].includes(M.state)) this.stats(M.state === 'et2' ? 'et' : M.state); else { HUD.banner('MATCH RESUMED', Live.text({ ...R, conf: c }), 2600); this.tipped = true; } } else { this.set('intro'); this.intro(0); } load.hide(); this.busy = false;
    if (IS_TOUCH && document.documentElement.requestFullscreen && !document.fullscreenElement) { try { await document.documentElement.requestFullscreen({ navigationUI: 'hide' }); if (screen.orientation && screen.orientation.lock) await screen.orientation.lock('landscape'); } catch (e) { /* the browser decides */ } }
  },
  intro(i) {
    this.ii = i; this.t = 0; Cam.cut = true; const l = $('lineup'), C = M.comp; if (i === 0) { text(l.querySelector('h2'), `${M.teams[0].club.name} v ${M.teams[1].club.name}`); text(l.querySelector('p'), C ? C.title.toUpperCase() : 'FLOODLIGHT STADIUM \u00b7 KICK-OFF 20:00'); text(l.querySelector('small'), `${C ? C.sub + ' \u00b7 ' : ''}${M.rain ? 'Rain, slick surface' : 'Clear night, damp surface'} \u00b7 ${M.mins} minute match \u00b7 ${DIFFS[M.diff].name}`); l.querySelector('img').src = crestURL(M.teams[0].club, 192); }
    else { const T = mgrTeam(); Cam.who = T.id; this.lineUp(T); l.querySelector('img').src = crestURL(T.club, 192); text(l.querySelector('p'), `STARTING ${M.mode === 7 ? 'SEVEN' : 'ELEVEN'} \u00b7 ${T.form}`); text(l.querySelector('h2'), T.club.name); text(l.querySelector('small'), T.players.map((p) => `${p.num} ${p.name}`).join('   ')); } HUD.skip();
  },
  lineUp(T) {                                               // one team shoulder to shoulder facing the main stand, the other out of shot
    const n = T.players.length; T.players.forEach((p, i) => { put(p, LINE.x + (i - (n - 1) / 2) * LINE.dx, LINE.z, 0); p.an = null; }); for (const p of M.teams[1 - T.id].players) put(p, p.x * 0.4, -14 - (p.i % 3) * 2, 0); Object.assign(M.ref, { x: LINE.x - (n / 2 + 0.6) * LINE.dx, z: LINE.z, h: 0, vx: 0, vz: 0 }); ball.set(LINE.x - (n / 2 + 0.6) * LINE.dx, BR, LINE.z + 0.55); this.lined = true; Object.assign(LOOK, { on: true, x: LINE.x, y: 2.4, z: LINE.z + 26 });
  },
  live() { if (this.lined) { this.lined = false; LOOK.on = false; for (const p of M.players) p.an = null; setupSet({ type: 'kickoff', team: M.first, x: 0, z: 0 }); } this.set('play'); Com.begin(); Cam.cut = true; if (!M.demo && !this.tipped) { this.tipped = true; setTimeout(() => { if (this.st === 'play' && M.state === 'play') this.tips(); else this.tipped = false; }, 2600); } },
  tips() { if (M.seats.length > 1) return; const k = HUD.labels(); if (HUD.tch(M.seats[0])) HUD.hint([['', 'Hold a button for more power, slide SHOOT to curl or chip']], 7000); else HUD.hint([[k.pass, 'Pass'], [k.through, 'Through'], [k.lob, 'Lob'], [k.shoot, 'Shoot'], [k.run, 'Sprint'], [k.m2, 'Switch']], 9000); },
  key() { if (this.st === 'play') return false; if (this.st === 'intro' || this.st === 'replay' || this.st === 'trophy' || this.st === 'scene') this.skip(); return true; },
  skip() { if (this.st === 'scene') { if (this.t > 0.5) { FX.dip = 1; Scene.finish(); } return true; } if (this.st === 'trophy') { if (this.t > 1.5) this.endCeremony(); return true; } if (this.st === 'intro') { this.live(); return true; } if (this.st === 'replay') { if (this.rt > 0.3) this.endReplay(); return true; } if (this.st === 'play' && M.state === 'goal' && M.stateT > 1.4) { this.beginReplay(true); return true; } return false; },
  pause() { if (this.st === 'play') { Com.hush(); dropCharges(); this.set('pause'); Menu.pause(); Menu.show('pause'); } else if (this.st === 'scene') this.skip(); else if (Menu.cur) Menu.back(); },
  async resume() { Menu.show(null); if (Menu.dirty) { const s = this.st; await this.build(); load.hide(); this.st = s; } this.set('play'); },
  cycleCam() { if (this.st !== 'play') return; CFG.cam = (CFG.cam + 1) % 3; saveCfg(); Cam.cut = true; HUD.banner(CAMS[CFG.cam], 'Camera', 1100); },
  formation(T, f) { reshape(T, f); },
  beginReplay(skip) {
    const g = M.lastGoal, [r0, r1] = Replay.range(), s = FX.shot && this.goalAt - FX.shot.t < 4 ? FX.shot : { t: this.goalAt - 1.3, x: ball.x - sign(ball.x) * 16, z: ball.z * 0.5 }; $('gline').classList.remove('on'); if (skip || r1 - r0 < 1.6 || !g) { this.wipe(() => { FX.goal = 0; Replay.clear(); afterGoal(); this.set('play'); Cam.cut = true; }); return; }
    this.wipe(() => { const gx = sign(this.goalX) * P.L / 2; M.state = 'replay'; this.set('replay'); HUD.skip(); this.rt = 0; this.seg = 0; this.src = s; this.gx = gx; this.segs = [{ a: max(r0, s.t - 1.15, this.goalAt - 3.4), b: min(r1, this.goalAt + 0.75), v: 0.42, m: 'replayA' }, { a: max(r0, this.goalAt - 0.62), b: min(r1, this.goalAt + 1.15), v: 0.3, m: 'replayB' }]; this.ts = this.segs[0].a; this.resetNets(); Gfx.trail.clear(); Cam.cut = true; Com.replay(false); });
  },
  resetNets() { for (const n of Gfx.st.goals.nets) { n.pos.set(n.rest); n.prev.set(n.rest); n.awake = 1.2; n.dirty = true; } },
  endReplay() { if (this.ending) return; this.ending = true; this.wipe(() => { this.ending = false; FX.goal = 0; Replay.clear(); this.resetNets(); Gfx.trail.clear(); afterGoal(); this.set('play'); Cam.cut = true; }); },
  wipe(fn) { if (this.wp) { return; } this.wp = true; const w = $('wipe'); w.querySelector('b').textContent = this.st === 'replay' || M.state === 'replay' ? 'LIVE' : 'REPLAY'; w.classList.remove('go'); void w.offsetWidth; w.classList.add('go'); setTimeout(() => { this.wp = false; fn(); }, 360); setTimeout(() => w.classList.remove('go'), 900); },
  /* The whistle has gone: play the scene for it, then move on. With scenes switched off, or the match on fast forward, only the first live moment is shown. */
  scene(kind, end) { FX.slow = 1; if (kind === 'full') FX.goalT = max(0, winner()); this.set('scene'); HUD.hint(null); HUD.skip(); Scene.start(kind, end, CFG.scenes === false || this.fast); this.fast = false; Live.save(); },
  period(kind) { this.fast = this.speed > 1; this.scene(kind, () => { if (kind === 'et2') this.kick(); else this.stats(kind); }); },
  kick() { Com.hush(); Menu.show(null); Replay.clear(); FX.dip = 1; Scene.stop(); nextHalf(); this.live(); },
  stats(kind) { this.set('stats'); Scene.ambient(kind === 'full' ? 'full' : 'half', !Scene.on); if (kind === 'full' && !(this.conf && this.conf.done)) Live.clear(); else Live.save(); document.body.classList.remove('playing'); HUD.stats({ half: 'HALF TIME', et: 'EXTRA TIME TO COME' }[kind] || (M.pso ? 'AFTER PENALTIES' : isET() ? 'AFTER EXTRA TIME' : 'FULL TIME')); const c = this.conf, end = kind === 'full'; text($('bNext'), end ? (c && c.done ? 'CONTINUE' : 'PLAY AGAIN') : kind === 'et' ? 'START EXTRA TIME' : 'SECOND HALF'); $('bEnd').hidden = !!(c && c.done); $('bTeam2').hidden = end; this.kind = kind; Menu.show('stats'); },
  next() { if (this.kind !== 'full') { Com.hush(); Menu.show(null); Replay.clear(); M.brk = true; for (const T of M.teams) runSubs(T); if (CFG.scenes === false) { this.kick(); return; } FX.dip = 1; this.scene('resume', () => this.kick()); } else if (this.conf && this.conf.done) this.finish(); else this.start(); },
  /* Speed control for managing from the touchline. */
  speed: 1, pace(n) { this.speed = n || (this.speed >= 4 ? 1 : this.speed * 2); text($('bSpd'), `${this.speed}\u00d7 speed`); if (this.speed > 1) Com.hush(); },
  sheet() { if (this.st !== 'play') return; this.pause(); Team.from = 'pause'; Team.open(); },
  finish(o) { Scene.stop(); const c = this.conf; Com.hush(); Wake.off(); if (c && c.done) c.done(o || {}); if (this.conf === c) this.conf = null; },
  quit() { if (M.comp) this.finish({ forfeit: true }); else { Live.clear(); this.menu(); } },

  /* ---- Lifting the trophy: the squad in front of the main stand, the captain with the cup over his head ---- */
  ceremony(c) {
    Scene.stop(); this.conf = c; Menu.show(null); this.set('trophy'); const T = M.teams[c.mine], L = T.players.filter((p) => !p.out), cap = captainOf(T), z0 = 9; Cam.who = T.id; let k = 0; M.state = 'idle'; M.pso = null; HUD.pso(); M.sp = { type: 'throwin', T, taker: cap, x: 0, z: z0 };
    for (const p of M.teams[1 - T.id].players) { const u = p.i * 0.618 % 1, v = p.i * 0.382 % 1; put(p, -7 - u * 27, -5 - v * 20, atan2(7 + u * 27, 14 + v * 20) + rand(-1.4, 1.4)); if (p.i % 3 !== 1) p.act = { k: 'clip', c: ['clap', 'cover', 'wait', 'sit', 'upset'][p.i % 5], t: rnd() * 2, D: 0, still: true, look: 0 }; } for (const p of [M.ref, ...M.lines]) Object.assign(p, { x: 40, z: -25, vx: 0, vz: 0 }); for (const p of L) { if (p === cap) { put(p, 0, z0, 0); continue; } const r = k < 6 ? 0 : 1, n = r ? k - 6 : k, q = (n % 2 ? 1 : -1) * (0.95 + floor(n / 2) * 0.86 + r * 0.05); put(p, q, z0 - 0.35 - r * 1.05 - abs(q) * 0.12, clamp(-q * 0.1, -0.5, 0.5)); p.act = { k: 'celebrate', t: rnd() * 2, D: 99, style: 2, cx: p.x, cz: p.z }; k++; }
    for (const p of M.players) p.an = null; ball.owner = null; ball.held = cap; if (c.trophy.small) { ball.held = null; ball.set(0, BR, 40); cap.act = { k: 'clip', c: 'joy', t: 0, D: 0, look: 0 }; } else { Gfx.ball.visible = false; Gfx.cup = buildCup(Gfx.scene, c.trophy.metal, T.kit); } const l = $('lineup'); l.querySelector('img').src = crestURL(T.club, 192); text(l.querySelector('p'), c.trophy.title.toUpperCase()); text(l.querySelector('h2'), c.trophy.head || 'CHAMPIONS'); text(l.querySelector('small'), `${T.club.name} \u00b7 ${c.trophy.sub}`); HUD.skip(); Object.assign(LOOK, { on: true, x: 0, y: 2.6, z: z0 + 24 }); FX.goal = 1; FX.goalT = T.id; Cam.cut = true;
    if (Snd.ready) { Snd.burst('goal', 1.5); setTimeout(() => Snd.burst('goal', 1.2, { rate: 0.94 }), 1500); setTimeout(() => Snd.burst('goal', 1, { rate: 0.9 }), 5200); } const vo = c.trophy.world ? 'worldwin' : c.trophy.league ? 'champions' : 'cupwin'; if (!c.trophy.small) Com.say('L_' + vo, { pri: 5, wait: 0.9, ttl: 4 }); if (!c.trophy.small) Com.say('C_' + vo, { pri: 2, wait: 3.4, ttl: 7 });
  },
  endCeremony() { LOOK.on = false; ball.held = null; Gfx.ball.visible = true; M.sp = null; FX.goal = 0; this.finish(); },
};
Bus.on('goal', (e) => { if (Game.st === 'menu') { return; } Game.goalAt = M.t; Game.goalX = ball.x; FX.goalT = e.g.team; FX.goal = 1; HUD.goal(e.g); HUD.hint(null); document.body.classList.add('scored'); rumble(1, 1, 500); Cam.shake = max(Cam.shake, 0.4); FX.slow = 0.35; });
Bus.on('kick', (e) => { const p = e.power, big = e.type === 'shot' && p > 0.86; if (e.type === 'shot' || e.type === 'head') FX.shot = { t: M.t, x: e.x, z: e.z, p: e.p }; if (!Gfx.par) return; const s = sin(e.p.h), c = cos(e.p.h); if (e.y < 0.4) { Gfx.par.burst(e.x, 0.05, e.z, floor(3 + p * 16), 0, 1.4 + p * 2, 1.1 + p * 2.2, s * p * 3, c * p * 3); Gfx.par.burst(e.x, 0.05, e.z, floor(p * 14 * (M.rain ? 2.2 : 1)), 2, 1.6 + p * 2.4, 0.9 + p * 1.8, s * p * 5, c * p * 5); } if (big) { Gfx.rad = 0.17 * (p - 0.8) * 5; Cam.shake = max(Cam.shake, 0.2); } const q = seatOf(e.p); if (q) rumble(p * 0.7, p, 60 + p * 120, q); });
Bus.on('bounce', (e) => { if (!Gfx.par || e.v < 2.2) return; const ln = lineDist(e.x, e.z) < 0.2; Gfx.par.burst(e.x, 0.04, e.z, min(14, floor(e.v * 1.2)), M.rain ? 2 : 0, 1.2, 0.5 + e.v * 0.2); if (ln) Gfx.par.burst(e.x, 0.05, e.z, 7, 1, 0.7, 0.5); });
Bus.on('slide', (e) => { FX.slide = e.p; }); Bus.on('dive', (e) => { if (Gfx.par) Gfx.par.burst(e.p.x, 0.1, e.p.z, 8, 0, 1.6, 1.4); });
Bus.on('post', (e) => { Cam.shake = max(Cam.shake, clamp(e.v / 24, 0.3, 0.8)); rumble(1, 0.6, 180); }); Bus.on('net', (e) => { const n = Gfx.st && Gfx.st.goals.nets[e.side > 0 ? 1 : 0]; if (n) n.kick(e.x, e.y, e.z, e.v); }); Bus.on('tackle', (e) => { const q = seatOf(e.p); if (q) rumble(0.5, 0.2, 90, q); }); Bus.on('save', (e) => { if (e.v > 14 && Gfx.par) Gfx.par.burst(e.x, e.y, e.z, 12, 2, 2.2, 1.2); });
Bus.on('award', (e) => { if (Game.st !== 'play') return; const n = M.teams[e.team].club.name; if (e.label === 'FOUL') { if (!M.cardK) HUD.banner('FREE KICK', n, 1500); } else HUD.banner(e.label, e.label === 'OFFSIDE' ? M.teams[1 - e.team].club.name : n, e.label === 'PENALTY' ? 2200 : 1200); });
Bus.on('card', (e) => { if (Game.st === 'play') HUD.banner(e.p.name.toUpperCase(), e.card === 'red' ? 'Sent off' : 'Booked', 2400, e.card); }); Bus.on('added', (e) => { if (Game.st === 'play') HUD.banner(`+${e.n}`, e.n > 1 ? 'Minutes added' : 'Minute added', 1800); });
Bus.on('cut', () => { FX.dip = 1; Cam.cut = true; if (Gfx.trail) Gfx.trail.clear(); });
Bus.on('setpiece', (e) => {
  FX.fk = null; document.body.classList.remove('scored'); if (Game.st !== 'play' || M.demo) { HUD.hint(null); return; } const q = seatOf(e.taker), pen = e.type === 'penalty', k = HUD.labels(q || M.seats[0]), tch = HUD.tch(q || M.seats[0]), gd = M.sp ? M.sp.gd : 99, dive = pen && seatOf(other(e.T).players[0]); Cam.cut = true; const T2 = tch ? { pass: '', lob: '', shoot: '' } : k;
  if (!q) { HUD.hint(dive ? [['', 'Push the stick to choose your dive']] : null, 5000); return; } if (e.type === 'kickoff') { HUD.hint([[T2.pass, tch ? 'PASS to kick off' : 'Kick off']], 5000); return; }
  const l = { throwin: [[T2.pass, tch ? 'Aim, then PASS to throw' : 'Throw']], corner: [[T2.lob, tch ? 'LOB to cross' : 'Cross'], [T2.pass, tch ? 'PASS short' : 'Short']], goalkick: [[T2.pass, tch ? 'PASS short' : 'Short'], [T2.lob, tch ? 'LOB long' : 'Long']], freekick: gd < 34 * P.k ? [[T2.shoot, tch ? 'Hold SHOOT, stick aims' : 'Shoot, stick aims'], [T2.lob, tch ? 'LOB to cross' : 'Cross'], [T2.pass, tch ? 'PASS' : 'Pass']] : [[T2.pass, tch ? 'PASS' : 'Pass'], [T2.lob, tch ? 'LOB' : 'Long ball']], penalty: [[T2.shoot, tch ? 'Stick aims, hold SHOOT' : 'Stick aims, hold for power']] }[e.type] || null; if (l && dive) l.push(['', 'Keeper: stick picks a side']); HUD.hint(l, 9000);
});
Bus.on('sub', (e) => { reskin(e.on); if (Game.st === 'play') HUD.sub(e); });
Bus.on('pso', (e) => { if (Game.st === 'menu') return; HUD.pso(); if (e.start) { if (CFG.scenes === false || Game.speed > 1 || Game.st !== 'play') HUD.banner('PENALTIES', `${M.teams[M.pso.first].club.name} go first`, 2400); else Game.scene('toss', () => { FX.dip = 1; Scene.stop(); M.stateT = 9; Game.set('play'); Cam.cut = true; }); return; } const n = M.teams[e.team]; if (e.win >= 0) HUD.banner(M.teams[e.win].club.name.toUpperCase(), 'Win the shoot-out', 3200); else HUD.banner(e.ok ? 'SCORED' : 'MISSED', n.club.name, 1500); if (Snd.ready) if (e.ok) Fans.for(M.teams[e.team], 'surge', 1.25); else Snd.burst('ooh', 1.1); });
Bus.on('halftime', () => { if (Game.st === 'menu') { nextHalf(); cpuSet(M.sp); } else Game.period('half'); }); Bus.on('extratime', () => Game.period('et')); Bus.on('ethalf', () => Game.period('et2'));
Bus.on('fulltime', () => { if (Game.st === 'menu') { M.state = 'idle'; Game.demo(); for (const p of M.players) reskin(p); } else Game.period('full'); });
Bus.on('cooling', () => { if (Game.st !== 'play') return; if (CFG.scenes === false || Game.speed > 1) { HUD.banner('COOLING BREAK', 'A quick drink, then play goes on', 1800); return; } Game.scene('cool', () => { FX.dip = 1; Scene.stop(); coolEnd(); Game.set('play'); Cam.cut = true; }); });
let postAt = -9; Bus.on('post', () => { postAt = M.t; });
Bus.on('goal', (e) => { if (Game.st !== 'play') return; if (M.t - postAt < 0.7) { HUD.tech('GOAL-LINE TECHNOLOGY', 'The whole ball is over the line', 2600, 900); if (Com.live()) Com.say('L_glt', { pri: 3, wait: 2, ttl: 4 }); } else if (!e.g.og && M.lastPassT && M.t - M.lastPassT < 3.2 && chance(0.22)) { HUD.tech('VAR', 'Checking for offside', 1900, 700); setTimeout(() => { if (M.state === 'goal' || M.state === 'replay') HUD.tech('VAR', 'Onside. The goal stands', 2200, 0); }, 2700); if (Com.live() && chance(0.6)) Com.say('=L_var_0', { pri: 2, wait: 4.2, ttl: 3 }); } });
Bus.on('award', (e) => { if (Game.st === 'play' && e.label === 'PENALTY') { HUD.tech('VAR', 'Checking the penalty', 1200, 500); setTimeout(() => { if (Game.st === 'play') HUD.tech('VAR', 'Check complete. Penalty', 1800, 0); }, 1800); } });
Bus.on('headinjury', (e) => { if (Game.st === 'play') HUD.banner('HEAD INJURY', `${e.p.name} goes off. The change does not count, and ${other(e.p.T).club.name} get an extra one`, 3600); });
/* Scene captions, crowd and applause. */
Bus.on('shot', (e) => {
  const c = Scene.cap, l = $('lineup'); document.body.classList.toggle('capt', !!c); if (c) { const T = c.crest || (Scene.win >= 0 ? M.teams[Scene.win].club : M.teams[mgrTeam().id].club); l.querySelector('img').src = crestURL(T, 192); text(l.querySelector('p'), c.p); text(l.querySelector('h2'), c.h); text(l.querySelector('small'), c.s || ''); } if (e.k !== 'amb' && !e.live) { Cam.cut = true; if (Scene.i > 0 || e.kind === 'resume') FX.dip = max(FX.dip, 0.55); if (Gfx.trail) Gfx.trail.clear(); }
  if (Snd.ready) { if (e.k === 'htwhistle' || e.k === 'back') Snd.burst('clap', 0.85); if (e.k === 'httunnel' || e.k === 'fthands') Snd.burst('clap', 0.6, { rate: 0.96 }); if (e.k === 'ftwhistle') { const w = Scene.win; if (w < 0) Snd.burst('clap', 1); else if (Fans.love(M.teams[w])) { Snd.burst('goal', 1.2); Snd.burst('clap', 0.8, { wait: 1.2 }); } else { Snd.burst('boo', 0.75); Snd.burst('clap', 0.5, { wait: 1.6 }); } } if (e.k === 'fthero' || e.k === 'ftfans') { Snd.burst('clap', 1); Snd.burst('goal', 0.7, { rate: 0.93 }); } }
});
/* If a device cannot hold frame rate even at the lowest resolution, shed the most expensive effects one at a time. */
const SHED = ['mblur', 'beams', 'bloom', 'shadows', 'parts']; Bus.on('slow', () => { const k = SHED.find((q) => CFG[q]); if (k) { CFG[k] = false; console.info('[perf] turned off', k); } });
Bus.on('ctxlost', () => { load.show(); text($('ltxt'), 'Graphics were interrupted, restoring'); }); Bus.on('ctxrestored', async () => { await Game.build(); load.hide(); });

function bindUI() {
  const on = (id, f) => { $(id).onclick = f; };
  on('hQuick', () => Menu.setup(false)); on('hTwo', () => Menu.setup(true)); on('hCar', () => Career.open()); on('hNat', () => { Snd.start(); Nats.open(); }); on('bNat', () => Nats.cont()); on('hSet', () => Menu.settings('g', 'home')); on('hKey', () => Menu.settings('k', 'home'));
  on('bGo', () => { if (Menu.two) { M.next2 = null; Sides.open(() => Menu.show('menu'), (seats) => Game.start(Game.quick(seats))); } else Game.start(Game.quick()); }); on('bHome', () => Menu.home()); on('bCont', () => { const n = Car.last(); if (n && Car.load(n)) { Snd.start(); Vault.keep(); Career.use(); store.set('lastm', 'car'); Career.last = null; Career.hub('home'); } else { toast('This save could not be opened'); Menu.home(); } }); on('bLive', () => { if (!Game.busy) Live.resume().then((ok) => { if (!ok) Menu.home(); }); }); $('cfile').onchange = (e) => Career.upload(e.target.files[0]); on('bSideGo', () => Sides.go()); on('bSideBack', () => Menu.back());
  on('bRes', () => Game.resume()); on('bTeam', () => { Team.from = 'pause'; Team.open(); }); on('bPSet', () => Menu.settings('g', 'pause')); on('bRst', () => Game.start(Game.conf)); on('bQuit', () => Game.quit()); on('bNext', () => Game.next()); on('bEnd', () => Game.menu()); on('bTeam2', () => { Team.from = 'stats'; Team.open(); }); on('bTeamOk', () => { Menu.show(Team.from); if (Team.from === 'pause') Menu.pause(); });
  on('bSpd', () => Game.pace()); on('bTeam3', () => Game.sheet()); on('bCarBack', () => Menu.back()); on('bNewBack', () => Menu.back()); on('bBegin', () => UI.begin()); on('bPsBack', () => UI.closeSheet()); on('bResOk', () => { Game.set('hub'); UI.hub('home'); });
  $('cnname').onkeydown = (e) => { e.stopPropagation(); if (e.key === 'Enter') $('bBegin').click(); };
  on('bBack', async () => { saveCfg(); const f = Menu.from; if (Menu.dirty && f === 'home') { await Game.build(); load.hide(); Menu.main(); } Menu.show(f); }); for (const b of document.querySelectorAll('#sett .tabs button')) b.onclick = () => Menu.settings(b.dataset.t);
  for (const b of document.querySelectorAll('.btn')) b.addEventListener('click', () => { Snd.start(); Snd.ui(740); }); addEventListener('pointerdown', (e) => { Snd.start(); if (In.last === 'pad') Pad.mode(null); if (['intro', 'replay', 'trophy', 'scene'].includes(Game.st) && !e.target.closest('button')) Game.skip(); });
  addEventListener('keydown', (e) => { const s = document.querySelector('.scr.on'); if (!s) return; if (e.target && e.target.tagName === 'INPUT') return; if (e.code === 'Backspace') { Menu.back(); return; } const i = { ArrowUp: 12, ArrowDown: 13, ArrowLeft: 14, ArrowRight: 15 }[e.code]; if (i && !(Menu.cur === 'sides' && i > 13) && !(i > 13 && document.activeElement && document.activeElement.step)) Menu.nav(i); });
  addEventListener('pagehide', () => { Live.save(); Car.flush(); Nat.flush(); }); let rt = 0; const rz = () => { clearTimeout(rt); rt = setTimeout(() => { if (Gfx.ready) { resizeGfx(); Cam.cut = true; } }, 90); }; addEventListener('resize', rz); addEventListener('orientationchange', rz); document.addEventListener('visibilitychange', () => { if (document.hidden) { if (Game.st === 'play') Game.pause(); Live.save(); Car.flush(); Nat.flush(); if (Snd.c) Snd.c.suspend(); } else { if (Snd.c) Snd.c.resume(); if (Game.st !== 'menu' && Game.st !== 'hub') Wake.on(); } }); initTouch();
}

let kvOn = false, lastT = 0, due = 0, lastP = 0, fpsA = 0, fpsN = 0, cpuA = 0;
/* Frame pacing works on a due time, not on "has enough time passed", so 60 FPS stays 60 on 75, 90 and 144 Hz screens instead of dropping to every other refresh.
   The due time may never run more than one frame ahead, or a later drop to 30 FPS would freeze until the clock caught up. */
function frame(now) {
  requestAnimationFrame(frame); if (!Gfx.ready) { lastT = due = lastP = now; return; } pollInput(clamp((now - lastP) / 1000, 0.001, 0.1)); lastP = now; if (!Gfx.ready || Game.st === 'hub') { lastT = due = now; return; } const tg = fpsTarget(), cap = Game.st === 'pause' || Game.st === 'stats' ? 30 : Game.st === 'menu' ? min(tg, 60) : tg, iv = 1000 / cap; if (now < due - 1.5 && DRS.hz > cap * 1.15) return; due = min(max(due + iv, now), now + iv + 2); const el = now - lastT; if (el < 0.5) return; lastT = now; const dt = clamp(el / 1000, 0.001, 0.066), t0 = performance.now();
  step(dt); const ms = performance.now() - t0; if (Game.st === 'play' || Game.st === 'menu') tuneResolution(el, cap);
  fpsA += el; fpsN++; cpuA += ms; if (fpsA > 500) { const f = $('fps'); if (CFG.showFps) { const i = Gfx.r.info.render; text(f, `${Math.round(1000 * fpsN / fpsA)} FPS  cpu ${(cpuA / fpsN).toFixed(1)} ms\n${TIER[Gfx.Q.tier]} ${Math.round(Gfx.scale * 100)}%  ${i.calls} draws  ${(i.triangles / 1000).toFixed(0)}k tris`); } else text(f, ''); Gfx.stat = { fps: 1000 * fpsN / fpsA, cpu: cpuA / fpsN }; fpsA = fpsN = cpuA = 0; }
}
function step(dt) {
  const G = Game, st = G.st; G.t += dt; let sdt = dt, S = { mode: 'play', bx: ball.x, by: ball.y, bz: ball.z, fk: FX.fk, fkSet: (s) => { FX.fk = s; } }, src = ball, bsp = hypot(ball.vx, ball.vy, ball.vz);
  if (st === 'replay') {
    if (!G.ending || G.rt > 0) G.rt += dt; const s = G.segs[G.seg]; sdt = dt * s.v; const pt = G.ts; G.ts += sdt; if (G.ts > s.b) { if (G.seg < G.segs.length - 1) { G.seg++; G.ts = G.segs[G.seg].a; G.resetNets(); Gfx.trail.clear(); Cam.cut = true; Com.replay(true); } else { G.ts = s.b; G.endReplay(); } } const o = FX.rb, px = o.x, py = o.y, pz = o.z; Replay.sample(G.ts, o); bsp = min(34, hypot(o.x - px, o.y - py, o.z - pz) / max(1e-3, G.ts - pt)); src = o; o.vx = 0; Object.assign(S, { mode: G.segs[G.seg].m, bx: o.x, by: o.y, bz: o.z, src: G.src, gx: G.gx, bz0: G.src.z, pre: G.ts < G.src.t });
  } else if (st === 'play' || st === 'menu') {
    FX.slow = damp(FX.slow, 1, 1.5, dt); sdt = dt * (M.state === 'goal' ? FX.slow : 1) * (st === 'play' && !M.seats.length ? G.speed : 1); const n = max(1, Math.ceil(sdt * 120)), h = sdt / n; for (let i = 0; i < n; i++) simStep(h);
    if (st === 'menu') { S.mode = 'menu'; if (M.state === 'goal' && M.stateT > 3) afterGoal(); if (M.state === 'set' && M.stateT > 2.5 && !M.sp.fire) cpuSet(M.sp); }
    else if (M.state === 'goal') { if (M.stateT > 1.5) Replay.hold = true; if (M.stateT > 1.35 && M.lastGoal.star) { S.mode = 'goal'; S.star = M.lastGoal.star; } if (M.stateT > 5 && !G.wp) G.beginReplay(false); }
    if (M.sp && M.sp.type !== 'freekick' && M.sp.type !== 'penalty') FX.fk = null; S.bx = ball.x; S.by = ball.y; S.bz = ball.z; bsp = hypot(ball.vx, ball.vy, ball.vz);
  } else if (st === 'intro') { S.mode = G.ii ? 'intro2' : 'intro1'; S.who = Cam.who; if (G.t > (G.ii ? LINE.t : 4)) { if (G.ii) G.live(); else G.intro(1); } }
  else if (st === 'trophy') { S.mode = 'trophy'; for (const p of M.players) { p.vx = p.vz = 0; if (p.act) p.act.t += dt; if (!p.act && !p.out && p.T.id === Cam.who) p.y = 0; } if (G.t > 14) G.endCeremony(); }
  else if (st === 'scene' || st === 'stats') { const n = max(1, Math.ceil(dt * 60)), h = dt / n; for (let i = 0; i < n; i++) simStep(h); Scene.tick(); if (G.st !== st) return; S.mode = Scene.live ? 'play' : 'scene'; S.sh = Scene.shot; S.bx = ball.x; S.by = ball.y; S.bz = ball.z; bsp = hypot(ball.vx, ball.vy, ball.vz); }
  else if (st === 'pause') sdt = 0;
  if (st !== 'replay' && sdt > 0 || st === 'intro' || st === 'trophy') { const a = max(sdt, 1e-3); for (const p of M.all) { if (p.out) { skeleton(p, Gfx.D, p.id); continue; } animate(p, a); skeleton(p, Gfx.D, p.id); if (ball.held === p && p.an.hy) { S.bx = p.an.hx; S.by = p.an.hy; S.bz = p.an.hz; } const o = (p.id * ROW + SX) * 4; Gfx.D[o + 19] = hypot(p.vx, p.vz); Gfx.D[o + 32] = p.an.wet; Gfx.D[o + 34] = p.T && captainOf(p.T) === p ? 1 : 0; Gfx.D[o + 33] = sat(1.1 - (p.fit === undefined ? 1 : p.fit) + M.clock / 9000) * 0.9; } if (st === 'play' && (M.state === 'play' || M.state === 'goal' || M.state === 'set')) Replay.rec(sdt); }
  if (Gfx.cup && st === 'trophy' && ball.held && ball.held.an && ball.held.an.hy) Gfx.cup.update(ball.held.an, G.t);
  if (sdt > 0) for (const n of Gfx.st.goals.nets) n.step(min(sdt, 1 / 50), src);
  if (FX.slide) { const p = FX.slide; if (p.act && p.act.k === 'slide' && p.act.t < 0.6 && sdt > 0) { if (chance(0.75)) { Gfx.par.burst(p.x + fx(p) * 0.5, 0.04, p.z + fz(p) * 0.5, 2, 0, 1.6, 1.6, p.vx * 0.3, p.vz * 0.3); Gfx.par.burst(p.x + fx(p) * 0.5, 0.04, p.z + fz(p) * 0.5, M.rain ? 4 : 2, 2, 2, 1.3, p.vx * 0.4, p.vz * 0.4); } } else FX.slide = null; }
  FX.goal = st === 'play' && M.state === 'goal' || st === 'replay' || st === 'trophy' ? min(1, FX.goal + dt) : Scene.on && Scene.cheer ? damp(FX.goal, Scene.cheer * (Scene.amb ? 0.7 : 1), 1.5, dt) : max(0, FX.goal - dt * 0.4); Gfx.rad = max(0, Gfx.rad - dt * 0.55); const F = Cam.update(dt, S); if (kvOn !== Cam.kickView) { kvOn = Cam.kickView; document.body.classList.toggle('kickv', kvOn); } if (Gfx.rad > 0) { _v.set(S.bx, S.by, S.bz).project(Gfx.cam); Gfx.radC = Gfx.radC || new THREE.Vector2(); Gfx.radC.set(_v.x * 0.5 + 0.5, _v.y * 0.5 + 0.5); }
  markers(st); FX.dip = max(0, FX.dip - dt * 3.4); const dp = $('dip'), dv = FX.dip > 0 ? (FX.dip ** 0.7).toFixed(2) : '0'; if (dp.__o !== dv) { dp.__o = dv; dp.style.opacity = dv; }
  renderGfx(st === 'pause' ? 0 : dt * (st === 'replay' ? 0.45 : 1), { ...F, bx: S.bx, by: S.by, bz: S.bz, q: src.q, bsp, excite: M.excite, goal: FX.goal, goalT: FX.goalT }); if (st === 'play') { HUD.tick(dt); Live.tick(dt); otherGround(); } Snd.update(dt, st === 'trophy' ? 0.95 : st === 'replay' ? 0.7 : st === 'menu' ? M.excite * 0.6 : Scene.on ? 0.18 + 0.5 * Scene.cheer : M.excite, st === 'play'); if (st === 'intro') Com.intro(); Com.tick(dt);
}
function markers(st) {
  const D = Gfx.dec, live = st === 'play' && M.state !== 'goal', multi = M.seats.length > 1;
  SEATS.forEach((seat, i) => {
    const ring = D.rings[i], { a, b, tag } = Gfx.cur[i], p = seat.active, on = live && i < M.seats.length && p && !p.out; ring.visible = a.visible = !!on; tag.visible = !!(on && multi); if (!on) { b.visible = false; return; }
    ring.position.set(p.x, 0.02 + i * 0.002, p.z); ring.scale.setScalar(IS_TOUCH ? 3 : 2.6); ring.rotation.y = Cam.yaw + PI; const u = ring.material.uniforms, c = seat.ctl.charge, hide = M.pso && multi && M.seats[0].team !== M.seats[1].team; u.uC.value = c && !hide ? 1 : 0; u.uP.value = c ? chargePower(c) : 0; u.uS.value = p.stam; const col = multi ? SEATC[i] : hudCol(p.T.kit.a); if (ring.__c !== col) { ring.__c = col; u.uK.value.set(col); }
    const s = clamp(Gfx.cam.position.distanceTo(ring.position) / 46, 0.35, 1.5) * (IS_TOUCH ? 1.35 : 1), y = 2.2 + p.y + 0.16 * s + sin(M.t * 5) * 0.03; a.position.set(p.x, y, p.z); a.scale.setScalar(s); if (multi) { tag.position.set(p.x, y + 0.42 * s, p.z); tag.scale.set(0.95 * s, 0.63 * s, 1); }
    const n = seat.next; b.visible = !!(n && !n.out && M.poss !== seat.team && M.state === 'play'); if (b.visible) { b.position.set(n.x, 2.3 + n.y, n.z); b.scale.setScalar(s * 0.8); }
  });
  /* Aim arrow for whoever is standing over the ball. Hidden on penalties between two people, so the keeper has to guess. */
  const s = M.sp, seat = s && M.state === 'set' ? seatOf(s.taker) : null, p = seat && seat.active, arrow = D.arrow, aim = live && seat && !s.fire && !(s.type === 'penalty' && other(s.T).seats.length); arrow.visible = !!aim;
  if (aim) { const C = seat.ctl, L = s.type === 'throwin' ? 6 : 8, x0 = s.type === 'kickoff' || s.type === 'throwin' ? p.x : ball.x, z0 = s.type === 'kickoff' || s.type === 'throwin' ? p.z : ball.z; let an = s.aim; if ((s.type === 'penalty' || s.type === 'freekick') && s.gd < 34 * P.k) { const tz = hypot(C.x, C.z) > 0.25 ? clamp(C.z * 1.35, -1, 1) * (P.gw / 2 - 0.3) : s.type === 'penalty' ? 0 : aimSign(p) * P.gw * 0.33; an = atan2(s.T.dir * P.L / 2 - x0, tz - z0); } arrow.position.set(x0 + sin(an) * (L / 2 + 0.6), 0.03, z0 + cos(an) * (L / 2 + 0.6)); arrow.scale.set(L, 1, 1.5); arrow.rotation.y = an - PI / 2; arrow.material.uniforms.uP.value = C.charge ? chargePower(C.charge) : 0; }
  const land = D.land, hi = st === 'play' && M.state === 'play' && !ball.owner && !ball.held && !M.shot && ball.y > 1.6 && PRED.land > 0; land.visible = !!hi; if (hi) { const i = PRED.land, x = PRED.x[i], z = PRED.z[i], t = i * PRED.dt - (M.t - PRED.stamp); if (abs(x) < P.L / 2 + 4 && abs(z) < P.W / 2 + 4) { land.position.set(x, 0.025, z); land.scale.setScalar(1.5); land.material.uniforms.uP.value = sat(t / 1.6); } else land.visible = false; }
}

window.__booted = true; bindUI(); if (/[?&]debug/.test(location.search)) { window.__render = renderGfx; window.__resize = resizeGfx; window.__step = step; window.__crests = () => CLUBS.map((c) => [c.name, crestURL(c, 192)]); window.__fn = { startKick, startSlide, startTackle, startDive, solveLoft, solveStrike, flyBall, put, setupSet, LOOK, touchBall, planDive }; } if (/[?&]debug/.test(location.search)) window.__fc = { M, Com, Music, Bus, Portrait, headMix, spreadLooks, SEATS, Sides, Menu, Team, Pad, get Career() { return Career; }, Car, Nat, get Nats() { return Nats; }, get UI() { return UI; }, NATS, CLUBS, nationOf, Live, Vault, Scene, FXs: FX, ball, Game, Gfx, Cam, CFG, Ctl, Snd, Replay, FX, HUD, HW, HW_TIER, DRS, press: (b, s = M.seats[0]) => press(s, b), release: (b, s = M.seats[0]) => release(s, b), setMod: (m, on, s = M.seats[0]) => setMod(s, m, on), simStep, award, goalScored, foul, afterGoal, secondHalf, nextHalf, endHalf, newMatch, startKick, get P() { return P; }, inBox, In };
Music.init(); measureRefresh().then(() => Game.menu()).then(() => requestAnimationFrame(frame)).catch((e) => { console.error(e); window.__fatal('Something went wrong while building the stadium: ' + (e && e.message)); });
