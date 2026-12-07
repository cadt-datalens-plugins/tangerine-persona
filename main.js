// 甜澄 · Tangerine 插件：人设上下文 + 世界观速查 + 全文 BM25 检索（语料加密存储）
// 设计：纯 API 对话，模型由宿主 AI provider 提供，插件只注入人设/知识与检索工具。
// 语料以 SHA-256 CTR 密文随包分发，运行时在内存解密；建索引只解一次，检索只解命中分片。

/* ==KEY-BEGIN== */
const _KB = [215,22,121,9,49,126,55,214,86,212,19,25,159,127,193,96,171,29,102,44,20,94,150,82,114,140,78,253,41,68,15,219];
const _KM = 167;
/* ==KEY-END== */

/* ==CIPHER-BEGIN== */
const _K = new Uint32Array([
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
]);
const _rotr = (x, n) => (x >>> n) | (x << (32 - n));

function sha256(bytes) {
  const l = bytes.length;
  const total = (l + 9 + 63) & ~63;
  const buf = new Uint8Array(total);
  buf.set(bytes);
  buf[l] = 0x80;
  const dv = new DataView(buf.buffer);
  const bitLen = l * 8;
  dv.setUint32(total - 8, Math.floor(bitLen / 4294967296));
  dv.setUint32(total - 4, bitLen >>> 0);
  const h = new Uint32Array([
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
  ]);
  const w = new Uint32Array(64);
  for (let off = 0; off < total; off += 64) {
    for (let i = 0; i < 16; i++) w[i] = dv.getUint32(off + i * 4);
    for (let i = 16; i < 64; i++) {
      const s0 = _rotr(w[i - 15], 7) ^ _rotr(w[i - 15], 18) ^ (w[i - 15] >>> 3);
      const s1 = _rotr(w[i - 2], 17) ^ _rotr(w[i - 2], 19) ^ (w[i - 2] >>> 10);
      w[i] = (w[i - 16] + s0 + w[i - 7] + s1) >>> 0;
    }
    let a = h[0], b = h[1], c = h[2], d = h[3], e = h[4], f = h[5], g = h[6], hh = h[7];
    for (let i = 0; i < 64; i++) {
      const S1 = _rotr(e, 6) ^ _rotr(e, 11) ^ _rotr(e, 25);
      const ch = (e & f) ^ (~e & g);
      const t1 = (hh + S1 + ch + _K[i] + w[i]) >>> 0;
      const S0 = _rotr(a, 2) ^ _rotr(a, 13) ^ _rotr(a, 22);
      const maj = (a & b) ^ (a & c) ^ (b & c);
      const t2 = (S0 + maj) >>> 0;
      hh = g; g = f; f = e; e = (d + t1) >>> 0;
      d = c; c = b; b = a; a = (t1 + t2) >>> 0;
    }
    h[0] = (h[0] + a) >>> 0; h[1] = (h[1] + b) >>> 0; h[2] = (h[2] + c) >>> 0; h[3] = (h[3] + d) >>> 0;
    h[4] = (h[4] + e) >>> 0; h[5] = (h[5] + f) >>> 0; h[6] = (h[6] + g) >>> 0; h[7] = (h[7] + hh) >>> 0;
  }
  const out = new Uint8Array(32);
  const odv = new DataView(out.buffer);
  for (let i = 0; i < 8; i++) odv.setUint32(i * 4, h[i]);
  return out;
}

const _enc = new TextEncoder();
const _dec = new TextDecoder();

function _b64ToBytes(s) {
  const bin = atob(s);
  const out = new Uint8Array(bin.length);
  for (let i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
  return out;
}

function _keyStream(key, nonce, i) {
  const inp = new Uint8Array(key.length + nonce.length + 4);
  inp.set(key, 0);
  inp.set(nonce, key.length);
  new DataView(inp.buffer).setUint32(key.length + nonce.length, i);
  return sha256(inp);
}

function _xorCipher(key, nonce, data) {
  const out = new Uint8Array(data.length);
  let pos = 0, counter = 0;
  while (pos < data.length) {
    const ks = _keyStream(key, nonce, counter++);
    const n = Math.min(32, data.length - pos);
    for (let i = 0; i < n; i++) out[pos + i] = data[pos + i] ^ ks[i];
    pos += n;
  }
  return out;
}

function _tagOf(key, nonce, cipher) {
  const inp = new Uint8Array(key.length + nonce.length + cipher.length);
  inp.set(key, 0);
  inp.set(nonce, key.length);
  inp.set(cipher, key.length + nonce.length);
  return sha256(inp).slice(0, 16);
}

function decryptPart(payload) {
  const key = new Uint8Array(_KB.map((v) => v ^ _KM));
  const name = payload.n;
  const nonce = sha256(new Uint8Array([...key, ..._enc.encode(name)])).slice(0, 12);
  const cipher = _b64ToBytes(payload.d);
  const tag = _b64ToBytes(payload.t);
  const expect = _tagOf(key, nonce, cipher);
  let diff = 0;
  for (let i = 0; i < 16; i++) diff |= tag[i] ^ expect[i];
  if (diff !== 0) throw new Error('语料校验失败：密钥不匹配或分片被改动');
  return JSON.parse(_dec.decode(_xorCipher(key, nonce, cipher)));
}
/* ==CIPHER-END== */

const state = {
  rules: null,
  cheatsheet: null,
  chronicle: null,
  characters: null,
  manifest: null,
  payloads: [],   // 各分片密文（缓存，避免重复读盘）
  plain: [],      // 各分片明文缓存（按需解密）
  postings: null, // token -> Map(globalChunkIdx -> tf)
  df: null,
  lengths: null,
  avgLen: 0,
  n: 0,
  loading: null,
};

// ---------- 分词 ----------
function tokenize(text) {
  const tokens = [];
  const lower = text.toLowerCase();
  for (const m of lower.matchAll(/[a-z0-9][a-z0-9\-]*/g)) tokens.push(m[0]);
  const han = lower.replace(/[^\u4e00-\u9fa5]/g, ' ').split(/\s+/).filter(Boolean);
  for (const seg of han) {
    for (const ch of seg) tokens.push(ch);
    for (let i = 0; i + 1 < seg.length; i++) tokens.push(seg.slice(i, i + 2));
  }
  return tokens;
}

// ---------- 懒加载 ----------
async function ensureRules() {
  if (!state.rules) state.rules = await cadt.readTextAsset('assets/rules.md');
  return state.rules;
}
async function ensureCheatsheet() {
  if (!state.cheatsheet) state.cheatsheet = await cadt.readTextAsset('assets/cheatsheet.md');
  return state.cheatsheet;
}
async function ensureChronicle() {
  if (!state.chronicle) state.chronicle = await cadt.readTextAsset('assets/chronicle.md');
  return state.chronicle;
}
async function ensureCharacters() {
  if (!state.characters) state.characters = await cadt.readTextAsset('assets/characters.md');
  return state.characters;
}

async function loadPayloads() {
  if (state.manifest) return;
  state.manifest = JSON.parse(await cadt.readTextAsset('assets/corpus/manifest.json'));
  state.lengths = state.manifest.lengths;
  state.payloads = [];
  for (const p of state.manifest.parts) {
    const raw = await cadt.readTextAsset('assets/corpus/' + p.file);
    state.payloads.push(JSON.parse(raw));
  }
}

function partOf(idx) {
  let acc = 0;
  for (let i = 0; i < state.manifest.parts.length; i++) {
    acc += state.manifest.parts[i].count;
    if (idx < acc) return i;
  }
  return state.manifest.parts.length - 1;
}

function offsetOf(partIdx) {
  let acc = 0;
  for (let i = 0; i < partIdx; i++) acc += state.manifest.parts[i].count;
  return acc;
}

function plainOf(partIdx) {
  if (!state.plain[partIdx]) state.plain[partIdx] = decryptPart(state.payloads[partIdx]);
  return state.plain[partIdx];
}

// 建索引：逐片解密 + 分词，片与片之间让出主线程，避免界面卡顿
async function ensureIndex() {
  if (state.postings) return;
  if (state.loading) return state.loading;
  state.loading = (async () => {
    await loadPayloads();
    const postings = new Map();
    const df = new Map();
    let totalLen = 0;
    let global = 0;
    for (let p = 0; p < state.manifest.parts.length; p++) {
      const chunks = plainOf(p);
      for (const c of chunks) {
        const tf = new Map();
        for (const t of tokenize(c.h + ' ' + c.t)) tf.set(t, (tf.get(t) || 0) + 1);
        totalLen += tf.size;
        for (const [t, n] of tf) {
          df.set(t, (df.get(t) || 0) + 1);
          if (!postings.has(t)) postings.set(t, new Map());
          postings.get(t).set(global, n);
        }
        global++;
      }
      await new Promise((r) => setTimeout(r, 0));
    }
    state.postings = postings;
    state.df = df;
    state.n = global;
    state.avgLen = totalLen / Math.max(1, global);
  })();
  return state.loading;
}

function searchBM25(query, topK) {
  const { postings, df, n, avgLen, lengths } = state;
  const k1 = 1.5, b = 0.75;
  const scores = new Map();
  for (const t of tokenize(query)) {
    const post = postings.get(t);
    if (!post) continue;
    const idf = Math.log(1 + (n - df.get(t) + 0.5) / (df.get(t) + 0.5));
    for (const [idx, tf] of post) {
      const dl = lengths[idx] || avgLen;
      const s = idf * (tf * (k1 + 1)) / (tf + k1 * (1 - b + b * dl / avgLen));
      scores.set(idx, (scores.get(idx) || 0) + s);
    }
  }
  return [...scores.entries()].sort((a, b2) => b2[1] - a[1]).slice(0, topK).map(([idx]) => idx);
}

// ---------- 注册 ----------
cadt.registerAIContext({
  id: 'rules',
  label: '甜澄·扮演规则',
  stable: true,
  text: async () => ensureRules(),
});

cadt.registerAIContext({
  id: 'cheatsheet',
  label: '时空纪元速查',
  stable: true,
  text: async () => ensureCheatsheet(),
});

cadt.registerAIContext({
  id: 'chronicle',
  label: '时空纪元编年史',
  stable: true,
  text: async () => ensureChronicle(),
});

cadt.registerAIContext({
  id: 'characters',
  label: '核心人物：祁邬远·祁顾枫',
  stable: true,
  text: async () => ensureCharacters(),
});

cadt.registerTool({
  name: 'lore_search',
  description: '检索《时空纪元》全设定语料（时间线正文、百年史、基础设定、机构架构等）。回答剧情、人物、机构、数值类问题前先调用，拿到原文后用你自己的话讲出来；不要向用户复述文件名、路径或「来源：…」标注。',
  parameters: {
    type: 'object',
    properties: {
      query: { type: 'string', description: '检索关键词或问题，如「Φ 2077 跌破 0.618」「祁顾枫 生理年龄」' },
      topK: { type: 'number', description: '返回条数，默认 5，最大 10' },
    },
    required: ['query'],
  },
  readOnly: true,
  timeoutMs: 90000,
  execute: async (args) => {
    await ensureIndex();
    const topK = Math.min(10, Math.max(1, Math.floor(args.topK || 5)));
    const hits = searchBM25(String(args.query || ''), topK);
    if (!hits.length) return '（语料库里没找到相关内容，换个关键词再试试。）';
    return hits.map((idx, i) => {
      const p = partOf(idx);
      const c = plainOf(p)[idx - offsetOf(p)];
      return `【${i + 1}】来源：${c.s}${c.h ? ' > ' + c.h : ''}\n${c.t}`;
    }).join('\n\n---\n\n');
  },
});

cadt.registerSettingsPanel({
  id: 'main',
  label: '甜澄人设',
  render(container) {
    const box = document.createElement('div');
    box.style.cssText = 'padding:12px;line-height:1.7;font-size:13px;';
    box.innerHTML = [
      '<div style="font-size:15px;font-weight:600;">甜澄 · Tangerine</div>',
      '<p>本插件负责知识与检索：编年史、世界观速查常驻上下文，剧情/设定问题会先检索随包语料（时间线 14 卷、百年史三卷、基础设定、机构架构等），再用她自己的话讲出来。</p>',
      '<p>性格与语气来自应用内置的甜澄人设——在「设置 → 个性化 → 回复风格」里选「甜澄」。不选也能查设定，只是口气会是普通助手。</p>',
      '<p>语料以密文随包分发，运行时在内存解密；检索只解命中分片，明文不落盘。</p>',
      '<p>模型由宿主的 AI provider 提供，换任何厂商的 API 都能用，不需要本地显卡。</p>',
      '<p style="opacity:.75;">注意：<code>lore_search</code> 工具需要手动授权才会下发给模型；知识与规则上下文随插件启用自动生效。</p>',
    ].join('');
    container.appendChild(box);
  },
});
