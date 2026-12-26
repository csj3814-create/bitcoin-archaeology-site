let LANG='ko',LOC='ko-KR',TR={};
const K256=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
const H256=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
const rotr=(x,n)=>(x>>>n)|(x<<(32-n));
function sha256(m){
  const l=m.length,n=((l+9+63)>>6)<<6,p=new Uint8Array(n);p.set(m);p[l]=0x80;
  const dv=new DataView(p.buffer),bits=l*8;dv.setUint32(n-4,bits>>>0);dv.setUint32(n-8,Math.floor(bits/4294967296));
  const H=H256.slice(),W=new Uint32Array(64);
  for(let i=0;i<n;i+=64){
    for(let t=0;t<16;t++)W[t]=dv.getUint32(i+t*4);
    for(let t=16;t<64;t++){const a=W[t-15],b=W[t-2];W[t]=(W[t-16]+(rotr(a,7)^rotr(a,18)^(a>>>3))+W[t-7]+(rotr(b,17)^rotr(b,19)^(b>>>10)))|0}
    let [a,b,c,d,e,f,g,h]=H;
    for(let t=0;t<64;t++){
      const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K256[t]+W[t])|0;
      const t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;
      h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;
    }
    H[0]=(H[0]+a)|0;H[1]=(H[1]+b)|0;H[2]=(H[2]+c)|0;H[3]=(H[3]+d)|0;H[4]=(H[4]+e)|0;H[5]=(H[5]+f)|0;H[6]=(H[6]+g)|0;H[7]=(H[7]+h)|0;
  }
  const o=new Uint8Array(32),ov=new DataView(o.buffer);H.forEach((x,i)=>ov.setUint32(i*4,x>>>0));return o;
}
const hex2b=h=>{h=h.replace(/\s+/g,'');const o=new Uint8Array(h.length/2);for(let i=0;i<o.length;i++)o[i]=parseInt(h.substr(i*2,2),16);return o};
const b2hex=b=>Array.from(b,x=>x.toString(16).padStart(2,'0')).join('');
const rev=b=>Uint8Array.from(b).reverse();
const dsha=b=>sha256(sha256(b));
const hashHex=b=>b2hex(rev(dsha(b)));
const cat=(a,b)=>{const o=new Uint8Array(a.length+b.length);o.set(a);o.set(b,a.length);return o};
const u32=(b,i)=>(b[i]|b[i+1]<<8|b[i+2]<<16|b[i+3]<<24)>>>0;
function varint(b,i){const f=b[i];if(f<0xfd)return[f,i+1];if(f===0xfd)return[b[i+1]|b[i+2]<<8,i+3];return[u32(b,i+1),i+5]}
function fields(hex){const b=hex2b(hex);return{version:u32(b,0),prev:b2hex(rev(b.slice(4,36))),merkle:b2hex(rev(b.slice(36,68))),time:u32(b,68),bits:u32(b,72),nonce:u32(b,76),lsb:b[76]}}
function target(bits){const e=BigInt(bits>>>24),m=BigInt(bits&0xffffff);return e<=3n?m>>(8n*(3n-e)):m<<(8n*(e-3n))}
function compact(t){let n=0,x=t;while(x>0n){n++;x>>=8n}let m=n<=3?t<<(8n*BigInt(3-n)):t>>(8n*BigInt(n-3));if(m&0x800000n){m>>=8n;n++}return((n<<24)>>>0|Number(m))>>>0}
function merkle(ids){let l=ids.map(x=>rev(hex2b(x)));while(l.length>1){if(l.length%2)l.push(l[l.length-1]);const nx=[];for(let i=0;i<l.length;i+=2)nx.push(dsha(cat(l[i],l[i+1])));l=nx}return b2hex(rev(l[0]))}
/* Parse a transaction, with or without SegWit marker and witness data. legacy = the bytes the txid is taken over. */
function parseTx(raw){const b=hex2b(raw);const seg=b[4]===0&&b[5]===1;let i=seg?6:4,n;[n,i]=varint(b,i);const ins=[];
  for(let k=0;k<n;k++){const prev=b2hex(rev(b.slice(i,i+32))),vout=(b[i+32]|b[i+33]<<8|b[i+34]<<16|b[i+35]<<24)>>>0;i+=36;const [l,j]=varint(b,i);ins.push({prev,vout,script:b.slice(j,j+l)});i=j+l+4}
  let m;[m,i]=varint(b,i);const outs=[];for(let k=0;k<m;k++){let v=0n;for(let q=7;q>=0;q--)v=(v<<8n)|BigInt(b[i+q]);i+=8;const [l,j]=varint(b,i);outs.push({sats:v,spk:b2hex(b.slice(j,j+l))});i=j+l}
  const bodyEnd=i,wit=[];if(seg){for(let k=0;k<n;k++){let c;[c,i]=varint(b,i);const it=[];for(let q=0;q<c;q++){const [l,j]=varint(b,i);it.push(b.slice(j,j+l));i=j+l}wit.push(it)}}
  const lock=b.slice(i,i+4),legacy=seg?cat(cat(b.slice(0,4),b.slice(6,bodyEnd)),lock):b;
  return{seg,ins,outs,wit,legacy,size:b.length}}
function scriptSig(raw){return parseTx(raw).ins[0].script}
function readable(bytes){return(new TextDecoder().decode(bytes).match(/[^\u0000-\u001f\u007f-\u009f\ufffd]{4,}/g)||[])}
function pushes(s){const o=[];let i=0;while(i<s.length){const op=s[i++];if(op===0){o.push(new Uint8Array());continue}let n=op;if(op===0x4c)n=s[i++];else if(op>75){o.push(null);continue}o.push(s.slice(i,i+n));i+=n}return o}
function utc(t){return new Date(t*1000).toISOString().replace('T',' ').replace('.000Z',' UTC')}
const fmtBTC=s=>{const neg=s<0n;let v=(neg?-s:s).toString().padStart(9,'0');const ip=v.slice(0,-8).replace(/\B(?=(\d{3})+(?!\d))/g,','),fp=v.slice(-8);return(neg?'-':'')+ip+'.'+fp};
function outputs(raw){return parseTx(raw).outs}

/* Each step returns {label, value, ok}. ok: true / false / null (information only). */
function runStep(s,D){
  const H=D.headers,R=D.raw,T=D.txids;
  switch(s.t){
    case 'hdr':{const h=H[s.h],f=fields(h.hex),got=hashHex(hex2b(h.hex)),pow=BigInt('0x'+got)<target(f.bits);
      return[{label:TR.j001+Number(s.h).toLocaleString('en-US')+TR.j002,value:got,ok:got===h.expect_hash},
             {label:TR.j003+f.bits.toString(16).padStart(8,'0')+TR.j004,value:pow?TR.j005:TR.j006,ok:pow}]}
    case 'blocktx':{const b=hex2b(R[s.raw]),[n,i]=varint(b,80),tx=b.slice(i),id=hashHex(tx),hm=fields(H[s.h].hex).merkle;
      return[{label:TR.j007,value:b.length+TR.j008,ok:b2hex(b.slice(0,80))===H[s.h].hex},
             {label:TR.j009+n+TR.j010,value:id,ok:id===hm}]}
    case 'cbtx':{const id=hashHex(hex2b(R[s.raw])),hm=fields(H[s.h].hex).merkle;return[{label:TR.j011,value:id,ok:id===hm}]}
    case 'msg':{const p=pushes(scriptSig(R[s.raw])),t=new TextDecoder().decode(p[p.length-1]);return[{label:TR.j012,value:t,ok:null}]}
    case 'ratio':{const h=H[s.h],f=fields(h.hex),g=BigInt('0x'+hashHex(hex2b(h.hex))),r=Number(target(f.bits)*1000n/g)/1000;
      return[{label:TR.j013,value:r.toLocaleString('en-US',{maximumFractionDigits:0})+TR.j014,ok:null}]}
    case 'prev':{const p=fields(H[s.h].hex).prev,g=hashHex(hex2b(H[s.of].hex));return[{label:TR.j015+Number(s.h).toLocaleString('en-US')+TR.j016+Number(s.of).toLocaleString('en-US')+TR.j017,value:p,ok:p===g}]}
    case 'gap':{const a=fields(H[s.a].hex).time,b=fields(H[s.b].hex).time,d=b-a;
      return[{label:TR.j018,value:d<3600?d+TR.j019:d.toLocaleString('en-US')+TR.j020+Math.floor(d/86400)+TR.j021+Math.floor(d%86400/3600)+TR.j022+Math.floor(d%3600/60)+TR.j023,ok:null}]}
    case 'txid':{const p=parseTx(R[s.raw]),id=hashHex(p.legacy);
      return[p.seg?{label:TR.j024+p.legacy.length+TR.j025+p.size+TR.j026,value:id,ok:id===s.expect}
                  :{label:TR.j027+p.size+TR.j028,value:id,ok:id===s.expect}]}
    case 'spends':{const b=hex2b(R[s.raw]),prev=b2hex(rev(b.slice(5,37))),src=hashHex(hex2b(R[s.src])),hm=fields(H[s.h].hex).merkle;
      return[{label:TR.j029,value:prev,ok:null},{label:TR.j030+s.h+TR.j031,value:src,ok:prev===src&&src===hm}]}
    case 'merkle':{const m=merkle(T[s.ids]),hm=fields(H[s.h].hex).merkle;return[{label:'txid '+T[s.ids].length+TR.j032+Number(s.h).toLocaleString('en-US')+TR.j033,value:m,ok:m===hm}]}
    case 'retarget':{const r=D.retarget,span=r.t_last_32255-r.t_first_30240,T2=1209600,old=target(0x1d00ffff),nw=target(compact(old*BigInt(span)/BigInt(T2))),bits=compact(old*BigInt(span)/BigInt(T2)),hb=fields(H['32256'].hex).bits;
      return[{label:TR.j034,value:span.toLocaleString('en-US')+TR.j035+(span/T2*100).toFixed(1)+'%',ok:null},
             {label:TR.j036,value:bits.toString(16).padStart(8,'0'),ok:bits===hb&&nw>0n}]}
    case 'height':{const p=pushes(scriptSig(R[s.raw]))[0];let v=0;for(let i=p.length-1;i>=0;i--)v=v*256+p[i];return[{label:TR.j037,value:String(v),ok:v===(s.height||210000)}]}
    case 'subsidy':{const sub=5000000000n>>BigInt(Math.floor(s.height/210000)),out=outputs(R[s.raw]).reduce((a,o)=>a+o.sats,0n),fee=out-sub;
      return[{label:TR.j038+Math.floor(s.height/210000)+TR.j039,value:fmtBTC(sub)+' BTC',ok:fmtBTC(sub)===(s.sub||'25.00000000')},
             s.fees?{label:TR.j040+s.fees,value:fmtBTC(fee)+' BTC',ok:fmtBTC(fee)===s.fees}
                   :{label:TR.j041,value:fmtBTC(out)+' − '+fmtBTC(sub)+' = '+fmtBTC(fee)+' BTC',ok:null}]}
    case 'rsk':{const o=outputs(R[s.raw]).find(o=>o.spk.startsWith('6a2952534b424c4f434b3a'));
      return[{label:TR.j042,value:o?o.spk.slice(4,22)+'…':TR.j043,ok:!!o}]}
    case 'text':{const r=readable(scriptSig(R[s.raw])),t=r.join(' · ');
      return[{label:TR.j044,value:t,ok:s.expect?t.includes(s.expect):s.absent?!t.includes(s.absent):null}].concat(s.absent?[{label:'‘'+s.absent+TR.j045,value:t.includes(s.absent)?TR.j046:TR.j047,ok:!t.includes(s.absent)}]:[])}
    case 'commit':{const p=parseTx(R[s.raw]),o=p.outs.find(o=>o.spk.startsWith('6a24aa21a9ed')),w=p.wit[0]||[];
      return[{label:TR.j048,value:o?o.spk.slice(12):TR.j049,ok:!!o},
             {label:TR.j050,value:w.length===1&&w[0].length===32&&w[0].every(x=>x===0)?TR.j051:TR.j052,ok:w.length===1&&w[0].every(x=>x===0)}]}
    case 'vbit':{const v=fields(H[s.h].hex).version;
      return[{label:TR.j053+Number(s.h).toLocaleString('en-US')+TR.j054,value:'0x'+v.toString(16).padStart(8,'0'),ok:null},
             {label:TR.j055,value:((v>>>29)===1&&(v>>>1&1)===1)?TR.j056:TR.j057,ok:(v>>>29)===1&&(v>>>1&1)===1}]}
    case 'period':{return s.hs.map(h=>({label:TR.j058+h.toLocaleString('en-US')+' ÷ 2016',value:(h/2016).toLocaleString('en-US')+(h%2016?'':TR.j059),ok:h%2016===0}))}
    case 'pow2':{const v=2n**64n;return[{label:TR.j060,value:fmtBTC(v)+' BTC',ok:fmtBTC(v)==='184,467,440,737.09551616'}]}
    case 'proof':{const p=D.proofs[s.p];let x=rev(hex2b(p.txid)),i=p.i;for(const b of p.b){const y=rev(hex2b(b));x=dsha(i&1?cat(y,x):cat(x,y));i>>=1}const r=b2hex(rev(x));
      return[{label:TR.n040+p.n.toLocaleString('en-US')+TR.n041+(p.i+1).toLocaleString('en-US')+TR.n042+p.h.toLocaleString('en-US')+TR.n043,value:r,ok:r===fields(H[p.h].hex).merkle}]}
    case 'fork':{const f=D.fork,fb=fields(f.hex),g=hashHex(hex2b(f.hex)),pv=hashHex(hex2b(H['478558'].hex)),bt=hashHex(hex2b(H['478559'].hex));
      let x=rev(hex2b(hashHex(hex2b(f.cb))));for(const b of f.b)x=dsha(cat(x,rev(hex2b(b))));const r=b2hex(rev(x));
      return[{label:TR.n196,value:g,ok:BigInt('0x'+g)<target(fb.bits)},{label:TR.n197,value:fb.prev,ok:fb.prev===pv},{label:TR.n198,value:bt,ok:bt!==g},
             {label:TR.n199+f.n.toLocaleString('en-US')+TR.n200,value:readable(scriptSig(f.cb)).join(' · ').replace(/^[^/]+(?=\/ViaBTC)/,''),ok:r===fb.merkle}]}
    case 'fee':{const t=parseTx(R[s.raw]),p=parseTx(R[s.src]),sid=hashHex(p.legacy),vo=u32(t.legacy,37),inv=p.outs[vo].sats,out=t.outs.reduce((a,o)=>a+o.sats,0n),fee=inv-out,d=fee*5n-inv*3n;
      return[{label:TR.n206,value:sid,ok:t.ins[0].prev===sid},{label:TR.n207,value:fmtBTC(inv)+' BTC',ok:null},{label:TR.n208,value:fmtBTC(out)+' BTC',ok:null},
             {label:TR.n209,value:fmtBTC(fee)+' BTC',ok:fee===BigInt(s.fee)},{label:TR.n210,value:(Number(fee*1000000n/inv)/10000).toFixed(4)+'%',ok:d<5n&&d>-5n}]}
    case 'move':{const t=parseTx(R[s.raw]),id=hashHex(t.legacy),o=t.outs[0],q=hex2b(o.spk).slice(2),C='qpzry9x8gf2tvdw0s3jn54khce6mua7l',G=[0x3b6a57b2,0x26508e6d,0x1ea119fa,0x3d4233dd,0x2a1462b3],v=[0];let acc=0,bits=0;
      for(const b of q){acc=(acc<<8|b)&0xfff;bits+=8;while(bits>=5){bits-=5;v.push(acc>>bits&31)}}if(bits)v.push(acc<<(5-bits)&31);
      const pm=x=>{let c=1;for(const y of x){const k=c>>>25;c=((c&0x1ffffff)<<5^y)>>>0;for(let i=0;i<5;i++)if(k>>i&1)c=(c^G[i])>>>0}return c},m=(pm([3,3,0,2,3].concat(v,[0,0,0,0,0,0]))^1)>>>0,a='bc1'+v.map(x=>C[x]).join('')+[0,1,2,3,4,5].map(i=>C[m>>>5*(5-i)&31]).join('');
      return[{label:TR.n227,value:id,ok:id===D.proofs[s.p].txid},{label:TR.n228,value:t.ins[0].prev,ok:t.ins[0].prev===s.prev},{label:TR.n229,value:fmtBTC(o.sats)+' BTC',ok:fmtBTC(o.sats)===s.amt},{label:TR.n230,value:a,ok:a===s.addr}]}
    case 'cap':{let t=0n,last=0;for(let k=0;k<64;k++){const v=5000000000n>>BigInt(k);t+=210000n*v;if(v>0n)last=k}
      return[{label:TR.n238,value:t.toLocaleString('en-US')+' sat = '+fmtBTC(t)+' BTC',ok:t===2099999997690000n},{label:TR.n239,value:(210000*last).toLocaleString('en-US')+' ~ '+(210000*last+209999).toLocaleString('en-US')+' → '+(210000*(last+1)).toLocaleString('en-US'),ok:last===32}]}
    case 'unclaimed':{const sub=5000000000n>>BigInt(Math.floor(s.h/210000)),out=outputs(R[s.raw]).reduce((a,o)=>a+o.sats,0n);
      return[{label:TR.n240+' ('+Number(s.h).toLocaleString('en-US')+')',value:fmtBTC(sub)+' BTC',ok:null},{label:TR.n241,value:fmtBTC(out)+' BTC',ok:fmtBTC(out)===s.out}]}
    case 'reward':{const t=parseTx(R[s.raw]),c=parseTx(R[s.cb]),cid=hashHex(c.legacy),o=c.outs[0],n=t.outs[0];
      return[{label:TR.n249,value:cid,ok:t.ins.some(i=>i.prev===cid)&&cid===D.proofs[s.cbp].txid},{label:TR.n250,value:fmtBTC(o.sats)+' BTC · '+o.spk.slice(0,6)+'…'+o.spk.slice(-4),ok:o.spk.length===134&&o.spk.startsWith('4104')&&o.spk.endsWith('ac')},
             {label:TR.n251,value:n.spk.slice(0,4)+' '+n.spk.slice(4,16)+'…',ok:n.spk.length===68&&n.spk.startsWith('0020')}]}
    case 'zeros':{const h=H[s.h],f=fields(h.hex),z=x=>{const v=x.toString(2).length;return 256-v};const zh=z(BigInt('0x'+hashHex(hex2b(h.hex)))),zt=z(target(f.bits));
      return[{label:TR.n252,value:zh+' '+TR.n254,ok:null},{label:TR.n253,value:zt+' '+TR.n254,ok:zh>=zt}]}
    case 'mtp':{const C=D.chain156.concat([H[s.h].hex]);let link=true;for(let k=1;k<C.length;k++)if(fields(C[k]).prev!==hashHex(hex2b(C[k-1])))link=false;
      const t=C.map(x=>fields(x).time),a=t[t.length-2],b=t[t.length-1],m=t.slice(t.length-12,t.length-1).sort((x,y)=>x-y)[5];
      return[{label:TR.n255,value:(C.length-1)+' / '+(C.length-1),ok:link&&hashHex(hex2b(H[s.h].hex))===H[s.h].expect_hash},{label:TR.n256,value:utc(a),ok:null},
             {label:TR.n257,value:utc(b)+' ('+(b-a).toLocaleString('en-US')+TR.n258+')',ok:b-a===s.d},{label:TR.n259,value:utc(m),ok:b>m}]}
    case 'retg':{const h=s.h,A0=H[h-2016],A1=H[h-1],N=H[h],f0=fields(A0.hex),f1=fields(A1.hex),fn=fields(N.hex),sp=f1.time-f0.time,c=Math.min(Math.max(sp,302400),4838400);
      let nt=target(f1.bits)*BigInt(c)/1209600n;const lim=target(0x1d00ffff);if(nt>lim)nt=lim;const bits=compact(nt),raw=1209600/sp,cl=1209600/c;
      const lk=fn.prev===hashHex(hex2b(A1.hex))&&hashHex(hex2b(A0.hex))===A0.expect_hash&&hashHex(hex2b(A1.hex))===A1.expect_hash;
      return[{label:TR.n264+' ('+(h-2016).toLocaleString('en-US')+', '+(h-1).toLocaleString('en-US')+' → '+h.toLocaleString('en-US')+')',value:lk?'OK':'✗',ok:lk},
             {label:TR.n260,value:(sp/86400).toFixed(2)+TR.n261,ok:null},
             {label:TR.n262,value:'×'+raw.toFixed(3)+(c!==sp?' → ×'+cl.toFixed(0):'')+' ('+((cl-1)*100>=0?'+':'−')+Math.abs((cl-1)*100).toFixed(2)+'%)',ok:null},
             {label:TR.n263,value:bits.toString(16).padStart(8,'0'),ok:bits===fn.bits}]}
    case 'pay':{let n=0n;for(const c of s.addr)n=n*58n+BigInt('123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'.indexOf(c));const b=new Uint8Array(25);for(let i=24;i>=0;i--){b[i]=Number(n&255n);n>>=8n}
      const ok=b2hex(dsha(b.slice(0,21)).slice(0,4))===b2hex(b.slice(21)),h=b2hex(b.slice(1,21)),o=outputs(R[s.raw]).filter(o=>o.spk===(b[0]===5?'a914'+h+'87':'76a914'+h+'88ac'));
      return[{label:TR.n277,value:'0'+b[0]+' · '+h,ok:ok&&(b[0]===0||b[0]===5)},{label:TR.n278,value:o.length?fmtBTC(o[0].sats)+' BTC':'—',ok:o.length===1&&fmtBTC(o[0].sats)===s.amt}]}
    case 'burn':{const t=parseTx(R[s.raw]),o=t.outs.filter(o=>o.spk==='76a90088ac'),b=o.length?hex2b(o[0].spk):new Uint8Array(),N={0x76:'OP_DUP',0xa9:'OP_HASH160',0:'OP_0',0x88:'OP_EQUALVERIFY',0xac:'OP_CHECKSIG'};
      return[{label:TR.n298,value:Array.from(b).map(x=>N[x]).join(' '),ok:o.length===1},{label:TR.n299,value:'0 ≠ 20 bytes',ok:b.length===5&&b[2]===0},{label:TR.n300,value:o.length?fmtBTC(o[0].sats)+' BTC':'—',ok:o.length===1&&fmtBTC(o[0].sats)===s.amt}]}
    case 'ladder':{const o=outputs(R[s.raw]),ok=o.length===256&&o.every((x,k)=>x.sats===100000n*BigInt(k+1)&&/^76a914[0-9a-f]{40}88ac$/.test(x.spk)),t=o.reduce((a,x)=>a+x.sats,0n);
      return[{label:TR.n301,value:o.length+' · '+fmtBTC(o[0].sats)+', '+fmtBTC(o[1].sats)+', … '+fmtBTC(o[o.length-1].sats)+' BTC',ok},{label:TR.n302,value:fmtBTC(t)+' BTC',ok:t===3289600000n}]}
    case 'pkey':{const P=2n**256n-2n**32n-977n,md=x=>(x%P+P)%P,inv=a=>{let r0=md(a),r1=P,s0=1n,s1=0n;while(r1){const q=r0/r1;[r0,r1]=[r1,r0-q*r1];[s0,s1]=[s1,s0-q*s1]}return md(s0)},
      ad=(A,B)=>{if(!A)return B;const l=A[0]===B[0]?md(3n*A[0]*A[0]*inv(2n*A[1])):md((B[1]-A[1])*inv(B[0]-A[0])),x=md(l*l-A[0]-B[0]);return[x,md(l*(A[0]-x)-A[1])]};
      let k=BigInt('0x'+s.k),G=[0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798n,0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8n],Q=null;const bits=k.toString(2).length;
      while(k){if(k&1n)Q=ad(Q,G);G=ad(G,G);k>>=1n}const pub=(Q[1]&1n?'03':'02')+Q[0].toString(16).padStart(64,'0'),t=parseTx(R[s.raw]),ps=pushes(t.ins[0].script),sp=ps.length?b2hex(ps[ps.length-1]):'';
      return[{label:TR.n303,value:'0x'+s.k+' ('+bits+' '+TR.n254+')',ok:bits===s.bits},{label:TR.n304,value:pub,ok:null},{label:TR.n305,value:sp,ok:pub===sp},{label:TR.n306,value:t.ins[0].prev,ok:t.ins[0].prev===s.prev}]}
    case 'v3':{const C=D.chain363;let link=true;for(let k=1;k<C.length;k++)if(fields(C[k]).prev!==hashHex(hex2b(C[k-1])))link=false;const f=C.map(fields),v=C.map(x=>u32(hex2b(x),0)),h0=363724;
      return[{label:TR.n307,value:(C.length-1)+' / '+(C.length-1),ok:link&&hashHex(hex2b(C[1]))===H[363725].expect_hash&&C[1]===H[363725].hex},{label:TR.n308,value:v.slice(1).join(' '),ok:v.slice(1).every(x=>x>=3)},
             {label:TR.n309,value:utc(f[7].time)+' (+'+(f[7].time-f[6].time).toLocaleString('en-US')+TR.n258+')',ok:f[7].time-f[6].time===2315},{label:TR.n310,value:((f[12].time-f[6].time)/360).toFixed(1)+TR.n311,ok:f[12].time-f[6].time===5859}]}
    case 'since':{const a=Date.parse(s.t0)/1000,b=fields(H[s.h].hex).time,dd=(b-a)/86400;
      return[{label:TR[s.l0||'n312'],value:utc(a),ok:null},{label:TR[s.l1||'n313'],value:utc(b),ok:null},{label:TR.n314,value:dd.toFixed(1)+TR.n261,ok:Math.round(dd)===s.days}]}
    case 'insum':{const t=parseTx(R[s.raw]);let ok=t.ins.length===D[s.k||'bxprev'].length,sum=0n;t.ins.forEach((x,k)=>{const p=D[s.k||'bxprev'][k];if(hashHex(hex2b(p))!==x.prev)ok=false;sum+=outputs(p)[x.vout].sats});
      return[{label:TR.n315+' ('+t.ins.length+')',value:ok?'OK':'✗',ok},{label:TR.n316,value:fmtBTC(sum)+' BTC',ok:ok&&fmtBTC(sum)===s.amt}]}
    case 'segpay':{const C='qpzry9x8gf2tvdw0s3jn54khce6mua7l',G=[0x3b6a57b2,0x26508e6d,0x1ea119fa,0x3d4233dd,0x2a1462b3],pm=x=>{let c=1;for(const y of x){const k=c>>>25;c=((c&0x1ffffff)<<5^y)>>>0;for(let i=0;i<5;i++)if(k>>i&1)c=(c^G[i])>>>0}return c},
      enc=q=>{const v=[0];let acc=0,bits=0;for(const b of q){acc=(acc<<8|b)&0xfff;bits+=8;while(bits>=5){bits-=5;v.push(acc>>bits&31)}}if(bits)v.push(acc<<(5-bits)&31);const m=(pm([3,3,0,2,3].concat(v,[0,0,0,0,0,0]))^1)>>>0;return'bc1'+v.map(x=>C[x]).join('')+[0,1,2,3,4,5].map(i=>C[m>>>5*(5-i)&31]).join('')},
      o=outputs(R[s.raw]).filter(o=>/^0014[0-9a-f]{40}$/.test(o.spk)&&enc(hex2b(o.spk).slice(2))===s.addr);
      return[{label:TR.n317,value:o.length?s.addr:'—',ok:o.length===1},{label:TR.n300,value:o.length?fmtBTC(o[0].sats)+' BTC':'—',ok:o.length===1&&fmtBTC(o[0].sats)===s.amt}]}
    case 'opret':{const o=outputs(R[s.raw]).filter(o=>o.spk.startsWith('6a')),b=o.length?hex2b(o[0].spk):new Uint8Array(),t=new TextDecoder().decode(b.slice(2));
      return[{label:TR.n343,value:t,ok:o.length===1&&b[1]===b.length-2&&t===s.text}]}
    case 'lines':{const o=outputs(R[s.raw]),l=o.filter(o=>/^76a914[0-9a-f]{40}88ac$/.test(o.spk)).map(o=>hex2b(o.spk.slice(6,46))).filter(b=>b.every(c=>c>31)).map(b=>new TextDecoder().decode(b).trim());
      return[{label:TR.n381,value:l.length+' / '+o.length,ok:l.length===76&&o.length===78},{label:TR.n406,value:l[0]+' … '+(l.find(x=>x.startsWith('Len was'))||'—')+' … '+l[l.length-1],ok:l[0].includes('BEGIN TRIBUTE')&&l[l.length-1].includes('END TRIBUTE')}]}
    case 'clock':{const b=hex2b(H[s.h].hex).slice(68,72),v=u32(b,0);return[{label:TR.n436,value:b2hex(b)+' = '+utc(v),ok:v===fields(H[s.h].hex).time},{label:TR.n437,value:'ffffffff = '+utc(2**32-1),ok:2**32-1===Date.UTC(2106,1,7,6,28,15)/1000},{label:TR.n438,value:utc(2**31),ok:null}]}
    case 'sigcopy':{const a=b2hex(Uint8Array.from(atob(s.b64),c=>c.charCodeAt(0))),t=parseTx(R[s.raw]),sc=t.ins[0].script,b=b2hex(sc.slice(1,1+sc[0]));
      return[{label:TR.n368,value:a,ok:null},{label:TR.n369,value:b,ok:b===a+'01'}]}
    case 'pk':{const o=outputs(R[s.raw])[0].spk;return[{label:TR.n044+s.h+TR.n045,value:o.slice(2,-2),ok:o.length===134&&o.startsWith('4104')&&o.endsWith('ac')}]}
    case 'ins':{const w=b2hex(parseTx(R[s.raw]).wit[0][1]),a=w.indexOf('0063036f7264'),b=w.indexOf('89504e470d0a1a0a');return[{label:TR.n046,value:a>=0&&b>a?TR.n047+' (6f7264 … 89504e47)':TR.j049,ok:a>=0&&b>a}]}
    case 'race':{const p=Math.exp(-s.m/10)*100;return[{label:s.m+TR.n048,value:p.toFixed(1)+'%',ok:p<41&&p>40}]}
    case 'noise':{const p=(1-Math.pow(1-1/s.n,s.s))*100;return[{label:TR.n049+s.n.toLocaleString('en-US')+TR.n050+s.s.toLocaleString('en-US')+TR.n051,value:p.toFixed(1)+'%',ok:null}]}
    case 'fid':{const e=s.g*Math.log10(.995);return[{label:TR.n052+s.g.toLocaleString('en-US')+TR.n053,value:'10^'+Math.round(e),ok:null}]}
    case 'vmask':return s.hs.flatMap(h=>{const v=fields(H[h].hex).version>>>0,m=(v&0x1fffe000)>>>0;return[{label:TR.n492+Number(h).toLocaleString('en-US'),value:'0x'+v.toString(16).padStart(8,'0'),ok:null},{label:TR.n493,value:m?TR.n494+' · 0x'+m.toString(16).padStart(8,'0'):TR.n495,ok:null}]});
    case 'nouts':{const o=outputs(R[s.raw]),t=o.reduce((a,x)=>a+x.sats,0n);return[{label:TR.n496,value:o.length.toLocaleString('en-US'),ok:o.length===s.n},{label:TR.n497,value:fmtBTC(t)+' BTC',ok:fmtBTC(t)===s.sum}]}
    case 'work':return s.hs.map(h=>{const w=(1n<<256n)/(target(fields(H[h].hex).bits)+1n);return{label:TR.n498+Number(h).toLocaleString('en-US'),value:w.toLocaleString('en-US')+' '+TR.n499,ok:w.toString()===s.w[h]}});
    case 'lsb':{const inR=x=>x<=9||(x>=19&&x<=58);return s.hs.map(k=>{const f=fields(H[k].hex);return{label:TR.j061+Number(k).toLocaleString('en-US')+TR.j062,value:f.lsb+(inR(f.lsb)?TR.j063:TR.j064),ok:null}})}
  }
  return[{label:TR.j065,value:s.t,ok:false}];
}

/* Fast miner for the "mine a block" demo: the first 64 header bytes are hashed once (midstate),
   then only the last 16 bytes, which hold the nonce, are hashed again for each try. */
function compress(H,W){
  for(let t=16;t<64;t++){const a=W[t-15],b=W[t-2];W[t]=(W[t-16]+(rotr(a,7)^rotr(a,18)^(a>>>3))+W[t-7]+(rotr(b,17)^rotr(b,19)^(b>>>10)))|0}
  let a=H[0],b=H[1],c=H[2],d=H[3],e=H[4],f=H[5],g=H[6],h=H[7];
  for(let t=0;t<64;t++){
    const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K256[t]+W[t])|0;
    const t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;
    h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;
  }
  H[0]=(H[0]+a)|0;H[1]=(H[1]+b)|0;H[2]=(H[2]+c)|0;H[3]=(H[3]+d)|0;H[4]=(H[4]+e)|0;H[5]=(H[5]+f)|0;H[6]=(H[6]+g)|0;H[7]=(H[7]+h)|0;
}
function makeMiner(head76){
  const dv=new DataView(head76.buffer,head76.byteOffset,76),mid=Int32Array.from(H256),W=new Int32Array(64);
  for(let t=0;t<16;t++)W[t]=dv.getUint32(t*4);compress(mid,W);
  const w0=dv.getUint32(64),w1=dv.getUint32(68),w2=dv.getUint32(72),H1=new Int32Array(8),H2=new Int32Array(8);
  return function(nonce){
    H1.set(mid);W.fill(0);W[0]=w0;W[1]=w1;W[2]=w2;
    W[3]=((nonce&0xff)<<24)|((nonce>>>8&0xff)<<16)|((nonce>>>16&0xff)<<8)|(nonce>>>24);
    W[4]=0x80000000|0;W[15]=640;compress(H1,W);
    H2.set(H256);W.fill(0);for(let i=0;i<8;i++)W[i]=H1[i];W[8]=0x80000000|0;W[15]=256;compress(H2,W);
    return H2;
  };
}
/* Leading zero hex digits of the hash as people read it (byte order reversed). */
function lzHex(H2){let n=0;for(let i=7;i>=0;i--){const w=H2[i];for(const sh of[0,8,16,24]){const by=(w>>>sh)&0xff;if(by===0){n+=2;continue}return n+(by<16?1:0)}}return n}
function stateHex(H2){let s='';for(let i=7;i>=0;i--){const w=H2[i];for(const sh of[0,8,16,24])s+=((w>>>sh)&0xff).toString(16).padStart(2,'0')}return s}
const leadZeros=h=>h.length-h.replace(/^0+/,'').length;
if(typeof module!=='undefined')module.exports={parseTx,readable,sha256,hashHex,hex2b,b2hex,fields,merkle,runStep,compact,target,utc,makeMiner,lzHex,stateHex,leadZeros,dsha};

/* Original inline-SVG illustrations and small "try it" panels for each entry. Colors come from CSS variables. */
const xe=s=>String(s).replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const tx=(x,y,size,cls,t,ex)=>(size=Math.max(size,12),'<text x="'+x+'" y="'+y+'" font-size="'+size+'" class="'+cls+'"'+(ex?' '+ex:'')+'>'+xe(t)+'</text>');
const svgOpen=(w,h,label)=>'<svg viewBox="0 0 '+w+' '+h+'" role="img" aria-label="'+xe(label)+'">';
const arrowHead=(x,y,dir,cls)=>{const d=dir==='r'?[[x,y],[x-9,y-5],[x-9,y+5]]:dir==='l'?[[x,y],[x+9,y-5],[x+9,y+5]]:dir==='d'?[[x,y],[x-5,y-9],[x+5,y-9]]:[[x,y],[x-5,y+9],[x+5,y+9]];return'<polygon points="'+d.map(p=>p.join(',')).join(' ')+'" class="'+cls+'"/>'};
const krNum=n=>{n=Math.round(n);if(!isFinite(n))return'–';if(typeof LANG!=='undefined'&&LANG!=='ko'){if(n<1e7)return n.toLocaleString('en-US');try{return new Intl.NumberFormat(LOC,{notation:'compact',compactDisplay:'long',maximumFractionDigits:1}).format(n)}catch(err){return n.toLocaleString('en-US')}}if(n<10000)return n.toLocaleString('en-US');const u=[[1e16,'\uacbd'],[1e12,'\uc870'],[1e8,'\uc5b5'],[1e4,'\ub9cc']];let out=[],r=n;
  for(const [v,name] of u){if(r>=v){const q=Math.floor(r/v);out.push(q.toLocaleString('en-US')+name);r-=q*v}}if(r>0&&out.length<2)out.push(r.toLocaleString('en-US'));return out.slice(0,2).join(' ')};
const fmtDur=s=>{s=Math.round(s);const d=Math.floor(s/86400),h=Math.floor(s%86400/3600),m=Math.floor(s%3600/60);return(d?d+TR.j066:'')+(h||d?h+TR.j067:'')+m+TR.j068};

/* Dots on the 0–255 strip; dots closer than 9px stack in levels. */
function dotRow(vals,y0,step,inCls,outCls){const X=v=>14+v/255*372,inR=x=>x<=9||(x>=19&&x<=58),placed=[];let s='';
  vals.slice().sort((a,b)=>a-b).forEach(v=>{const x=X(v);let lv=0;while(placed.some(p=>p.lv===lv&&Math.abs(p.x-x)<9))lv++;placed.push({x,lv});
    s+='<circle cx="'+x.toFixed(1)+'" cy="'+(y0+lv*step)+'" r="4" class="'+(inR(v)?inCls:outCls)+'" stroke-width="1.6"/>'});return s}
/* Birthday page: the first block of a calendar day in every year. Block headers come from <month>.json; the hash is computed here.
   The chosen day stays after # in the address, which browsers do not send to the server. */
{const C=JSON.parse(document.getElementById('bd-cfg').textContent),U=C.ui,$=id=>document.getElementById(id),
  esc=s=>String(s).replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c])),T=(k,o)=>U[k].replace(/\{(\w+)\}/g,(m,x)=>o[x]);
LOC=C.loc;
const MDAYS=[31,29,31,30,31,30,31,31,30,31,30,31],p2=n=>String(n).padStart(2,'0'),N=v=>Number(v).toLocaleString('en-US'),calm=matchMedia('(prefers-reduced-motion: reduce)').matches;
const dfmt=(y,m,d,o)=>new Intl.DateTimeFormat(LOC,{month:'long',day:'numeric',timeZone:'UTC',...o}).format(new Date(Date.UTC(y,m-1,d)));
const M=$('bd-m'),D=$('bd-d'),box=$('bd-card'),say=t=>{$('bd-say').textContent=t},packs={};let rows=[],cur=null,seq=0;
const pack=m=>packs[m]||(packs[m]=fetch(p2(m)+'.json?v='+C.v).then(r=>{if(!r.ok)throw Error(String(r.status));return r.json()}).catch(e=>{delete packs[m];throw e}));
const fillD=()=>{const n=MDAYS[M.value-1],v=Math.min(D.value||1,n);D.innerHTML=[...Array(n)].map((_,i)=>'<option value="'+(i+1)+'">'+esc(C.days?C.days.replace('{n}',i+1):i+1)+'</option>').join('');D.value=v};
const pick=(y,roll)=>{const r=rows.find(x=>x[0]===y);if(!r)return;const h=r[1],hdr=Uint8Array.from(atob(r[2]),c=>c.charCodeAt(0)),f=fields(b2hex(hdr)),hash=hashHex(hdr),ok=BigInt('0x'+hash)<=target(f.bits),z=hash.match(/^0*/)[0].length;
  cur={y,h,hash,time:f.time,z,day:dfmt(y,+M.value,+D.value,{year:'numeric'}),md:dfmt(y,+M.value,+D.value),coin:(50/2**Math.floor(h/210000)).toString()+' BTC'};
  box.innerHTML='<p class="f">'+esc(T('first',{d:cur.day}))+'</p><p class="n" id="bd-n">#'+N(h)+'</p><dl><div><dt>'+esc(U.time)+'</dt><dd>'+esc(utc(f.time))+'</dd></div><div><dt>'+esc(U.reward)+'</dt><dd>'+esc(cur.coin)+'</dd></div></dl>'+
    '<div><p class="f">'+esc(U.hash)+'</p><code><b>'+hash.slice(0,z)+'</b>'+hash.slice(z)+'</code></div><p class="ok">'+esc(ok?U.ok:U.bad)+' <a href="https://mempool.space/block/'+hash+'" target="_blank" rel="noopener">'+esc(U.look)+'</a></p>';
  document.querySelectorAll('#bd-y button').forEach(b=>b.setAttribute('aria-pressed',String(+b.dataset.y===y)));say('');
  if(roll&&!calm&&h>9){const el=$('bd-n'),t0=performance.now(),go=t=>{if(!el.isConnected)return;const k=Math.min(1,(t-t0)/550);el.textContent='#'+N(Math.round(h*(1-(1-k)**3)));if(k<1)requestAnimationFrame(go)};requestAnimationFrame(go)}};
const near=()=>{const at=(m,d)=>Date.UTC(2012,m-1,d)/864e5,x=at(+M.value,+D.value),L=C.story.map(s=>{const k=Math.abs(at(+s.d.slice(0,2),+s.d.slice(3))-x);return{...s,k:Math.min(k,366-k)}}),k=Math.min(...L.map(s=>s.k));
  $('bd-near').innerHTML=L.filter(s=>s.k===k).map(s=>'<a href="'+esc(s.u)+'"><i>'+esc(k===0?U.same:k===1?U.off1:T('off',{n:k}))+' · '+esc(s.w)+'</i><b>'+esc(s.t)+'</b></a>').join('')};
const show=async(roll,keep)=>{const my=++seq,m=+M.value,d=+D.value;near();try{const p=await pack(m);if(my!==seq)return;rows=p[p2(d)]||[];
    $('bd-y').innerHTML=rows.map(r=>'<li><button type="button" data-y="'+r[0]+'">'+r[0]+'</button></li>').join('');pick(rows.some(r=>r[0]===keep)?keep:rows[0][0],roll)}
  catch(e){if(my===seq){cur=null;$('bd-y').innerHTML='';box.innerHTML='<p class="f">'+esc(U.err)+'</p>'}}};
const mark=()=>{try{history.replaceState(null,'','#'+p2(M.value)+p2(D.value))}catch(e){}};
const read=()=>{const q=/^#(\d\d)(\d\d)$/.exec(location.hash);if(!q||+q[1]<1||+q[1]>12||+q[2]<1||+q[2]>MDAYS[q[1]-1])return false;M.value=+q[1];fillD();D.value=+q[2];return true};
M.innerHTML=[...Array(12)].map((_,i)=>'<option value="'+(i+1)+'">'+esc(new Intl.DateTimeFormat(LOC,{month:'long',timeZone:'UTC'}).format(new Date(Date.UTC(2012,i,1))))+'</option>').join('');
{const t=new Date();if(!read()){M.value=t.getMonth()+1;fillD();D.value=t.getDate()}show(true)}
M.onchange=()=>{fillD();mark();show(true)};D.onchange=()=>{mark();show(true)};
addEventListener('hashchange',()=>{if(read()){show(true);box.scrollIntoView({block:'nearest'})}});
$('bd-r').onclick=()=>{M.value=1+Math.floor(Math.random()*12);fillD();D.value=1+Math.floor(Math.random()*MDAYS[M.value-1]);mark();show(true)};
$('bd-y').onclick=e=>{const b=e.target.closest('button');if(b){pick(+b.dataset.y,true);box.scrollIntoView({block:'nearest',behavior:calm?'auto':'smooth'})}};
/* the card: a 1080 x 1080 picture drawn here */
const card=async()=>{if(!cur)return null;const W=1080,c=document.createElement('canvas');c.width=c.height=W;const x=c.getContext('2d'),I='#120d0b',A='#ff5a2e',big='"Sofia Sans Condensed","'+C.font+'",sans-serif',body='"Instrument Sans","'+C.font+'",sans-serif';
  try{await Promise.all([['800 90px "Sofia Sans Condensed"','0#'],['800 40px "'+C.font+'"',U.og+C.brand],['600 30px "'+C.font+'"',T('first',{d:cur.day})],['600 30px "JetBrains Mono"','0a']].map(f=>document.fonts.load(f[0],f[1])))}catch(e){}
  const line=(t,X,Y,w,s,f,max)=>{do{x.font=w+' '+s+'px '+f}while(x.measureText(t).width>max&&(s-=2)>16);x.fillText(t,X,Y)};
  x.fillStyle=A;x.fillRect(0,0,W,W);x.fillStyle=I;line(T('first',{d:cur.day}),70,130,'600',42,body,940);line('#'+N(cur.h),62,410,'800',300,big,950);
  for(let i=0;i<4;i++){const X=70+i*150,Y=490;if(i===2)x.fillRect(X,Y,104,104);else{x.lineWidth=6;x.strokeRect(X+3,Y+3,98,98)}if(i<3)x.fillRect(X+104,Y+49,46,6)}
  x.font='600 38px "JetBrains Mono",monospace';for(let r=0;r<3;r++)for(let i=0;i<24;i++){const k=r*24+i,ch=cur.hash[k];if(!ch)break;x.globalAlpha=k<cur.z?1:.66;x.fillText(ch,70+i*39,690+r*54)}x.globalAlpha=1;
  x.fillRect(0,W-200,W,200);x.fillStyle=A;line(U.og,70,W-108,'800',62,big,940);line(C.brand+' · '+C.url.replace('https://',''),70,W-48,'600',30,body,940);
  return new Promise(r=>c.toBlob(r,'image/png'))};
const link=()=>C.url+'#'+p2(M.value)+p2(D.value),name=()=>'bitcoin-block-'+cur.h+'.png';
$('bd-share').onclick=async()=>{if(!cur)return;const text=T('sharet',{d:cur.day,h:N(cur.h)}),url=link();
  if(navigator.share&&matchMedia('(pointer:coarse)').matches){try{await navigator.share({text,url});return}catch(e){if(e.name==='AbortError')return}}
  try{await navigator.clipboard.writeText(text+'\n'+url);say(U.copied)}catch(e){say(U.copyfail)}};
$('bd-save').onclick=async()=>{const b=await card();if(!b)return;const f=new File([b],name(),{type:'image/png'});
  if(matchMedia('(pointer:coarse)').matches&&navigator.canShare&&navigator.canShare({files:[f]})){try{await navigator.share({files:[f]});return}catch(e){if(e.name==='AbortError')return}}
  const u=URL.createObjectURL(b),a=document.createElement('a');a.href=u;a.download=name();document.body.appendChild(a);a.click();a.remove();setTimeout(()=>URL.revokeObjectURL(u),4000)};}
