// png-squeeze-01 entry: squeeze 1280x720 RGBA screenshots into the smallest lossless PNG (bit depth 8,
// colour types 0/2/3/4/6, only IHDR/PLTE/tRNS/IDAT/IEND). For each screenshot it screens the lossless
// forms (palette by count, luminance and adjacency-TSP order; grey/grey+alpha; RGB/RGBA with a tRNS key
// when one transparent value allows it) against per-row filter candidates (none, Paeth, minimum-sum,
// fewest-pairs and a dictionary brute force), weighs them with zlib, then writes the winner with an
// optimal-parsing DEFLATE encoder (hash-chain match search, dynamic-programming parse iterated against
// its own Huffman costs, adaptive block splitting). Deterministic: fixed work per image, no clock, no
// network, Node built-ins only. Reads /input/<id>/image.png, writes /output/<id>/image.png.
import { copyFileSync, mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { deflateSync, inflateSync } from 'node:zlib';

// Optimal-parse DEFLATE (zopfli-style lite), deterministic, integer costs.
const LEN_BASE=[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258];
const LEN_EXTRA=[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0];
const DIST_BASE=[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577];
const DIST_EXTRA=[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];
const LEN_SYM=new Int32Array(259), LEN_XB=new Int32Array(259), LEN_XV=new Int32Array(259);
for(let s=0;s<29;s++){ const base=LEN_BASE[s], xb=LEN_EXTRA[s]; const hi=s===28?258:base+(1<<xb)-1; for(let L=base;L<=hi;L++){LEN_SYM[L]=257+s; LEN_XB[L]=xb; LEN_XV[L]=L-base;} }
const DIST_SYM=new Int32Array(32769), DIST_XB=new Int32Array(32769), DIST_XV=new Int32Array(32769);
for(let s=0;s<30;s++){ const base=DIST_BASE[s], xb=DIST_EXTRA[s]; const hi=base+(1<<xb)-1; for(let d=base;d<=hi;d++){DIST_SYM[d]=s; DIST_XB[d]=xb; DIST_XV[d]=d-base;} }
const CAND=[]; for(let m=0;m<=258;m++){ const a=[]; if(m>=3){ for(let L=3;L<=Math.min(m,10);L++) a.push(L); for(let s=8;s<29;s++){ const hi=s===28?258:LEN_BASE[s]+(1<<LEN_EXTRA[s])-1; const v=Math.min(m,hi); if(v>=LEN_BASE[s]&&v>10) a.push(v);} } CAND.push(a); }

function bucketize(hashes, HS){
  const n=hashes.length;
  const start=new Int32Array(HS+1);
  for(let i=0;i<n;i++) start[hashes[i]+1]++;
  for(let b=0;b<HS;b++) start[b+1]+=start[b];
  const pos=new Int32Array(n); const rank=new Int32Array(n);
  const cursor=new Int32Array(HS); for(let b=0;b<HS;b++) cursor[b]=start[b];
  for(let i=0;i<n;i++){ const idx=cursor[hashes[i]]++; pos[idx]=i; rank[i]=idx; }
  return {start,pos,rank};
}
function findMatches(data, maxChain, hashBits=18, deep=true){
  const n=data.length;
  const mLen=new Uint16Array(n), mDist=new Int32Array(n);
  const HS=1<<hashBits;
  // pass 1: 4-byte hash buckets, deep search for matches of length>=4
  if(n>=4){
    const hashes=new Int32Array(n);
    for(let i=0;i+3<n;i++) hashes[i]=(Math.imul((data[i]<<24)|(data[i+1]<<16)|(data[i+2]<<8)|data[i+3],2654435761)>>>(32-hashBits))&(HS-1);
    const {start,pos,rank}=bucketize(hashes,HS);
    for(let i=0;i+3<n;i++){
      const h=hashes[i]; const maxPossible=Math.min(258,n-i);
      let bestLen=0,bestDist=0; let chain=maxChain; let sinceImprove=0;
      let idx=rank[i]-1; const lo=start[h];
      while(idx>=lo){
        const cand=pos[idx--];
        if(i-cand>32768) break;
        if(bestLen===0 || (data[cand+bestLen]===data[i+bestLen] && data[cand+bestLen-1]===data[i+bestLen-1])){
          let len=0; const lim=maxPossible;
          while(len+4<=lim){
            const a=(data[cand+len]|(data[cand+len+1]<<8)|(data[cand+len+2]<<16)|(data[cand+len+3]<<24))>>>0;
            const b=(data[i+len]|(data[i+len+1]<<8)|(data[i+len+2]<<16)|(data[i+len+3]<<24))>>>0;
            if(a!==b) break;
            len+=4;
          }
          while(len<lim && data[cand+len]===data[i+len]) len++;
          if(len>bestLen){ bestLen=len; bestDist=i-cand; sinceImprove=0; if(len>=258) break; if(len>=160 && chain>24) chain=24; else if(!deep && len>=64 && chain>48) chain=48; }
        }
        if(--chain<=0) break;
        if(bestLen>=32 && ++sinceImprove>(deep?1000000000:96)) break;
      }
      if(bestLen>=4){ mLen[i]=bestLen; mDist[i]=bestDist; }
    }
  }
  // pass 2: 3-byte hash buckets, length-3 matches where pass 1 found none
  if(n>=3){
    const hashes=new Int32Array(n);
    for(let i=0;i+2<n;i++) hashes[i]=(Math.imul((data[i]<<16)|(data[i+1]<<8)|data[i+2],2654435761)>>>(32-hashBits))&(HS-1);
    const {start,pos,rank}=bucketize(hashes,HS);
    for(let i=0;i+2<n;i++){
      if(mLen[i]>=3) continue;
      const h=hashes[i]; let idx=rank[i]-1; const lo=start[h]; let chain=128;
      while(idx>=lo){
        const cand=pos[idx--];
        if(i-cand>32768) break;
        if(data[cand]===data[i]&&data[cand+1]===data[i+1]&&data[cand+2]===data[i+2]){ mLen[i]=3; mDist[i]=i-cand; break; }
        if(--chain<=0) break;
      }
    }
  }
  return {mLen,mDist};
}

function codeLengths(freq, maxBits){
  const n=freq.length; const lens=new Uint8Array(n);
  const used=[]; for(let i=0;i<n;i++) if(freq[i]>0) used.push(i);
  if(used.length===0) return lens;
  if(used.length===1){ lens[used[0]]=1; return lens; }
  const leaves=used.map(s=>({w:freq[s],syms:[s]})).sort((a,b)=>a.w-b.w||a.syms[0]-b.syms[0]);
  let items=leaves;
  for(let it=0;it<maxBits-1;it++){
    const pkgs=[];
    for(let i=0;i+1<items.length;i+=2) pkgs.push({w:items[i].w+items[i+1].w,syms:items[i].syms.concat(items[i+1].syms)});
    const merged=[]; let a=0,b=0;
    while(a<leaves.length||b<pkgs.length){
      if(b>=pkgs.length||(a<leaves.length&&leaves[a].w<=pkgs[b].w)) merged.push(leaves[a++]);
      else merged.push(pkgs[b++]);
    }
    items=merged;
  }
  const take=Math.min(items.length,2*used.length-2);
  for(let i=0;i<take;i++) for(const s of items[i].syms) lens[s]++;
  return lens;
}
function canonical(lens){
  let maxB=0; for(let i=0;i<lens.length;i++) if(lens[i]>maxB) maxB=lens[i];
  const bl=new Int32Array(maxB+1);
  for(let i=0;i<lens.length;i++) if(lens[i]) bl[lens[i]]++;
  const next=new Int32Array(maxB+1); let code=0;
  for(let b=1;b<=maxB;b++){ code=(code+bl[b-1])<<1; next[b]=code; }
  const rev=new Int32Array(lens.length);
  for(let i=0;i<lens.length;i++){ const l=lens[i]; if(l){ let c=next[l]++,r=0; for(let k=0;k<l;k++){ r=(r<<1)|(c&1); c>>=1; } rev[i]=r; } }
  return rev;
}
class BitWriter{
  constructor(countOnly=false){ this.buf=new Uint8Array(1<<16); this.len=0; this.bitBuf=0; this.bitCnt=0; this.countOnly=countOnly; this.bits=0; }
  grow(need){ if(this.len+need>this.buf.length){ const nb=new Uint8Array(Math.max(this.buf.length*2,this.len+need)); nb.set(this.buf.subarray(0,this.len)); this.buf=nb; } }
  writeBits(val,cnt){ if(this.countOnly){ this.bits+=cnt; return; } this.bitBuf|=(val<<this.bitCnt); this.bitCnt+=cnt; while(this.bitCnt>=8){ this.grow(1); this.buf[this.len++]=this.bitBuf&255; this.bitBuf>>>=8; this.bitCnt-=8; } }
  writeCode(revCode,len){ this.writeBits(revCode,len); }
  finish(){ if(this.bitCnt>0){ this.grow(1); this.buf[this.len++]=this.bitBuf&255; this.bitBuf=0; this.bitCnt=0; } return this.buf.subarray(0,this.len); }
}

function greedyFreqs(data,start,end,mLen,mDist,litFreq,distFreq){
  litFreq.fill(0); distFreq.fill(0);
  let i=start;
  while(i<end){
    let ml=mLen[i]; if(ml>end-i) ml=end-i;
    if(ml>=3){
      if(i+1<end && mLen[i+1]>ml+1){ litFreq[data[i]]++; i++; continue; }
      litFreq[LEN_SYM[ml]]++; distFreq[DIST_SYM[mDist[i]]]++; i+=ml;
    } else { litFreq[data[i]]++; i++; }
  }
  litFreq[256]++;
}

// syms stored in parallel arrays: kind 0=literal (a=byte), 1=match (a=len,b=dist). Returns count.
function dpParse(data,start,end,mLen,mDist,litLens,distLens,choicePos,choiceDist,symKind,symA,symB,cost){
  const m=end-start;
  const INF=1<<30;
  cost.fill(INF,0,m+1); cost[0]=0;
  const litCost=new Int32Array(288); for(let s=0;s<288;s++) litCost[s]=litLens[s]||16;
  const lenCost=new Int32Array(259); for(let L=3;L<=258;L++) lenCost[L]=litCost[LEN_SYM[L]]+LEN_XB[L];
  const distCost=new Int32Array(30); for(let s=0;s<30;s++) distCost[s]=distLens[s]||16;
  for(let i=0;i<m;i++){
    const ci=cost[i]; if(ci===INF) continue;
    const gi=start+i;
    const lc=ci+litCost[data[gi]];
    if(lc<cost[i+1]){ cost[i+1]=lc; choicePos[i+1]=i; choiceDist[i+1]=0; }
    let ml=mLen[gi];
    if(ml>=3){
      if(ml>m-i) ml=m-i;
      if(ml>=3){
        const d=mDist[gi]; const dc=distCost[DIST_SYM[d]]+DIST_XB[d];
        const cands=CAND[ml];
        for(let k=0;k<cands.length;k++){
          const L=cands[k]; const c=ci+lenCost[L]+dc;
          if(c<cost[i+L]){ cost[i+L]=c; choicePos[i+L]=i; choiceDist[i+L]=d; }
        }
      }
    }
  }
  let count=0; let pos=m;
  // backtrack into arrays from the end using a temp stack of positions
  const stackPos=[]; const stackDist=[];
  while(pos>0){ const prev=choicePos[pos]; stackPos.push(prev); stackDist.push(choiceDist[pos]); pos=prev; }
  for(let k=stackPos.length-1;k>=0;k--){
    const prev=stackPos[k], d=stackDist[k];
    const next=k===0?m:stackPos[k-1];
    if(d===0){ symKind[count]=0; symA[count]=data[start+prev]; symB[count]=0; }
    else { symKind[count]=1; symA[count]=next-prev; symB[count]=d; }
    count++;
  }
  return count;
}
function freqsOf(count,symKind,symA,symB,litFreq,distFreq){ litFreq.fill(0); distFreq.fill(0); for(let k=0;k<count;k++){ if(symKind[k]===0) litFreq[symA[k]]++; else { litFreq[LEN_SYM[symA[k]]]++; distFreq[DIST_SYM[symB[k]]]++; } } litFreq[256]++; }

function writeBlock(w,count,symKind,symA,symB,isFinal,dyn){
  if(dyn){
    const {litLens,distLens,litCodes,distCodes,hlit,hdist,clLens,clCodes,hclen,rle}=dyn;
    w.writeBits(isFinal?1:0,1); w.writeBits(2,2);
    w.writeBits(hlit-257,5); w.writeBits(hdist-1,5); w.writeBits(hclen-4,4);
    const ORDER=[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15];
    for(let i=0;i<hclen;i++) w.writeBits(clLens[ORDER[i]],3);
    for(let k=0;k<rle.length;k++){ const r=rle[k]; w.writeCode(clCodes[r.sym],clLens[r.sym]); if(r.xb) w.writeBits(r.xv,r.xb); }
    for(let k=0;k<count;k++){
      if(symKind[k]===0){ const b=symA[k]; w.writeCode(litCodes[b],litLens[b]); }
      else { const L=symA[k],d=symB[k]; const ls=LEN_SYM[L]; w.writeCode(litCodes[ls],litLens[ls]); if(LEN_XB[L]) w.writeBits(LEN_XV[L],LEN_XB[L]); const ds=DIST_SYM[d]; w.writeCode(distCodes[ds],distLens[ds]); if(DIST_XB[d]) w.writeBits(DIST_XV[d],DIST_XB[d]); }
    }
    w.writeCode(litCodes[256],litLens[256]);
  } else {
    w.writeBits(isFinal?1:0,1); w.writeBits(1,2);
    const fLitLens=new Uint8Array(288); for(let i=0;i<144;i++)fLitLens[i]=8; for(let i=144;i<256;i++)fLitLens[i]=9; for(let i=256;i<280;i++)fLitLens[i]=7; for(let i=280;i<288;i++)fLitLens[i]=8;
    const fDistLens=new Uint8Array(30).fill(5);
    const fLitCodes=canonical(fLitLens), fDistCodes=canonical(fDistLens);
    for(let k=0;k<count;k++){
      if(symKind[k]===0){ const b=symA[k]; w.writeCode(fLitCodes[b],fLitLens[b]); }
      else { const L=symA[k],d=symB[k]; const ls=LEN_SYM[L]; w.writeCode(fLitCodes[ls],fLitLens[ls]); if(LEN_XB[L]) w.writeBits(LEN_XV[L],LEN_XB[L]); const ds=DIST_SYM[d]; w.writeCode(fDistCodes[ds],5); if(DIST_XB[d]) w.writeBits(DIST_XV[d],DIST_XB[d]); }
    }
    w.writeCode(fLitCodes[256],fLitLens[256]);
  }
}
function prepareDyn(count,symKind,symA,symB){
  const litFreq=new Float64Array(288), distFreq=new Float64Array(30);
  freqsOf(count,symKind,symA,symB,litFreq,distFreq);
  let litLens=codeLengths(litFreq,15); let distLens=codeLengths(distFreq,15);
  let distUsed=0,lastUsed=-1; for(let i=0;i<30;i++) if(distLens[i]){distUsed++;lastUsed=i;}
  if(distUsed===0){ distLens[0]=1; distLens[1]=1; }
  else if(distUsed===1){ distLens[lastUsed===0?1:0]=1; }
  const litCodes=canonical(litLens), distCodes=canonical(distLens);
  let hlit=288; while(hlit>257&&litLens[hlit-1]===0) hlit--;
  let hdist=30; while(hdist>1&&distLens[hdist-1]===0) hdist--;
  const seq=[]; for(let i=0;i<hlit;i++) seq.push(litLens[i]); for(let i=0;i<hdist;i++) seq.push(distLens[i]);
  const rle=[];
  for(let i=0;i<seq.length;){
    const v=seq[i]; let run=1; while(i+run<seq.length&&seq[i+run]===v) run++;
    if(v===0){ let r=run; while(r>=11){ const take=Math.min(r,138); rle.push({sym:18,xv:take-11,xb:7}); r-=take; } if(r>=3){ rle.push({sym:17,xv:r-3,xb:3}); r=0; } while(r>0){ rle.push({sym:0,xv:0,xb:0}); r--; } }
    else { rle.push({sym:v,xv:0,xb:0}); let r=run-1; while(r>=3){ const take=Math.min(r,6); rle.push({sym:16,xv:take-3,xb:2}); r-=take; } while(r>0){ rle.push({sym:v,xv:0,xb:0}); r--; } }
    i+=run;
  }
  const clFreq=new Float64Array(19); for(const r of rle) clFreq[r.sym]++;
  let clLens=codeLengths(clFreq,7);
  let clUsed=0,clLast=-1; for(let i=0;i<19;i++) if(clLens[i]){clUsed++;clLast=i;}
  if(clUsed===1){ clLens[clLast===0?1:0]=1; }
  const ORDER=[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15];
  let hclen=19; while(hclen>4&&clLens[ORDER[hclen-1]]===0) hclen--;
  const clCodes=canonical(clLens);
  return {litLens,distLens,litCodes,distCodes,hlit,hdist,clLens,clCodes,hclen,rle};
}
function blockBits(count,symKind,symA,symB){
  const dyn=prepareDyn(count,symKind,symA,symB);
  const cDyn=new BitWriter(true); writeBlock(cDyn,count,symKind,symA,symB,false,dyn);
  const cFix=new BitWriter(true); writeBlock(cFix,count,symKind,symA,symB,false,null);
  return Math.min(cDyn.bits,cFix.bits);
}
function encodeBlock(bw,count,symKind,symA,symB,isFinal){
  const dyn=prepareDyn(count,symKind,symA,symB);
  const cDyn=new BitWriter(true); writeBlock(cDyn,count,symKind,symA,symB,isFinal,dyn);
  const cFix=new BitWriter(true); writeBlock(cFix,count,symKind,symA,symB,isFinal,null);
  writeBlock(bw,count,symKind,symA,symB,isFinal,cDyn.bits<=cFix.bits?dyn:null);
}
function refineBlocks(blocks){
  // blocks: {count,kind,a,b,inputLen}; recursively split at input midpoint when encoded bits decrease
  const out=[];
  const trySplit=(blk,depth)=>{
    if(depth>=3||blk.inputLen<32768){out.push(blk);return;}
    const half=blk.inputLen>>1; let acc=0,si=0;
    while(si<blk.count&&acc<half){acc+=blk.kind[si]===0?1:blk.a[si];si++;}
    if(si<=0||si>=blk.count){out.push(blk);return;}
    const left={count:si,kind:blk.kind.subarray(0,si),a:blk.a.subarray(0,si),b:blk.b.subarray(0,si),inputLen:acc};
    const right={count:blk.count-si,kind:blk.kind.subarray(si),a:blk.a.subarray(si),b:blk.b.subarray(si),inputLen:blk.inputLen-acc};
    const whole=blockBits(blk.count,blk.kind,blk.a,blk.b);
    const parts=blockBits(left.count,left.kind,left.a,left.b)+blockBits(right.count,right.kind,right.a,right.b);
    if(parts<whole){trySplit(left,depth+1);trySplit(right,depth+1);}
    else out.push(blk);
  };
  for(const b of blocks)trySplit(b,0);
  return out;
}

function adler32(bytes){ let a=1,b=0; for(let i=0;i<bytes.length;){ const end=Math.min(bytes.length,i+5552); for(;i<end;i++){ a+=bytes[i]; b+=a; } a%=65521; b%=65521; } return ((b<<16)|a)>>>0; }

function deflateOptimal(data,{blockSize=262144,iterations=3,maxChain=256,hashBits=18,deep=true}={}){
  const {mLen,mDist}=findMatches(data,maxChain,hashBits,deep);
  const litFreq=new Float64Array(288), distFreq=new Float64Array(30);
  const n=data.length;
  const ranges=[]; for(let s=0;s<n;s+=blockSize) ranges.push([s,Math.min(n,s+blockSize)]);
  if(ranges.length===0) ranges.push([0,0]);
  const choicePos=new Int32Array(blockSize+1), choiceDist=new Int32Array(blockSize+1);
  const symKind=new Uint8Array(blockSize+1), symA=new Int32Array(blockSize+1), symB=new Int32Array(blockSize+1);
  const costBuf=new Int32Array(blockSize+1);
  const blocks=[];
  for(const [start,end] of ranges){
    greedyFreqs(data,start,end,mLen,mDist,litFreq,distFreq);
    let count=0;
    for(let it=0;it<iterations;it++){
      const litLens=codeLengths(litFreq,15); const distLens=codeLengths(distFreq,15);
      count=dpParse(data,start,end,mLen,mDist,litLens,distLens,choicePos,choiceDist,symKind,symA,symB,costBuf);
      freqsOf(count,symKind,symA,symB,litFreq,distFreq);
    }
    blocks.push({count,kind:symKind.slice(0,count),a:symA.slice(0,count),b:symB.slice(0,count),inputLen:end-start});
  }
  const refined=refineBlocks(blocks);
  const bw=new BitWriter();
  for(let i=0;i<refined.length;i++){const b=refined[i];encodeBlock(bw,b.count,b.kind,b.a,b.b,i===refined.length-1);}
  const body=bw.finish();
  const out=new Uint8Array(body.length+6);
  out[0]=0x78; out[1]=0xda; out.set(body,2);
  const ad=adler32(data); out[out.length-4]=(ad>>>24)&255; out[out.length-3]=(ad>>>16)&255; out[out.length-2]=(ad>>>8)&255; out[out.length-1]=ad&255;
  return out;
}


// --- PNG write helpers ---
const CRC_TABLE=(()=>{const t=new Int32Array(256);for(let n=0;n<256;n++){let c=n;for(let k=0;k<8;k++)c=c&1?0xedb88320^(c>>>1):c>>>1;t[n]=c;}return t;})();
function crc32(bytes,start=0,end=bytes.length){let c=-1;for(let i=start;i<end;i++)c=CRC_TABLE[(c^bytes[i])&0xff]^(c>>>8);return (c^-1)>>>0;}
function chunk(type,data){const out=new Uint8Array(12+data.length);const dv=new DataView(out.buffer);dv.setUint32(0,data.length);for(let i=0;i<4;i++)out[4+i]=type.charCodeAt(i);out.set(data,8);dv.setUint32(8+data.length,crc32(out,4,8+data.length));return out;}
function ihdrOf(w,h,ct){const d=new Uint8Array(13);const dv=new DataView(d.buffer);dv.setUint32(0,w);dv.setUint32(4,h);d[8]=8;d[9]=ct;return d;}
function pngOfForm(w,h,form,idat){
  const parts=[Uint8Array.of(137,80,78,71,13,10,26,10),chunk('IHDR',ihdrOf(w,h,form.colourType))];
  if(form.plte)parts.push(chunk('PLTE',form.plte));
  if(form.trns)parts.push(chunk('tRNS',form.trns));
  parts.push(chunk('IDAT',idat));parts.push(chunk('IEND',new Uint8Array(0)));
  let total=0;for(const p of parts)total+=p.length;
  const out=new Uint8Array(total);let at=0;for(const p of parts){out.set(p,at);at+=p.length;}
  return out;
}
const chunkBytes=f=>(f.plte?12+f.plte.length:0)+(f.trns?12+f.trns.length:0);
const totalBytes=(f,zlen)=>8+25+12+zlen+12+chunkBytes(f);

// --- decode ct6 PNG (stored input; general unfilter) ---
function decodeCt6(bytes){
  const view=new DataView(bytes.buffer,bytes.byteOffset,bytes.byteLength);
  let at=8,w=0,h=0,ct=-1;const idat=[];
  while(at<bytes.length){
    const len=view.getUint32(at);const type=String.fromCharCode(bytes[at+4],bytes[at+5],bytes[at+6],bytes[at+7]);
    const data=bytes.subarray(at+8,at+8+len);
    if(type==='IHDR'){const dv=new DataView(data.buffer,data.byteOffset,13);w=dv.getUint32(0);h=dv.getUint32(4);ct=data[9];if(data[8]!==8||data[12]!==0)throw new Error('unsupported');}
    else if(type==='IDAT')idat.push(data);
    else if(type==='IEND')break;
    at+=12+len;
  }
  if(ct!==6)throw new Error('not ct6');
  let total=0;for(const d of idat)total+=d.length;
  const z=new Uint8Array(total);let o=0;for(const d of idat){z.set(d,o);o+=d.length;}
  const raw=inflateSync(z);
  const stride=w*4;const rgba=new Uint8Array(w*h*4);
  for(let y=0;y<h;y++){
    const ft=raw[y*(stride+1)];const row=raw.subarray(y*(stride+1)+1,(y+1)*(stride+1));const out=rgba.subarray(y*stride,(y+1)*stride);const prev=y?rgba.subarray((y-1)*stride,y*stride):null;
    if(ft===0)out.set(row);
    else if(ft===1){for(let x=0;x<stride;x++)out[x]=(row[x]+(x>=4?out[x-4]:0))&255;}
    else if(ft===2){for(let x=0;x<stride;x++)out[x]=(row[x]+(prev?prev[x]:0))&255;}
    else if(ft===3){for(let x=0;x<stride;x++)out[x]=(row[x]+(((x>=4?out[x-4]:0)+(prev?prev[x]:0))>>1))&255;}
    else if(ft===4){for(let x=0;x<stride;x++){const a=x>=4?out[x-4]:0,b=prev?prev[x]:0,c=x>=4&&prev?prev[x-4]:0;const p=a+b-c;const pa=Math.abs(p-a),pb=Math.abs(p-b),pc=Math.abs(p-c);const pr=pa<=pb&&pa<=pc?a:pb<=pc?b:c;out[x]=(row[x]+pr)&255;}}
    else throw new Error('filter');
  }
  return {rgba,width:w,height:h};
}

// --- analysis & forms ---
function analyse(rgba){
  const n=rgba.length>>>2;const u32=new Uint32Array(rgba.buffer,rgba.byteOffset,n);
  let opaque=true,grey=true;const counts=new Map();let many=false;
  for(let i=0,d=0;i<n;i++,d+=4){
    if(rgba[d+3]!==255)opaque=false;
    if(rgba[d]!==rgba[d+1]||rgba[d]!==rgba[d+2])grey=false;
    if(!many){const c=u32[i];const k=counts.get(c);if(k===undefined){if(counts.size===256)many=true;else counts.set(c,1);}else counts.set(c,k+1);}
  }
  const colours=many?null:[...counts.keys()].map(c=>{const b=new Uint8Array(Uint32Array.of(c).buffer);return{rgba:[b[0],b[1],b[2],b[3]],word:c,count:counts.get(c)};});
  return{opaque,grey,colours};
}
function transparentKey(rgba,grey){
  let key=-1;
  for(let d=0;d<rgba.length;d+=4){const a=rgba[d+3];if(a===255)continue;if(a!==0)return null;const v=grey?rgba[d]:(rgba[d]<<16)|(rgba[d+1]<<8)|rgba[d+2];if(key===-1)key=v;else if(key!==v)return null;}
  if(key===-1)return null;
  for(let d=0;d<rgba.length;d+=4){if(rgba[d+3]!==255)continue;const v=grey?rgba[d]:(rgba[d]<<16)|(rgba[d+1]<<8)|rgba[d+2];if(v===key)return null;}
  return key;
}
function samplesOf(rgba,ct){
  const n=rgba.length>>>2;if(ct===6)return rgba;
  const ch=ct===0?1:ct===4?2:3;const out=new Uint8Array(n*ch);
  for(let i=0,d=0,s=0;i<n;i++,d+=4,s+=ch){if(ct===0)out[s]=rgba[d];else if(ct===4){out[s]=rgba[d];out[s+1]=rgba[d+3];}else{out[s]=rgba[d];out[s+1]=rgba[d+1];out[s+2]=rgba[d+2];}}
  return out;
}
function paletteForm(rgba,colours,entries){
  const index=new Map(entries.map((c,i)=>[c.word,i]));
  const plte=new Uint8Array(entries.length*3);let transparent=0;
  entries.forEach((c,i)=>{plte[i*3]=c.rgba[0];plte[i*3+1]=c.rgba[1];plte[i*3+2]=c.rgba[2];if(c.rgba[3]!==255)transparent=i+1;});
  const trns=transparent?Uint8Array.from(entries.slice(0,transparent),c=>c.rgba[3]):null;
  const n=rgba.length>>>2;const u32=new Uint32Array(rgba.buffer,rgba.byteOffset,n);
  const indices=new Uint8Array(n);for(let i=0;i<n;i++)indices[i]=index.get(u32[i]);
  return{colourType:3,bpp:1,samples:indices,plte,trns};
}
const lumOf=c=>299*c.rgba[0]+587*c.rgba[1]+114*c.rgba[2];
function orderCount(colours){return[...colours].sort((x,y)=>{const ta=x.rgba[3]===255?1:0,tb=y.rgba[3]===255?1:0;if(ta!==tb)return ta-tb;if(ta===0&&x.rgba[3]!==y.rgba[3])return x.rgba[3]-y.rgba[3];return y.count-x.count||x.word-y.word;});}
function orderLum(colours){return[...colours].sort((x,y)=>{const ta=x.rgba[3]===255?1:0,tb=y.rgba[3]===255?1:0;if(ta!==tb)return ta-tb;if(ta===0&&x.rgba[3]!==y.rgba[3])return x.rgba[3]-y.rgba[3];return lumOf(x)-lumOf(y)||x.word-y.word;});}
function orderTsp(rgba,w,h,colours){
  const C=colours.length;const idxOf=new Map(colours.map((c,i)=>[c.word,i]));
  const u32=new Uint32Array(rgba.buffer,rgba.byteOffset,rgba.length>>>2);const n=w*h;const pix=new Uint16Array(n);
  for(let i=0;i<n;i++)pix[i]=idxOf.get(u32[i]);
  const adj=new Float64Array(C*C);
  for(let y=0;y<h;y++)for(let x=0;x<w;x++){const i=y*w+x,a=pix[i];if(x+1<w){const b=pix[i+1];if(a!==b){adj[a*C+b]++;adj[b*C+a]++;}}if(y+1<h){const b=pix[i+w];if(a!==b){adj[a*C+b]++;adj[b*C+a]++;}}}
  const transp=colours.map((c,i)=>i).filter(i=>colours[i].rgba[3]!==255).sort((a,b)=>colours[a].rgba[3]-colours[b].rgba[3]||lumOf(colours[a])-lumOf(colours[b])||a-b);
  const opaque=colours.map((c,i)=>i).filter(i=>colours[i].rgba[3]===255);
  const used=new Uint8Array(C);const order=[];
  for(const i of transp){order.push(i);used[i]=1;}
  if(opaque.length){
    let start=opaque[0];for(const i of opaque)if(colours[i].count>colours[start].count||(colours[i].count===colours[start].count&&i<start))start=i;
    order.push(start);used[start]=1;let last=start;
    while(order.length<transp.length+opaque.length){
      let bi=-1,bv=-Infinity;
      for(const i of opaque){if(used[i])continue;const v=adj[last*C+i]*4096-Math.abs(lumOf(colours[i])-lumOf(colours[last]));if(v>bv){bv=v;bi=i;}}
      order.push(bi);used[bi]=1;last=bi;
    }
  }
  return order.map(i=>colours[i]);
}
function formsOf(rgba,w,h){
  const{opaque,grey,colours}=analyse(rgba);const forms=[];
  if(colours!==null){
    forms.push({...paletteForm(rgba,colours,orderCount(colours)),tag:'pal-count'});
    forms.push({...paletteForm(rgba,colours,orderLum(colours)),tag:'pal-lum'});
    forms.push({...paletteForm(rgba,colours,orderTsp(rgba,w,h,colours)),tag:'pal-tsp'});
    if(!grey)return forms;
  }
  const key=opaque?null:transparentKey(rgba,grey);
  let ct,trns=null;
  if(grey){ct=opaque||key!==null?0:4;if(key!==null)trns=Uint8Array.of(0,key);}
  else{ct=opaque||key!==null?2:6;if(key!==null)trns=Uint8Array.of(0,key>>>16,0,(key>>>8)&255,0,key&255);}
  const bpp={0:1,2:3,4:2,6:4}[ct];
  forms.push({colourType:ct,bpp,samples:samplesOf(rgba,ct),plte:null,trns,tag:'ct'+ct});
  return forms;
}

// --- filters ---
function paeth(a,b,c){const p=a+b-c;const pa=Math.abs(p-a),pb=Math.abs(p-b),pc=Math.abs(p-c);return pa<=pb&&pa<=pc?a:pb<=pc?b:c;}
function filterRow(type,cur,prev,bpp,out){
  const n=cur.length;
  if(type===0){out.set(cur);return;}
  if(type===1){for(let x=0;x<n;x++)out[x]=(cur[x]-(x>=bpp?cur[x-bpp]:0))&255;return;}
  if(type===2){if(prev){for(let x=0;x<n;x++)out[x]=(cur[x]-prev[x])&255;}else out.set(cur);return;}
  if(type===3){for(let x=0;x<n;x++)out[x]=(cur[x]-(((x>=bpp?cur[x-bpp]:0)+(prev?prev[x]:0))>>1))&255;return;}
  for(let x=0;x<n;x++){const a=x>=bpp?cur[x-bpp]:0,b=prev?prev[x]:0,c=x>=bpp&&prev?prev[x-bpp]:0;out[x]=(cur[x]-paeth(a,b,c))&255;}
}
function signedSum(row){let s=0;for(let i=0;i<row.length;i++){const v=row[i];s+=v<128?v:256-v;}return s;}
function filteredAll(samples,w,h,bpp,wantPairs,wantBrute){
  const stride=w*bpp;const size=h*(stride+1);
  const out0=new Uint8Array(size), outM=new Uint8Array(size), out4=new Uint8Array(size), outP=wantPairs?new Uint8Array(size):null, outB=wantBrute?new Uint8Array(size):null;
  const trial=Array.from({length:5},(_,t)=>{const r=new Uint8Array(stride+1);r[0]=t;return r;});
  const seen=new Uint32Array(65536);let stamp=0;
  for(let y=0;y<h;y++){
    const cur=samples.subarray(y*stride,(y+1)*stride);const prev=y?samples.subarray((y-1)*stride,y*stride):null;const at=y*(stride+1);
    out0[at]=0; out0.set(cur,at+1);
    let typeM=0,bestM=Infinity,typeP=0,bestP=Infinity,typeB=0,bestB=Infinity;
    const before=wantBrute?outB.subarray(Math.max(0,at-32768),at):null;
    for(let t=0;t<5;t++){
      filterRow(t,cur,prev,bpp,trial[t].subarray(1));
      const cm=signedSum(trial[t].subarray(1));
      if(cm<bestM){bestM=cm;typeM=t;}
      if(wantPairs){let nn=0;const row=trial[t].subarray(1);stamp++;for(let i=1;i<row.length;i++){const pp=(row[i-1]<<8)|row[i];if(seen[pp]!==stamp){seen[pp]=stamp;nn++;}}if(nn<bestP){bestP=nn;typeP=t;}}
      if(wantBrute){const cb=deflateSync(trial[t],before.length?{level:6,memLevel:9,dictionary:before}:{level:6,memLevel:9}).length;if(cb<bestB){bestB=cb;typeB=t;}}
    }
    outM.set(trial[typeM],at);
    out4.set(trial[4],at);
    if(wantPairs)outP.set(trial[typeP],at);
    if(wantBrute)outB.set(trial[typeB],at);
  }
  const r={0:out0,minsum:outM,4:out4};
  if(wantPairs)r.pairs=outP;
  if(wantBrute)r.brute=outB;
  return r;
}

function squeeze(rgba,w,h){
  const forms=formsOf(rgba,w,h);
  const cands=[];
  const add=(form,ch,data)=>{const z=deflateSync(data,{level:6,memLevel:8,strategy:0});cands.push({form,ch,data,bytes:totalBytes(form,z.length)});};
  for(const form of forms){
    if(form.colourType===3){
      const m=filteredAll(form.samples,w,h,form.bpp,true,false);
      add(form,0,m[0]); add(form,'minsum',m.minsum); add(form,'pairs',m.pairs);
    } else {
      const m=filteredAll(form.samples,w,h,form.bpp,true,true);
      add(form,0,m[0]); add(form,4,m[4]); add(form,'minsum',m.minsum); add(form,'pairs',m.pairs); add(form,'brute',m.brute);
    }
  }
  cands.sort((a,b)=>a.bytes-b.bytes);
  const top=cands.slice(0,2);
  for(const c of top){c.z=deflateSync(c.data,{level:9,memLevel:9,strategy:0});c.bytes=totalBytes(c.form,c.z.length);}
  top.sort((a,b)=>a.bytes-b.bytes);
  let best=null;
  const consider=(form,idat)=>{const b=totalBytes(form,idat.length);if(!best||b<best.bytes)best={bytes:b,png:pngOfForm(w,h,form,idat)};};
  consider(top[0].form,new Uint8Array(top[0].z.buffer,top[0].z.byteOffset,top[0].z.length));
  const finalists=[top[0]];
  if(top.length>1&&top[1].bytes<=top[0].bytes*1.005&&top[1].form.colourType!==top[0].form.colourType)finalists.push(top[1]);
  for(const c of finalists){
    const rawLen=c.data.length;
    const deep=rawLen<=1048576;
    const maxChain=deep?1024:rawLen<=3145728?512:320;
    const opt=deflateOptimal(c.data,{iterations:3,maxChain,deep});
    consider(c.form,opt);
  }
  return best.png;
}

// --- entry point ---
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  mkdirSync(join(O, id), { recursive: true });
  try {
    const input = new Uint8Array(readFileSync(join(I, id, 'image.png')));
    const { rgba, width, height } = decodeCt6(input);
    writeFileSync(join(O, id, 'image.png'), squeeze(rgba, width, height));
  } catch {
    try { copyFileSync(join(I, id, 'image.png'), join(O, id, 'image.png')); } catch {}
  }
}
