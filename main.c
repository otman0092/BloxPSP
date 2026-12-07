/* Blox World - PSP 3D edition. Build with pspdev (PSPSDK). */
#include <pspkernel.h>
#include <pspdisplay.h>
#include <pspctrl.h>
#include <pspgu.h>
#include <pspgum.h>
#include <psputils.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

PSP_MODULE_INFO("BloxWorld", 0, 1, 0);
PSP_MAIN_THREAD_ATTR(THREAD_ATTR_USER | THREAD_ATTR_VFPU);

#define BUF_W 512
#define SW 480
#define SH 272
#define FRAME_SIZE (BUF_W*SH*4)
#define ZBUF_SIZE (BUF_W*SH*2)
#define DT (1.0f/60.0f)
#define RGB(r,g,b) (0xFF000000u|((unsigned)(b)<<16)|((unsigned)(g)<<8)|(unsigned)(r))
#define WHITE RGB(255,255,255)
#define N3 48000
#define N2 24000

typedef struct{unsigned int c;float x,y,z;}V;
static V vb3[N3] __attribute__((aligned(16)));
static V vb2[N2] __attribute__((aligned(16)));
static int n3,n2;
static unsigned int __attribute__((aligned(16))) list[262144];

static const unsigned char F[59][5]={
{0,0,0,0,0},{0,0,0x5F,0,0},{0,7,0,7,0},{0x14,0x7F,0x14,0x7F,0x14},{0x24,0x2A,0x7F,0x2A,0x12},{0x23,0x13,0x08,0x64,0x62},{0x36,0x49,0x55,0x22,0x50},{0,5,3,0,0},
{0,0x1C,0x22,0x41,0},{0,0x41,0x22,0x1C,0},{0x14,0x08,0x3E,0x08,0x14},{0x08,0x08,0x3E,0x08,0x08},{0,0x50,0x30,0,0},{8,8,8,8,8},{0,0x60,0x60,0,0},{0x20,0x10,8,4,2},
{0x3E,0x51,0x49,0x45,0x3E},{0,0x42,0x7F,0x40,0},{0x42,0x61,0x51,0x49,0x46},{0x21,0x41,0x45,0x4B,0x31},{0x18,0x14,0x12,0x7F,0x10},{0x27,0x45,0x45,0x45,0x39},{0x3C,0x4A,0x49,0x49,0x30},{1,0x71,9,5,3},{0x36,0x49,0x49,0x49,0x36},{6,0x49,0x49,0x29,0x1E},
{0,0x36,0x36,0,0},{0,0x56,0x36,0,0},{8,0x14,0x22,0x41,0},{0x14,0x14,0x14,0x14,0x14},{0,0x41,0x22,0x14,8},{2,1,0x51,9,6},{0x32,0x49,0x79,0x41,0x3E},
{0x7E,0x11,0x11,0x11,0x7E},{0x7F,0x49,0x49,0x49,0x36},{0x3E,0x41,0x41,0x41,0x22},{0x7F,0x41,0x41,0x22,0x1C},{0x7F,0x49,0x49,0x49,0x41},{0x7F,9,9,9,1},{0x3E,0x41,0x49,0x49,0x7A},{0x7F,8,8,8,0x7F},{0,0x41,0x7F,0x41,0},{0x20,0x40,0x41,0x3F,1},{0x7F,8,0x14,0x22,0x41},{0x7F,0x40,0x40,0x40,0x40},{0x7F,2,0x0C,2,0x7F},
{0x7F,4,8,0x10,0x7F},{0x3E,0x41,0x41,0x41,0x3E},{0x7F,9,9,9,6},{0x3E,0x41,0x51,0x21,0x5E},{0x7F,9,0x19,0x29,0x46},{0x46,0x49,0x49,0x49,0x31},{1,1,0x7F,1,1},{0x3F,0x40,0x40,0x40,0x3F},{0x1F,0x20,0x40,0x20,0x1F},{0x3F,0x40,0x38,0x40,0x3F},{0x63,0x14,8,0x14,0x63},{7,8,0x70,8,7},{0x61,0x51,0x49,0x45,0x43}};

/* ---------- state ---------- */
static float px,py,lx,ly,coins,income,steps,msgT,yaw=0,face=0;
static unsigned int pressed,held,skyc;
static int scene=0,sel=0,gNight=0;
static char msg[40];

/* ---------- camera + 3D drawing ---------- */
static float cX,cY,cZ,cSy=0,cCy=1,cSp=0,cCp=1;
static void setcam(float tx,float tz,float yw,float dist,float height){
 float p;cSy=sinf(yw);cCy=cosf(yw);cX=tx-cSy*dist;cZ=tz+cCy*dist;cY=height;
 p=atanf(height/dist)*0.8f;cSp=sinf(p);cCp=cosf(p);}
static void tr(float x,float y,float z,float*ox,float*oy,float*oz){
 float dx=x-cX,dy=y-cY,dz=z-cZ,x1=dx*cCy+dz*cSy,z1=-dx*cSy+dz*cCy;
 *ox=x1;*oy=dy*cCp-z1*cSp;*oz=dy*cSp+z1*cCp;}
static unsigned int shade(unsigned int c,int f){
 unsigned r=(c&255)*f/255,g=((c>>8)&255)*f/255,b=((c>>16)&255)*f/255;return 0xFF000000u|(b<<16)|(g<<8)|r;}
static const unsigned char FI[6][4]={{0,2,6,4},{1,3,7,5},{0,1,5,4},{2,3,7,6},{0,1,3,2},{4,5,7,6}};
static const int FS[6]={185,150,100,255,205,170};
static void boxr(float x,float y,float z,float w,float h,float d,float ang,unsigned int col){
 float c=cosf(ang),s=sinf(ang),X[8],Y[8],Z[8],ox,oy,oz;int i,f,k;V*v;
 if(n3+36>N3)return;
 tr(x,y+h/2,z,&ox,&oy,&oz);
 if(w<100&&d<100&&(oz>30||oz<-480))return;
 for(i=0;i<8;i++){float lx2=(i&1)?w/2:-w/2,ly2=(i&2)?h:0,lz2=(i&4)?d/2:-d/2;
  tr(x+lx2*c-lz2*s,y+ly2,z+lx2*s+lz2*c,&X[i],&Y[i],&Z[i]);}
 v=&vb3[n3];
 for(f=0;f<6;f++){unsigned int cc=shade(col,FS[f]);const unsigned char*q=FI[f];
  static const int T[6]={0,1,2,0,2,3};
  for(k=0;k<6;k++){int id=q[T[k]];v->c=cc;v->x=X[id];v->y=Y[id];v->z=Z[id];v++;}}
 n3+=36;}
static void lbox(float cx,float cz,float a,float ox,float y,float oz,float w,float h,float d,unsigned int col){
 float c=cosf(a),s=sinf(a);boxr(cx+ox*c-oz*s,y,cz+ox*s+oz*c,w,h,d,a,col);}

/* ---------- 2D HUD ---------- */
static void rect(int x,int y,int w,int h,unsigned int c){
 V*a;if(n2+2>N2)return;a=&vb2[n2];a[0].c=c;a[0].x=(float)x;a[0].y=(float)y;a[0].z=0;a[1].c=c;a[1].x=(float)(x+w);a[1].y=(float)(y+h);a[1].z=0;n2+=2;}
static void ch(int x,int y,char c,unsigned int col,int s){
 int i,j;const unsigned char*g;if(c>='a'&&c<='z')c-=32;if(c<32||c>90)return;g=F[c-32];
 for(i=0;i<5;i++)for(j=0;j<7;j++)if(g[i]&(1<<j))rect(x+i*s,y+j*s,s,s,col);}
static void txt(int x,int y,const char*t,unsigned int col,int s){for(;*t;t++,x+=6*s)ch(x,y,*t,col,s);}
static void lbl3(float x,float y,float z,const char*t,unsigned int col){
 float ox,oy,oz;int sx,sy;tr(x,y,z,&ox,&oy,&oz);if(oz>-3||oz<-300)return;
 sx=(int)(SW/2+(ox/-oz)*0.733f*(SW/2.0f));sy=(int)(SH/2-(oy/-oz)*1.303f*(SH/2.0f));
 txt(sx-(int)strlen(t)*3,sy,t,col,1);}
static float clampf(float v,float a,float b){return v<a?a:(v>b?b:v);}
static float dist2(float ax,float ay,float bx,float by){float dx=ax-bx,dy=ay-by;return sqrtf(dx*dx+dy*dy);}
static void setmsg(const char*s){strncpy(msg,s,39);msg[39]=0;msgT=1.5f;}
static void hud(const char*extra){
 char b[80];rect(0,0,SW,14,RGB(0,0,0));snprintf(b,80,"W:%d",(int)coins);txt(4,3,b,RGB(255,224,130),1);
 if(income>0){snprintf(b,80,"+%d/S",(int)income);txt(90,3,b,RGB(124,252,0),1);}
 txt(170,3,extra,WHITE,1);txt(400,3,"START:MENU",RGB(150,150,150),1);
 txt(4,262,"L/R:CAMERA  X:ACTION",RGB(200,200,200),1);
 if(msgT>0){msgT-=DT;txt(130,120,msg,RGB(255,255,0),2);}}

/* ---------- player ---------- */
static void move(float spd,float ww,float wh,float zmin){
 float fx=sinf(yaw),fz=-cosf(yaw),rx=cosf(yaw),rz=sinf(yaw),vx,vz,m,ox=px,oz=py;
 if(held&PSP_CTRL_LTRIGGER)yaw-=1.8f*DT;if(held&PSP_CTRL_RTRIGGER)yaw+=1.8f*DT;
 vx=fx*(-ly)+rx*lx;vz=fz*(-ly)+rz*lx;m=sqrtf(vx*vx+vz*vz);
 if(m>1){vx/=m;vz/=m;m=1;}
 if(m>0.05f)face=atan2f(vx,-vz);
 px=clampf(px+vx*spd*DT,6,ww-6);py=clampf(py+vz*spd*DT,zmin+6,wh-6);steps+=dist2(ox,oz,px,py);}
static void player(void){
 float sw=0;
 if(fabsf(lx)+fabsf(ly)>0.05f)sw=sinf(steps*0.3f)*3;
 lbox(px,py,face,-2,0,sw,3,6,3,RGB(40,50,110));lbox(px,py,face,2,0,-sw,3,6,3,RGB(40,50,110));
 lbox(px,py,face,0,6,0,8,9,5,RGB(229,57,53));
 lbox(px,py,face,-5.5f,6,-sw,2.5f,8,2.5f,RGB(229,57,53));lbox(px,py,face,5.5f,6,sw,2.5f,8,2.5f,RGB(229,57,53));
 lbox(px,py,face,0,15,0,7,7,7,RGB(255,235,59));
 lbox(px,py,face,-1.8f,17,-3.6f,1.3f,1.3f,.6f,RGB(0,0,0));lbox(px,py,face,1.8f,17,-3.6f,1.3f,1.3f,.6f,RGB(0,0,0));
 lbox(px,py,face,0,22,0,8,2.5f,8,RGB(211,47,47));}
static void tree(float x,float z){boxr(x,0,z,4,12,4,0,RGB(109,76,65));boxr(x,10,z,14,14,14,0,RGB(46,125,50));}
static void creature(float x,float z,float sc,unsigned int c,int kind,float bob){
 unsigned int hc=shade(c,235);
 boxr(x-2.5f*sc,0,z,3*sc,5*sc,3*sc,0,RGB(51,51,51));boxr(x+2.5f*sc,0,z,3*sc,5*sc,3*sc,0,RGB(51,51,51));
 boxr(x,5*sc+bob,z,10*sc,11*sc,7*sc,0,c);
 boxr(x,16*sc+bob,z,9*sc,8*sc,8*sc,0,hc);
 boxr(x-2.2f*sc,19*sc+bob,z+4*sc,2.4f*sc,2.4f*sc,1*sc,0,WHITE);boxr(x+2.2f*sc,19*sc+bob,z+4*sc,2.4f*sc,2.4f*sc,1*sc,0,WHITE);
 boxr(x-2.2f*sc,19.5f*sc+bob,z+4.6f*sc,1.2f*sc,1.2f*sc,.6f*sc,0,RGB(0,0,0));boxr(x+2.2f*sc,19.5f*sc+bob,z+4.6f*sc,1.2f*sc,1.2f*sc,.6f*sc,0,RGB(0,0,0));
 if(kind&1){boxr(x-4*sc,24*sc+bob,z,2*sc,5*sc,2*sc,0,WHITE);boxr(x+4*sc,24*sc+bob,z,2*sc,5*sc,2*sc,0,WHITE);}
 if(kind&2)boxr(x,24*sc+bob,z,10*sc,3*sc,10*sc,0,RGB(255,193,7));
 if(kind&4)boxr(x,11*sc+bob,z+4.5f*sc,6*sc,2*sc,1*sc,0,RGB(62,31,31));
 if(kind&8)boxr(x,10*sc+bob,z-5*sc,9*sc,10*sc,2*sc,0,shade(c,150));}

/* ---------- MAP 1: STEAL BRAINROT ---------- */
#define NI 8
static const char*BN[8]={"NOOBINI","LIRILI","TUNG","BRR","CAPPUCCINO","TRULIMERO","BOMBARDIRO","LA VACA"};
static const int BP[8]={25,100,250,600,1500,3500,8000,20000};
static const int BI[8]={1,4,10,25,60,140,330,800};
static const unsigned int BC[8]={RGB(255,183,77),RGB(129,199,132),RGB(198,134,66),RGB(141,110,99),RGB(215,168,110),RGB(79,195,247),RGB(120,144,156),RGB(171,71,188)};
typedef struct{float x,y;int t,on;}Item;
static Item it[NI];static int own[8],nown;static float spawnT;
static void s1_init(void){memset(it,0,sizeof it);memset(own,0,sizeof own);nown=0;coins=250;income=0;spawnT=1;px=240;py=490;steps=0;yaw=0;face=0;msg[0]=0;skyc=RGB(135,206,235);}
static void s1(void){
 int i,t,b=-1,k=0,n;float bd=40,d,r;char s[40];
 move(100,480,544,0);
 spawnT-=DT;
 if(spawnT<=0){spawnT=2;for(i=0;i<NI;i++)if(!it[i].on){r=rand()/(float)RAND_MAX;t=(int)(r*r*8.5f);if(t>7)t=7;it[i].t=t;it[i].x=205+rand()%60;it[i].y=0;it[i].on=1;break;}}
 for(i=0;i<NI;i++)if(it[i].on){it[i].y+=45*DT;if(it[i].y>420)it[i].on=0;}
 if(pressed&PSP_CTRL_CROSS){
  for(i=0;i<NI;i++)if(it[i].on){d=dist2(px,py,it[i].x,it[i].y);if(d<bd){bd=d;b=i;}}
  if(b>=0){t=it[b].t;if(nown>=8)setmsg("BASE FULL");else if(coins<BP[t])setmsg("NEED MORE W");else{coins-=BP[t];own[t]++;nown++;income+=BI[t];it[b].on=0;setmsg("BOUGHT!");}}
 }
 coins+=income*DT;
 setcam(px,py,yaw,70,48);
 boxr(240,-1,272,700,1,800,0,RGB(76,175,80));
 boxr(240,0,215,100,.6f,430,0,RGB(232,87,79));
 boxr(240,0,487,420,2,114,0,RGB(66,165,245));
 for(i=0;i<8;i++)boxr(68+i*50,2,488,36,1,36,0,RGB(21,101,192));
 for(t=0;t<8;t++)for(n=0;n<own[t]&&k<8;n++){creature(68+k*50,488,.8f,BC[t],t,0);k++;}
 for(i=0;i<9;i++){tree(30,i*65);tree(450,i*65);}
 for(i=0;i<NI;i++)if(it[i].on){creature(it[i].x,it[i].y,1,BC[it[i].t],it[i].t,sinf(steps*0.0f+it[i].y*.1f));snprintf(s,40,"%s %d",BN[it[i].t],BP[it[i].t]);lbl3(it[i].x,30,it[i].y,s,WHITE);}
 lbl3(240,28,432,"YOUR BASE",WHITE);
 player();hud("X:BUY ITEMS NEAR YOU");
}

/* ---------- MAP 2: GROW A GARDEN ---------- */
static int gs[6];static float gt[6];
static void s2_init(void){memset(gs,0,sizeof gs);memset(gt,0,sizeof gt);coins=20;income=0;px=235;py=215;steps=0;yaw=0;face=0;msg[0]=0;skyc=RGB(135,206,235);}
static void s2(void){
 int i,b=-1,empty=1;float bd=70,d,gx,gz;
 move(100,480,272,0);
 for(i=0;i<6;i++){if(gs[i]==1){gt[i]+=DT;if(gt[i]>=6)gs[i]=2;}if(gs[i])empty=0;}
 if(coins<5&&empty)coins=5;
 if(pressed&PSP_CTRL_CROSS){
  for(i=0;i<6;i++){gx=95+(i%3)*140;gz=85+(i/3)*100;d=dist2(px,py,gx,gz);if(d<bd){bd=d;b=i;}}
  if(b>=0){if(gs[b]==0){if(coins>=5){coins-=5;gs[b]=1;gt[b]=0;setmsg("PLANTED");}else setmsg("NEED 5 W");}else if(gs[b]==2){coins+=12;gs[b]=0;setmsg("+12 W");}}
 }
 setcam(px,py,yaw,70,48);
 boxr(240,-1,136,700,1,700,0,RGB(124,179,66));
 for(i=0;i<6;i++){float x=95+(i%3)*140,z=85+(i/3)*100;boxr(x,0,z,92,3,72,0,RGB(150,100,70));boxr(x,3,z,84,1,64,0,RGB(94,60,45));
  if(gs[i]==1){float h=3+gt[i]/6*14;boxr(x,4,z,16,h,16,0,RGB(76,175,80));}
  if(gs[i]==2){boxr(x,4,z,16,17,16,0,RGB(76,175,80));boxr(x,20,z,14,10,14,0,RGB(255,87,34));}}
 for(i=0;i<8;i++){tree(-20,i*60-60);tree(500,i*60-60);}
 boxr(240,0,-20,520,8,3,0,RGB(255,255,255));boxr(240,0,260,520,8,3,0,RGB(255,255,255));
 player();hud("X:PLANT/HARVEST");
}

/* ---------- MAP 3: STEAL AN EGG ---------- */
#define NZ 10
static const int EV[NZ]={20,60,150,400,1000,2500,6000,15000,40000,100000};
static const float AS[NZ]={20,40,60,85,110,140,170,205,240,280};
static const char*ZN[NZ]={"COMMON","UNCOMMON","RARE","EPIC","LEGENDARY","MYTHIC","EXOTIC","CELESTIAL","COSMIC","DIVINE"};
static const unsigned int EC[NZ]={RGB(245,245,245),RGB(129,199,132),RGB(100,181,246),RGB(186,104,200),RGB(255,213,79),RGB(255,112,67),RGB(239,83,80),RGB(77,208,225),RGB(126,87,194),RGB(255,245,157)};
static int egg[NZ],carry,wasN;static float eggT[NZ],ax[NZ],ay[NZ],ct;
static float zy(int i){return 2050.0f-i*200.0f;}
static unsigned int S(int r,int g,int b){if(gNight){r/=3;g/=3;b/=2;}return RGB(r,g,b);}
static void s3_init(void){int i;for(i=0;i<NZ;i++){egg[i]=1;eggT[i]=0;ax[i]=240;ay[i]=zy(i)+30;}carry=-1;ct=0;wasN=0;gNight=0;coins=50;income=0;px=240;py=2340;steps=0;yaw=0;face=0;msg[0]=0;skyc=RGB(135,206,235);}
static void s3(void){
 int i,b=-1;float cyc,sp,bd=30,d,tx,ty,dx,dy,m,cs,z,nf;char s[60];
 ct+=DT;cyc=fmodf(ct,270.0f);gNight=cyc>=240.0f;
 if(gNight&&!wasN){for(i=0;i<NZ;i++){egg[i]=1;eggT[i]=0;}carry=-1;setmsg("NIGHT! EGGS RESET");}
 wasN=gNight;nf=gNight?0.12f:1.0f;
 skyc=RGB((int)(135*nf),(int)(206*nf),(int)(235*nf));if(gNight)skyc=RGB(11,18,48);
 sp=(100+fminf(250,steps*0.03f))*(gNight?1.5f:1.0f);
 move(sp,480,2400,0);
 for(i=0;i<NZ;i++)if(!egg[i]&&carry!=i){eggT[i]-=DT;if(eggT[i]<=0)egg[i]=1;}
 if((pressed&PSP_CTRL_CROSS)&&carry<0){
  for(i=0;i<NZ;i++)if(egg[i]){d=dist2(px,py,240,zy(i)-30);if(d<bd){bd=d;b=i;}}
  if(b>=0){carry=b;egg[b]=0;snprintf(s,60,"STOLE! ANIMAL SPEED %d",(int)AS[b]);setmsg(s);}
 }
 if(carry>=0&&py>2270){coins+=EV[carry];eggT[carry]=10;snprintf(s,60,"+%d W",EV[carry]);setmsg(s);carry=-1;}
 for(i=0;i<NZ;i++){
  if(carry==i){tx=px;ty=py;cs=AS[i];}else{tx=240+sinf(ct*0.8f+i)*60;ty=zy(i)+30+cosf(ct*0.6f+i)*30;cs=fminf(AS[i],50);}
  dx=tx-ax[i];dy=ty-ay[i];m=sqrtf(dx*dx+dy*dy);
  if(m>1){ax[i]+=dx/m*cs*DT;ay[i]+=dy/m*cs*DT;}
  if(carry==i&&dist2(px,py,ax[i],ay[i])<12){setmsg("CAUGHT!");egg[i]=1;carry=-1;px=240;py=2340;}
 }
 setcam(px,py,yaw,70,48);
 boxr(240,-1,1200,700,1,2700,0,S(108,207,63));
 boxr(240,0,1200,100,.6f,2400,0,S(217,201,163));
 for(z=0;z<2400;z+=20){int k=((int)(z/20))&1;boxr(-8,0,z+10,16,30,20,0,k?S(181,117,58):S(162,100,44));boxr(488,0,z+10,16,30,20,0,k?S(181,117,58):S(162,100,44));}
 boxr(240,0,2340,420,2,120,0,S(66,165,245));lbl3(240,22,2300,"YOUR BASE",WHITE);
 for(i=0;i<NZ;i++){float y=zy(i);
  boxr(240,0,y+10,360,1.2f,140,0,S(43,47,64));
  boxr(60,0,y+10,3,6,140,0,S(255,255,255));boxr(420,0,y+10,3,6,140,0,S(255,255,255));boxr(240,0,y-60,360,6,3,0,S(255,255,255));
  boxr(125,0,y+80,130,6,3,0,S(255,255,255));boxr(355,0,y+80,130,6,3,0,S(255,255,255));
  snprintf(s,60,"ZONE %d %s SPEED %d",i+1,ZN[i],(int)AS[i]);lbl3(240,34,y+80,s,EC[i]);
  if(egg[i]){boxr(240,0,y-30,16,3,16,0,RGB(93,64,55));boxr(240,3,y-30,12,14,12,0,EC[i]);boxr(240,17,y-30,8,5,8,0,shade(EC[i],255));}
  creature(ax[i],ay[i],1.0f+i*0.25f,carry==i?RGB(255,40,40):EC[i],i,0);
 }
 player();
 if(carry>=0)boxr(px,24,py,6,8,6,0,EC[carry]);
 snprintf(s,60,"SPD %d%s",(int)sp,gNight?" NIGHT":"");hud(s);
}

/* ---------- MENU / MAIN ---------- */
static void startscene(int s){scene=s;if(s==1)s1_init();else if(s==2)s2_init();else if(s==3)s3_init();}
static void menu(void){
 const char*n[3]={"1 STEAL BRAINROT","2 GROW A GARDEN","3 STEAL AN EGG"};int i;
 skyc=RGB(16,19,28);
 txt(120,30,"BLOX WORLD",RGB(255,179,0),4);txt(150,70,"3D PSP EDITION",WHITE,2);
 if(pressed&PSP_CTRL_UP)sel=(sel+2)%3;
 if(pressed&PSP_CTRL_DOWN)sel=(sel+1)%3;
 for(i=0;i<3;i++){if(i==sel)rect(110,115+i*40,260,30,RGB(51,95,255));txt(130,122+i*40,n[i],WHITE,2);}
 txt(110,250,"UP/DOWN + X TO PLAY",RGB(150,150,150),1);
 if(pressed&PSP_CTRL_CROSS)startscene(sel+1);
}
static int exit_cb(int a,int b,void*c){sceKernelExitGame();return 0;}
static int cb_thread(SceSize args,void*argp){int id=sceKernelCreateCallback("exit",exit_cb,NULL);sceKernelRegisterExitCallback(id);sceKernelSleepThreadCB();return 0;}
static void setup_cb(void){int t=sceKernelCreateThread("cb",cb_thread,0x11,0xFA0,0,0);if(t>=0)sceKernelStartThread(t,0,0);}
static void guinit(void){
 sceGuInit();sceGuStart(GU_DIRECT,list);
 sceGuDrawBuffer(GU_PSM_8888,(void*)0,BUF_W);
 sceGuDispBuffer(SW,SH,(void*)FRAME_SIZE,BUF_W);
 sceGuDepthBuffer((void*)(FRAME_SIZE*2),BUF_W);
 sceGuOffset(2048-(SW/2),2048-(SH/2));sceGuViewport(2048,2048,SW,SH);
 sceGuDepthRange(65535,0);sceGuScissor(0,0,SW,SH);sceGuEnable(GU_SCISSOR_TEST);
 sceGuDepthFunc(GU_GEQUAL);sceGuEnable(GU_DEPTH_TEST);sceGuShadeModel(GU_SMOOTH);sceGuEnable(GU_CLIP_PLANES);
 sceGuFinish();sceGuSync(0,0);sceDisplayWaitVblankStart();sceGuDisplay(GU_TRUE);}
int main(void){
 SceCtrlData pad;unsigned int prev=0;
 setup_cb();guinit();sceCtrlSetSamplingCycle(0);sceCtrlSetSamplingMode(PSP_CTRL_MODE_ANALOG);srand(12345);
 while(1){
  sceCtrlPeekBufferPositive(&pad,1);held=pad.Buttons;pressed=held&~prev;prev=held;
  lx=(pad.Lx-128)/128.0f;ly=(pad.Ly-128)/128.0f;if(fabsf(lx)<0.2f)lx=0;if(fabsf(ly)<0.2f)ly=0;
  if(held&PSP_CTRL_LEFT)lx=-1;
  if(held&PSP_CTRL_RIGHT)lx=1;
  if(held&PSP_CTRL_UP)ly=-1;
  if(held&PSP_CTRL_DOWN)ly=1;
  n3=0;n2=0;
  if(scene==0)menu();
  else if(pressed&PSP_CTRL_START)scene=0;
  else if(scene==1)s1();else if(scene==2)s2();else s3();
  sceKernelDcacheWritebackAll();
  sceGuStart(GU_DIRECT,list);
  sceGuEnable(GU_DEPTH_TEST);
  sceGuClearColor(skyc);sceGuClearDepth(0);sceGuClear(GU_COLOR_BUFFER_BIT|GU_DEPTH_BUFFER_BIT);
  if(n3){
   sceGumMatrixMode(GU_PROJECTION);sceGumLoadIdentity();sceGumPerspective(75.0f,16.0f/9.0f,1.0f,700.0f);
   sceGumMatrixMode(GU_VIEW);sceGumLoadIdentity();sceGumMatrixMode(GU_MODEL);sceGumLoadIdentity();
   sceGumDrawArray(GU_TRIANGLES,GU_COLOR_8888|GU_VERTEX_32BITF|GU_TRANSFORM_3D,n3,0,vb3);
  }
  if(n2){sceGuDisable(GU_DEPTH_TEST);sceGuDrawArray(GU_SPRITES,GU_COLOR_8888|GU_VERTEX_32BITF|GU_TRANSFORM_2D,n2,0,vb2);}
  sceGuFinish();sceGuSync(0,0);sceDisplayWaitVblankStart();sceGuSwapBuffers();
 }
 return 0;
}
