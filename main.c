/* Blox World - PSP edition (simplified 2D). Build with PSPSDK / pspdev. */
#include <pspkernel.h>
#include <pspdisplay.h>
#include <pspctrl.h>
#include <pspge.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

PSP_MODULE_INFO("BloxWorld", 0, 1, 0);
PSP_MAIN_THREAD_ATTR(THREAD_ATTR_USER | THREAD_ATTR_VFPU);

#define SW 480
#define SH 272
#define LINE 512
#define DT (1.0f/60.0f)
#define RGB(r,g,b) (0xFF000000u|((u32)(b)<<16)|((u32)(g)<<8)|(u32)(r))
#define WHITE RGB(255,255,255)

static const unsigned char F[59][5]={
{0,0,0,0,0},{0,0,0x5F,0,0},{0,7,0,7,0},{0x14,0x7F,0x14,0x7F,0x14},{0x24,0x2A,0x7F,0x2A,0x12},{0x23,0x13,0x08,0x64,0x62},{0x36,0x49,0x55,0x22,0x50},{0,5,3,0,0},
{0,0x1C,0x22,0x41,0},{0,0x41,0x22,0x1C,0},{0x14,0x08,0x3E,0x08,0x14},{0x08,0x08,0x3E,0x08,0x08},{0,0x50,0x30,0,0},{8,8,8,8,8},{0,0x60,0x60,0,0},{0x20,0x10,8,4,2},
{0x3E,0x51,0x49,0x45,0x3E},{0,0x42,0x7F,0x40,0},{0x42,0x61,0x51,0x49,0x46},{0x21,0x41,0x45,0x4B,0x31},{0x18,0x14,0x12,0x7F,0x10},{0x27,0x45,0x45,0x45,0x39},{0x3C,0x4A,0x49,0x49,0x30},{1,0x71,9,5,3},{0x36,0x49,0x49,0x49,0x36},{6,0x49,0x49,0x29,0x1E},
{0,0x36,0x36,0,0},{0,0x56,0x36,0,0},{8,0x14,0x22,0x41,0},{0x14,0x14,0x14,0x14,0x14},{0,0x41,0x22,0x14,8},{2,1,0x51,9,6},{0x32,0x49,0x79,0x41,0x3E},
{0x7E,0x11,0x11,0x11,0x7E},{0x7F,0x49,0x49,0x49,0x36},{0x3E,0x41,0x41,0x41,0x22},{0x7F,0x41,0x41,0x22,0x1C},{0x7F,0x49,0x49,0x49,0x41},{0x7F,9,9,9,1},{0x3E,0x41,0x49,0x49,0x7A},{0x7F,8,8,8,0x7F},{0,0x41,0x7F,0x41,0},{0x20,0x40,0x41,0x3F,1},{0x7F,8,0x14,0x22,0x41},{0x7F,0x40,0x40,0x40,0x40},{0x7F,2,0x0C,2,0x7F},
{0x7F,4,8,0x10,0x7F},{0x3E,0x41,0x41,0x41,0x3E},{0x7F,9,9,9,6},{0x3E,0x41,0x51,0x21,0x5E},{0x7F,9,0x19,0x29,0x46},{0x46,0x49,0x49,0x49,0x31},{1,1,0x7F,1,1},{0x3F,0x40,0x40,0x40,0x3F},{0x1F,0x20,0x40,0x20,0x1F},{0x3F,0x40,0x38,0x40,0x3F},{0x63,0x14,8,0x14,0x63},{7,8,0x70,8,7},{0x61,0x51,0x49,0x45,0x43}};

static u32 *fb; static int backbuf=0;
static float camx=0,camy=0,px,py,lx,ly,coins,income,steps,msgT;
static u32 pressed,held;
static int scene=0,sel=0;
static char msg[40];

static void begin(void){fb=(u32*)(0x40000000u|(u32)sceGeEdramGetAddr());if(backbuf)fb+=LINE*SH;}
static void flip(void){void*p=(void*)((u32)sceGeEdramGetAddr()+(backbuf?LINE*SH*4:0));sceDisplayWaitVblankStart();sceDisplaySetFrameBuf(p,LINE,PSP_DISPLAY_PIXEL_FORMAT_8888,PSP_DISPLAY_SETBUF_NEXTFRAME);backbuf^=1;}
static void rect(int x,int y,int w,int h,u32 c){int i,j;if(x<0){w+=x;x=0;}if(y<0){h+=y;y=0;}if(x+w>SW)w=SW-x;if(y+h>SH)h=SH-y;if(w<=0||h<=0)return;for(j=0;j<h;j++){u32*p=fb+(y+j)*LINE+x;for(i=0;i<w;i++)p[i]=c;}}
static void wr(float x,float y,float w,float h,u32 c){rect((int)(x-camx),(int)(y-camy),(int)w,(int)h,c);}
static void ch(int x,int y,char c,u32 col,int s){int i,j;const unsigned char*g;if(c>='a'&&c<='z')c-=32;if(c<32||c>90)return;g=F[c-32];for(i=0;i<5;i++)for(j=0;j<7;j++)if(g[i]&(1<<j))rect(x+i*s,y+j*s,s,s,col);}
static void txt(int x,int y,const char*t,u32 col,int s){for(;*t;t++,x+=6*s)ch(x,y,*t,col,s);}
static void wtxt(float x,float y,const char*t,u32 col){txt((int)(x-camx),(int)(y-camy),t,col,1);}
static float clampf(float v,float a,float b){return v<a?a:(v>b?b:v);}
static float dist2(float ax,float ay,float bx,float by){float dx=ax-bx,dy=ay-by;return sqrtf(dx*dx+dy*dy);}
static void setmsg(const char*s){strncpy(msg,s,39);msg[39]=0;msgT=1.5f;}
static void move(float spd,float ww,float wh){float vx=lx,vy=ly,m=sqrtf(vx*vx+vy*vy),ox=px,oy=py;if(m>1){vx/=m;vy/=m;}px=clampf(px+vx*spd*DT,0,ww-10);py=clampf(py+vy*spd*DT,0,wh-12);steps+=dist2(ox,oy,px,py);}
static void drawplayer(void){wr(px,py,10,12,RGB(229,57,53));wr(px+1,py-5,8,6,RGB(255,235,59));}
static void hud(const char*extra){char b[80];rect(0,0,SW,14,RGB(0,0,0));snprintf(b,80,"W:%d",(int)coins);txt(4,3,b,RGB(255,224,130),1);if(income>0){snprintf(b,80,"+%d/S",(int)income);txt(90,3,b,RGB(124,252,0),1);}txt(180,3,extra,WHITE,1);txt(380,3,"START:MENU",RGB(150,150,150),1);if(msgT>0){msgT-=DT;txt(150,130,msg,RGB(255,255,0),2);}}

/* ---------- MAP 1: STEAL BRAINROT ---------- */
#define NI 8
static const char*BN[8]={"NOOBINI","LIRILI","TUNG","BRR","CAPPUCCINO","TRULIMERO","BOMBARDIRO","LA VACA"};
static const int BP[8]={25,100,250,600,1500,3500,8000,20000};
static const int BI[8]={1,4,10,25,60,140,330,800};
static const u32 BC[8]={RGB(255,183,77),RGB(129,199,132),RGB(198,134,66),RGB(141,110,99),RGB(215,168,110),RGB(79,195,247),RGB(120,144,156),RGB(171,71,188)};
typedef struct{float x,y;int t,on;}Item;
static Item it[NI];static int own[8],nown;static float spawnT;
static void s1_init(void){memset(it,0,sizeof it);memset(own,0,sizeof own);nown=0;coins=250;income=0;spawnT=1;px=235;py=480;steps=0;msg[0]=0;}
static void s1(void){
 int i,t,b=-1,k=0,n;float bd=40,d,r;char s[40];
 move(100,480,544);
 spawnT-=DT;
 if(spawnT<=0){spawnT=2;for(i=0;i<NI;i++)if(!it[i].on){r=rand()/(float)RAND_MAX;t=(int)(r*r*8.5f);if(t>7)t=7;it[i].t=t;it[i].x=205+rand()%60;it[i].y=0;it[i].on=1;break;}}
 for(i=0;i<NI;i++)if(it[i].on){it[i].y+=45*DT;if(it[i].y>420)it[i].on=0;}
 if(pressed&PSP_CTRL_CROSS){
  for(i=0;i<NI;i++)if(it[i].on){d=dist2(px,py,it[i].x,it[i].y);if(d<bd){bd=d;b=i;}}
  if(b>=0){t=it[b].t;if(nown>=8)setmsg("BASE FULL");else if(coins<BP[t])setmsg("NEED MORE W");else{coins-=BP[t];own[t]++;nown++;income+=BI[t];it[b].on=0;setmsg("BOUGHT!");}}
 }
 coins+=income*DT;camx=0;camy=clampf(py-SH/2,0,544-SH);
 wr(0,0,480,544,RGB(76,175,80));wr(190,0,100,430,RGB(232,87,79));wr(30,430,420,114,RGB(66,165,245));
 for(i=0;i<8;i++)wr(50+i*50,470,36,36,RGB(21,101,192));
 for(t=0;t<8;t++)for(n=0;n<own[t]&&k<8;n++){wr(54+k*50,474,28,28,BC[t]);k++;}
 wtxt(190,436,"YOUR BASE",WHITE);
 for(i=0;i<NI;i++)if(it[i].on){wr(it[i].x,it[i].y,16,20,BC[it[i].t]);snprintf(s,40,"%s %d",BN[it[i].t],BP[it[i].t]);wtxt(it[i].x-20,it[i].y-9,s,WHITE);}
 drawplayer();hud("X:BUY ITEMS NEAR YOU");
}

/* ---------- MAP 2: GROW A GARDEN ---------- */
static int gs[6];static float gt[6];
static void s2_init(void){memset(gs,0,sizeof gs);memset(gt,0,sizeof gt);coins=20;income=0;px=235;py=220;steps=0;msg[0]=0;}
static void s2(void){
 int i,b=-1,empty=1;float bd=70,d,gx,gy;
 move(100,480,272);
 for(i=0;i<6;i++){if(gs[i]==1){gt[i]+=DT;if(gt[i]>=6)gs[i]=2;}if(gs[i])empty=0;}
 if(coins<5&&empty)coins=5;
 if(pressed&PSP_CTRL_CROSS){
  for(i=0;i<6;i++){gx=50+(i%3)*140+45;gy=50+(i/3)*100+35;d=dist2(px,py,gx,gy);if(d<bd){bd=d;b=i;}}
  if(b>=0){if(gs[b]==0){if(coins>=5){coins-=5;gs[b]=1;gt[b]=0;setmsg("PLANTED");}else setmsg("NEED 5 W");}else if(gs[b]==2){coins+=12;gs[b]=0;setmsg("+12 W");}}
 }
 camx=0;camy=0;
 rect(0,0,SW,SH,RGB(124,179,66));
 for(i=0;i<6;i++){int x=50+(i%3)*140,y=50+(i/3)*100;rect(x,y,90,70,RGB(121,85,72));
  if(gs[i]==1)rect(x+10,y+60-(int)(gt[i]/6*50),70,(int)(gt[i]/6*50),RGB(76,175,80));
  if(gs[i]==2)rect(x+10,y+10,70,50,RGB(255,87,34));}
 drawplayer();hud("X:PLANT/HARVEST");
}

/* ---------- MAP 3: STEAL AN EGG ---------- */
#define NZ 10
static const int EV[NZ]={20,60,150,400,1000,2500,6000,15000,40000,100000};
static const float AS[NZ]={20,40,60,85,110,140,170,205,240,280};
static const char*ZN[NZ]={"COMMON","UNCOMMON","RARE","EPIC","LEGENDARY","MYTHIC","EXOTIC","CELESTIAL","COSMIC","DIVINE"};
static const u32 EC[NZ]={RGB(245,245,245),RGB(129,199,132),RGB(100,181,246),RGB(186,104,200),RGB(255,213,79),RGB(255,112,67),RGB(239,83,80),RGB(77,208,225),RGB(126,87,194),RGB(255,245,157)};
static int egg[NZ],carry;static float eggT[NZ],ax[NZ],ay[NZ],ct;static int wasN;
static float zy(int i){return 2050.0f-i*200.0f;}
static u32 S(int r,int g,int b,int night){if(night){r/=3;g/=3;b/=2;}return RGB(r,g,b);}
static void s3_init(void){int i;for(i=0;i<NZ;i++){egg[i]=1;eggT[i]=0;ax[i]=240;ay[i]=zy(i)+30;}carry=-1;ct=0;wasN=0;coins=50;income=0;px=235;py=2330;steps=0;msg[0]=0;}
static void s3(void){
 int i,night,b=-1;float cyc,sp,bd=30,d,tx,ty,dx,dy,m,cs;char s[60];
 ct+=DT;cyc=fmodf(ct,270.0f);night=cyc>=240.0f;
 if(night&&!wasN){for(i=0;i<NZ;i++){egg[i]=1;eggT[i]=0;}carry=-1;setmsg("NIGHT! EGGS RESET");}
 wasN=night;
 sp=(100+fminf(250,steps*0.03f))*(night?1.5f:1.0f);
 move(sp,480,2400);
 for(i=0;i<NZ;i++)if(!egg[i]&&carry!=i){eggT[i]-=DT;if(eggT[i]<=0)egg[i]=1;}
 if(pressed&PSP_CTRL_CROSS&&carry<0){
  for(i=0;i<NZ;i++)if(egg[i]){d=dist2(px,py,240,zy(i)-30);if(d<bd){bd=d;b=i;}}
  if(b>=0){carry=b;egg[b]=0;snprintf(s,60,"STOLE! ANIMAL SPEED %d",(int)AS[b]);setmsg(s);}
 }
 if(carry>=0&&py>2270){coins+=EV[carry];eggT[carry]=10;snprintf(s,60,"+%d W",EV[carry]);setmsg(s);carry=-1;}
 for(i=0;i<NZ;i++){
  if(carry==i){tx=px;ty=py;cs=AS[i];}else{tx=240+sinf(ct*0.8f+i)*60;ty=zy(i)+30+cosf(ct*0.6f+i)*30;cs=fminf(AS[i],50);}
  dx=tx-ax[i];dy=ty-ay[i];m=sqrtf(dx*dx+dy*dy);
  if(m>1){ax[i]+=dx/m*cs*DT;ay[i]+=dy/m*cs*DT;}
  if(carry==i&&dist2(px,py,ax[i],ay[i])<12){setmsg("CAUGHT!");egg[i]=1;carry=-1;px=235;py=2330;}
 }
 camx=0;camy=clampf(py-SH/2,0,2400-SH);
 wr(0,0,480,2400,S(108,207,63,night));wr(0,0,40,2400,S(181,117,58,night));wr(440,0,40,2400,S(181,117,58,night));
 wr(190,0,100,2400,S(217,201,163,night));
 wr(40,2280,400,120,S(66,165,245,night));wtxt(200,2290,"YOUR BASE",WHITE);
 for(i=0;i<NZ;i++){float y=zy(i);wr(60,y-60,360,140,S(43,47,64,night));
  snprintf(s,60,"ZONE %d %s SPEED %d",i+1,ZN[i],(int)AS[i]);wtxt(70,y-56,s,EC[i]);
  if(egg[i])wr(228,y-42,24,30,EC[i]);
  wr(ax[i]-(7+i),ay[i]-(7+i),14+2*i,14+2*i,carry==i?RGB(255,0,0):RGB(80,80,80));}
 drawplayer();
 if(carry>=0)wr(px+2,py-14,6,8,EC[carry]);
 snprintf(s,60,"SPD %d%s",(int)sp,night?" NIGHT":"");hud(s);
}

/* ---------- MENU / MAIN ---------- */
static void startscene(int s){scene=s;if(s==1)s1_init();else if(s==2)s2_init();else if(s==3)s3_init();}
static void menu(void){
 const char*n[3]={"1 STEAL BRAINROT","2 GROW A GARDEN","3 STEAL AN EGG"};int i;
 rect(0,0,SW,SH,RGB(16,19,28));txt(120,30,"BLOX WORLD",RGB(255,179,0),4);txt(150,70,"PSP EDITION",WHITE,2);
 if(pressed&PSP_CTRL_UP)sel=(sel+2)%3;if(pressed&PSP_CTRL_DOWN)sel=(sel+1)%3;
 for(i=0;i<3;i++){if(i==sel)rect(110,115+i*40,260,30,RGB(51,95,255));txt(130,122+i*40,n[i],WHITE,2);}
 txt(110,250,"UP/DOWN + X TO PLAY",RGB(150,150,150),1);
 if(pressed&PSP_CTRL_CROSS)startscene(sel+1);
}
static int exit_cb(int a,int b,void*c){sceKernelExitGame();return 0;}
static int cb_thread(SceSize args,void*argp){int id=sceKernelCreateCallback("exit",exit_cb,NULL);sceKernelRegisterExitCallback(id);sceKernelSleepThreadCB();return 0;}
static void setup_cb(void){int t=sceKernelCreateThread("cb",cb_thread,0x11,0xFA0,0,0);if(t>=0)sceKernelStartThread(t,0,0);}
int main(void){
 SceCtrlData pad;u32 prev=0;
 setup_cb();sceDisplaySetMode(0,SW,SH);sceCtrlSetSamplingCycle(0);sceCtrlSetSamplingMode(PSP_CTRL_MODE_ANALOG);srand(12345);
 while(1){
  sceCtrlPeekBufferPositive(&pad,1);held=pad.Buttons;pressed=held&~prev;prev=held;
  lx=(pad.Lx-128)/128.0f;ly=(pad.Ly-128)/128.0f;if(fabsf(lx)<0.2f)lx=0;if(fabsf(ly)<0.2f)ly=0;
  if(held&PSP_CTRL_LEFT)lx=-1;if(held&PSP_CTRL_RIGHT)lx=1;if(held&PSP_CTRL_UP)ly=-1;if(held&PSP_CTRL_DOWN)ly=1;
  begin();
  if(scene==0)menu();
  else if(pressed&PSP_CTRL_START)scene=0;
  else if(scene==1)s1();else if(scene==2)s2();else s3();
  flip();
 }
 return 0;
}
