read("ap4.gp");
\\ D must be odd and = 1 mod 8 (all terms odd; b_i mod 8 analysis). Scan D = DLO + 24*j.
{
my(best=oo, n=0);
forstep(D=DLO,DHI,24, if(!issquarefree(D),next); n++;
  my(res=iferr(searchQ(D,HMAX),e,write("errors.txt",[D,Str(e)]);[]));
  foreach(res, h, write("hits.txt", h); if(h[1]<best, best=h[1]; print("NEW BEST digits=",h[1]," D=",h[2]," r=",h[3]," c=",h[4]," t=",h[5])));
  if(n%500==0, write("progress.txt",[DLO,D,best])));
print("done ",DLO," ",DHI," best ",best);
}
