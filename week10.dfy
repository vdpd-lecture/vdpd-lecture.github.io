// verificarea intrinseca
// verificarea extrinseca
// a programelor functionale
/*
function increment_spec(x : int) : int
{
  x + 1
}

method increment(x : int) returns (r : int)
  ensures r == increment_spec(x)
{
  r := x + 1;
}
 */

// In Dafny, pot adauga specificatii si pentru functii.
// Cu alte cuvinte, specificatii pentru specificatii.

// STIL 1: specificatie intrinseca (in interiorul functiei)
function increment_spec(x : int) : int
  ensures increment_spec(x) == x + 1
  // specificatie intrinseca pentru functia
  // increment_spec
  // adica specificatia apare cu ensures in interiorul functiei
{
  x + 1
}

// STIL 2: specificatie extrinseca (in exteriorul functiei)
function increment_spec'(x : int) : int
{
  x + 1
}

lemma increment_spec'_spec(x : int)
  ensures increment_spec'(x) == x + 1 // specificatia extrinseca
  // traieste in exteriorul functiei
{
}

// Exemplu 2:
function {:opaque} f(x : int) : int
{
  x + 1
}

lemma test1()
{
  // assert f(10) == 11; NU "merge" assert-ul, deoarece cuvantul
  // cheie "opaque" blocheaza vizibilitatea corpului functiei
}

function {:opaque} f'(x : int) : int
  ensures f'(x) == x + 1
{
  x + 1
}

lemma test2()
{
  assert f'(10) == 11; // de data aceasta, asertiunea functioneaza,
  // deoarece, chiar daca functia este marcata cu "opaque",
  // specificatia ei intrinseca este suficienta pentru a demonstra
  // "assert"-ul.
}


function {:opaque} f''(x : int) : int
  ensures f''(x) > x
{
  x + 1
}

lemma test3()
{
  assert f''(10) > 10; // specificatia instrinseca "f''(x) > x"
                       // este suficienta pentru f''(10) > 10
  // assert f''(10) == 11; // este insuficienta pentru f''(10) == 11
}

// specificatiile instrinseci: sistemul aduce specificatia
// in fiecare punct in care este apelata functia.
// Avantaj: de obicei, programele sunt mai scurte.
// Dezavantaj: daca conditiile specificate sunt mai complicate,
// acest stil (intrinsec) "polueaza" contextul sistemului
// si atunci poate fi mai ineficient procesul de verificare.

// Pentru conditiile mai complicate, ar fi mai util
// de folosit o specificatie extrinseca.




function {:opaque} f'''(x : int) : int
{
  x + 1
}

lemma f'''_gt(x : int)
  ensures f'''(x) > x
{
  reveal f'''; // temporar, in restul lemei, presupune
               // ca f''' nu mai este opaca.
  // ca sa pot demonstra specificatia extrinseca f'''(x) > x
}

lemma test4()
{
  var x := f'''(10);
  var y := f'''(100);
  f'''_gt(5); // aduce in context f'''(5) > 5
  assert f'''(5) > 4;
}

/*REMINDER
function {:opaque} f'(x : int) : int
  ensures f'(x) == x + 1
{
  x + 1
}*/

lemma test5()
{
  var x := f'(10); // in context: f'(10) == 10 + 1
  var y := f'(100); // in context: f'(100) == 100 + 1 
  assert f'(5) > 4; // in context: f'(5) == 5 + 1
}

/*
   SPECIFICATII INTRINSECI:
   - ca postconditie a functiei
   SPECIFICATII EXTRINSECI:
   - ca o lema separata de functie

   Avantaje specificatii intrinseci:
   - mai putin cod de scris
   - mai multa automatizare

   Avantaje specificatii extrinseci:
   - grad mai mare de control
   - unele proprietati sunt imposibil de exprimat intrinsec (vedem mai tarziu un exemplu)
   - potential mai eficient procesul de verificare (deoarece am posibilitatea de a aduce in
   context doar proprietatile de care am strict nevoie)
 */

// EXEMPLU DE PROPRIETATE CARE NU POATE FI EXPRIMATA INTRINSEC

datatype Lista = Empty | Cons(hd : int, tl : Lista)

function lungime(l : Lista) : int
  ensures lungime(l) >= 0 // specificatie intrinseca
  // un exemplu bun de specificatie care merita
  // sa apara ca specificatie intrinseca
  // Motive:
  // (1) specificatia nu este foarte complicata (de exemplu, nu are cuantificatori)
  // (2) fiind vorba de *lungimea* unei liste, este foarte probabil
  //     sa am nevoie sa stiu pentru orice lista ca lungimea ei nu este numar negativ
{
  match l
  case Empty => 0
  case Cons(_, tl) => 1 + lungime(tl)
}

// "lungime" nu este tail-recursive

/*
   lungime(Cons(1, Cons(2, Empty)))

   push pointer catre Cons(1, Cons(2, Empty)
   call lungime


   In assembly, cam asa arata implementarea functiei "lungime":

   mov eax, [esp] // pune in eax varful stivei ???
   cmp eax, Empty // daca eax este empty
   jne l // daca nu este Empty, sari la
   // aici vin instructiunile pentru Empty
   mov eax, 0
   return
 :l
   push eax.tl
   call lungime        -- dupa apelul recursiv
   inc eax             -- apare o postprocesare (incrementarea)
   return


   
  
 */

function lungime_tr(l : Lista, a : int) : int
{
  match l
  case Empty => a
  case Cons(_, tl) => lungime_tr(tl, a + 1)
}

function lungime'(l : Lista) : int
  //ensures lungime(l) == lungime'(l)
{
  lungime_tr(l, 0)
}

/* PRIMA INCERCARE: esec
lemma {:induction false} aux(l : Lista)
  ensures lungime(l) == lungime_tr(l, 0)
{
  if l == Empty {
  } else {
    calc {
      lungime(l);
      ==
        1 + lungime(l.tl);
        ==
          {
            aux(l.tl);
          }
          1 + lungime_tr(l.tl, 0);
          ==
           /// ???
    }
    assume false;
  }
}
 */

lemma {:induction false} aux(l : Lista)
  ensures forall a : int :: a + lungime(l) == lungime_tr(l, a)
{
  if l == Empty {
  } else {
    forall a : int
      ensures a + lungime(l) == lungime_tr(l, a)
    {
      calc {
        a + lungime(l);
        ==
          a + (1 + lungime(l.tl));
          ==
            (a + 1) + lungime(l.tl);
            ==
              {
                aux(l.tl);
              }
              lungime_tr(l.tl, a + 1);
              ==
                lungime_tr(l, a);
      }
    }
  }
}

lemma lungime_lungime'(l : Lista)
  ensures lungime(l) == lungime'(l)
{
  aux(l);
}

// assembly:
/*
   Codul assembly pentru lungime_tr(l, a) arata cam asa:
   
   mov eax, [esp] // pun in eax primul argument
   mov ebx, [esp] + 1 // pun in ebx al doilea argument
   cmp eax, Empty
   jne l
   // daca sunt egale
   mov eax, ebx
   return
 l: // daca nu sunt egale
   push eax.tl // primul argument
   mov eax, ebx
   inc eax
   push eax  // al doilea argument, acumulatorul
   call lungime_tr // apel in coada (tail call)
   return          // fiindca dupa apel vine imediat "return"-ul
   // nu mai este nicio postprocesare

   apelurile tail-recursive sunt foarte simplu de transformat intr-o instructiune "for"
   la  nivel de assembly: in loc de call + return ----> jump
 */


// exemplu:

// [ 1, 2, 3 ] = Cons(1, Cons(2, Cons(3, Empty)))
// [ 4, 5 ] = Cons(4, Cons(5, Empty)
// concatenare( Cons(1, Cons(2, Cons(3, Empty))), Cons(4, Cons(5, Empty))
// ==
// Cons(1, concatenare(Cons(2, Cons(3, Empty)), Cons(4, Cons(5, Empty))))
// ==
// Cons(1, Cons(2, concatenare(Cons(3, Empty), Cons(4, Cons(5, Empty)))))
// == 
// Cons(1, Cons(2, Cons(3, concatenare(Empty, Cons(4, Cons(5, Empty))))))
// ==
// Cons(1, Cons(2, Cons(3, Cons(4, Cons(5, Empty)))))

/*

   [1, 2, 3],     [4, 5]      [ 6, 7 ]

   concat(concat([1, 2, 3], [4, 5]), [6, 7])
   ==       // ASOCIATIVITATAE
   concat([1, 2, 3], concat([4, 5], [6, 7]))
   ==
   [ 1, 2, 3, 4, 5, 6, 7 ]
   
 */


function {:opaque} concatenare(l1 : Lista, l2 : Lista) : Lista
  ensures lungime(concatenare(l1, l2)) == lungime(l1) + lungime(l2)
  ensures l1 == Empty ==> concatenare(l1, l2) == l2
  ensures l2 == Empty ==> concatenare(l1, l2) == l1
{
  match l1
  case Empty => l2
  case Cons(hd, tl) => Cons(hd, concatenare(tl, l2))
}

method test6()
{
  reveal concatenare;
  assert concatenare( Cons(1, Cons(2, Cons(3, Empty))), Cons(4, Cons(5, Empty))) == Cons(1, Cons(2, Cons(3, Cons(4, Cons(5, Empty)))));
}

function concatenare'(l1 : Lista, l2 : Lista) : Lista
  // ensures forall l3 : Lista :: concatenare'(concatenare'(l1, l2), l3) == concatenare'(l1, concatenare'(l2, l3))
  // NICI MACAR NU ESTE POSIBIL SA ENUNT ASOCIATIVITATEA CA O SPECIFICATIE INSTRINSECA
{
  match l1
  case Empty => l2
  case Cons(hd, tl) => Cons(hd, concatenare'(tl, l2))
}

lemma {:induction false} concatenare'_len(l1 : Lista, l2 : Lista)
  ensures lungime(concatenare'(l1, l2)) == lungime(l1) + lungime(l2)
{
  if l1 == Empty {
  } else {
    concatenare'_len(l1.tl, l2);
  }
}


lemma {:induction false} concatenare_asoc(l1 : Lista, l2 : Lista, l3 : Lista)
  ensures concatenare(concatenare(l1, l2), l3) == concatenare(l1, concatenare(l2, l3))
{
  if l1 == Empty {
  } else {
    assert l1 == Cons(l1.hd, l1.tl);
    assert concatenare(l1, l2) == Cons(l1.hd, concatenare(l1.tl, l2)) by { reveal concatenare; }
    assert concatenare(concatenare(l1, l2), l3) == Cons(l1.hd, concatenare(concatenare(l1.tl, l2), l3)) by { reveal concatenare; }
    assert concatenare(l1, concatenare(l2, l3)) == Cons(l1.hd, concatenare(l1.tl, concatenare(l2, l3))) by { reveal concatenare; }
    concatenare_asoc(l1.tl, l2, l3); // IPOTEZA DE INDUCTIE (l1.tl ++ l2) ++ l3 == l1.tl ++ (l2 ++ l3)
  }
}

// pentru astfel de demonstratii, in care transform usor usor un termen intr-altul,
// se preteaza folosirea constructiei "calc"
lemma {:induction false} concatenare_asoc'(l1 : Lista, l2 : Lista, l3 : Lista)
  ensures concatenare(concatenare(l1, l2), l3) == concatenare(l1, concatenare(l2, l3))
{
  if l1 == Empty {
  } else {
    calc {
      concatenare(concatenare(l1, l2), l3);
      ==
        concatenare(concatenare(Cons(l1.hd, l1.tl), l2), l3);
        ==
          {
            reveal concatenare;
          }
          concatenare(Cons(l1.hd, concatenare(l1.tl, l2)), l3);
          ==
            {
              reveal concatenare;
            }
            Cons(l1.hd, concatenare(concatenare(l1.tl, l2), l3));
            ==
              {
                concatenare_asoc'(l1.tl, l2, l3);
              }
              Cons(l1.hd, concatenare(l1.tl, concatenare(l2, l3)));
              ==
                {
                  reveal concatenare;
                }
                concatenare(l1, concatenare(l2, l3));
    }
  }
}
