include "pi.dfy" // seamana cu #include din C

// Cursuri ramase:
  
// recuperare online
// 18 decembrie ora 14h00: demonstrarea nu a programelor
//                         ci a lemelor din matematica

// 14 ianuarie 2027: scrierea/generarea de programe Dafny
// folosind AI

// Organizarea proiectelor mari
module A
{
  import ConstantaPi
  import B
}

module B
{
  const b : int := 100
}

/* nu pot defini module circular
module C
{
  import D
}

module D
{
  import C
   }
   */

module X
{
  function inc(x : int) : int
  {
    x + 1
  }

  // module Constants
  // {
  //   const x : int := 42
  //   const y : int := 7
  // }
}

module X.Constants
{
  const x : int := 42
  const y : int := 7
//  const z : int := 88
}

function useInc(x : int) : int
{
  X.inc(X.inc(x)) + X.Constants.x
}

module Y1
{
  import X
    
  function useInc(x : int) : int
  {
    X.inc(X.inc(x))
  }
}

module Y2
{
  import opened X
    
  function useInc(x : int) : int
  {
    inc(inc(x))
  }
}

abstract module ProcesareNumere
{
  function cresteNumar(x : nat) : nat
    ensures cresteNumar(x) >= x
}

// definesc in mod abstract niste algoritmi
// -- greedy -> un modul abstract cu schema de la greedy
//              rafinat de module care implementeaza alegerea greedy in functie de problema

module Incrementeaza refines ProcesareNumere
{
  function cresteNumar(x : nat) : nat
    ensures cresteNumar(x) == x + 1
  {
    x + 1
  }
}

module Dubleaza refines ProcesareNumere
{
  function cresteNumar(x : nat) : nat
    ensures cresteNumar(x) == x + x
  {
    x + x
  }
}

/*
   module Scadere refines ProcesareNumere
{
  function cresteNumar(x : nat) : nat
  {
    if x == 0 then
      0
    else
      x - 1 // EROARE, nu respecta specificatia din modulul abstract
  }
}
 */

abstract module Exemplu1
{
  import InstantaProcesareNumere : ProcesareNumere

  function proceseaza(x : nat) : nat
  {
    InstantaProcesareNumere.cresteNumar(InstantaProcesareNumere.cresteNumar(x))
  }
}

module Exemplu2 refines Exemplu1
{
  import InstantaProcesareNumere = Dubleaza

  lemma asdf()
  {
    assert proceseaza(2) == 8;
  }
}

module Exemplu3 refines Exemplu1
{
  import InstantaProcesareNumere = Incrementeaza

  lemma asdf()
  {
    assert proceseaza(2) == 4;
  }
}

abstract module MyExample
{
  type T
  function compare(a : T, b : T) : bool // a > b

  function mymax(a : T, b : T) : T
  {
    if compare(a, b) then
      a
    else
      b
  }
}

module MyExampleNat refines MyExample
{
  type T = int

  function compare(a : T, b : T) : bool
  {
    a > b
  }
    
  lemma exampl1()
  {
    assert mymax(3, 4) == 4;
  }
}

module MyExampleString refines MyExample
{
  type T = string

  function compare(a : T, b : T) : bool
  {
    |a| > |b|
  }
    
  lemma exampl1()
  {
    assert mymax("asd", "asdadsadsa") == "asdadsadsa";
  }
}

module Constante
{
  const a : int := 42
  const b : int := 7

  const c : int := b + b

  function d() : int
    ensures d() > 10
  {
    b + b
  }

  //  exporta numele si definitia
  //     vvvvvvvvv
  //export reveals a provides d
  //               ^^^^^^^^^^^
  //              doar signatura, nu si definitia

  export All reveals a, b, c, d
  export Partial reveals a provides d
  export extends Partial
}

module UseConstante
{
  import opened Constante

  lemma exemplu()
  {
    assert a == 42;
    assert d() == d();
    /* assert b == 7;
       assert c == 14; */
    //assert d() == 14;
    assert d() > 8;
  }
}

module UseConstante1
{
  import opened Constante`All

  lemma exemplu()
  {
    assert a == 42;
    assert d() == d();
    assert b == 7;
       assert c == 14;
    assert d() == 14;
    assert d() > 8;
  }
}
