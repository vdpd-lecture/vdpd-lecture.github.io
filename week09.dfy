// (1) DEEP EMBEDDING
// (2) SHALLOW EMBEDDING
// "scufundare profunda/superficiala"

// De multe ori, am nevoie sa reprezint intr-un limbaj
// un alt limbaj.

// De exemplu, intr-un compilator de C++ am nevoie sa
// reprezind cod C++.

// Studiu de caz: cum se poate reprezenta Logica Propozitionala
// in Dafny.

// Formula "p /\ q" poate fi reprezentata in doua moduri:
// (1) direct in sintaxa limbajului tinta

lemma exemplu1(p : bool, q : bool)
  requires p && q     // formula p && q este reprezentata
  ensures p          // direct in limbajul Dafny
{                    // shallow embedding
}

// (2) ca o structura de date din limbajul tinta
method exemplu2()
{
  var formula : string := "p && q"; // deep embedding
  // formula este o valoare de un anumit tip din limbaj (tipul este string)
}

datatype Formula = Var(string)
  | Not(f1 : Formula)
  | And(f1 : Formula, f2 : Formula)
  | Or(f1 : Formula, f2 : Formula)
  | Impl(f1 : Formula, f2 : Formula)

datatype Connective = CNot | CAnd | COr | CImpl

function connectives(f : Formula) : set<Connective>
{
  match f
    case Var(_) => { }
    case Not(f1) => { CNot } + connectives(f1)
    case And(f1, f2) => { CAnd } + connectives(f1) + connectives(f2)
    case Or(f1, f2) => { COr } + connectives(f1) + connectives(f2)
    case Impl(f1, f2) => { CImpl } + connectives(f1) + connectives(f2)
}

method exemplu8()
{
  assert connectives(And(Var("p"), Var("q"))) == { CAnd };
  assert connectives(Or(And(Var("p"), Var("q")), Var("r"))) == { CAnd, COr };
}
  
method exemplu3()
{
  var formula : Formula := And(Var("p"), Var("q"));
}

// Avantaj shallow embedding: mai simplu
// Dezavantaj deep embedding: mai complicat (trebuie sa definesc structura de date)

// Dezavantaj shallow embedding: 
// Avantaj deep embedding: putem face calcule cu formulele

function subf(f : Formula) : set<Formula>
{
  match f
    case Var(x) => { f }
    case Not(f1) => { f } + subf(f1)
    case And(f1, f2) => { f } + subf(f1) + subf(f2)
    case Or(f1, f2) => { f } + subf(f1) + subf(f2)
    case Impl(f1, f2) => { f } + subf(f1) + subf(f2)
}

lemma exemplu4()
{
  var formula : Formula := And(Var("p"), Var("q"));
  assert subf(formula) == { And(Var("p"), Var("q")), Var("p"), Var("q") };
}

function max(a : nat, b : nat) : nat
{
  if a > b then a else b
}

function h(f : Formula) : nat
{
  match f
    case Var(_) => 1
    case Not(f1) => 1 + h(f1)
    case And(f1, f2) => 1 + max(h(f1), h(f2))
    case Or(f1, f2) => 1 + max(h(f1), h(f2))
    case Impl(f1, f2) => 1 + max(h(f1), h(f2))
}

function size(f : Formula) : nat
{
  match f
    case Var(_) => 1
    case Not(f1) => 1 + size(f1)
    case And(f1, f2) => 1 + size(f1) +  size(f2)
    case Or(f1, f2) => 1 + size(f1) + size(f2)
    case Impl(f1, f2) => 1 + size(f1) + size(f2)
}

method exemplu5()
{
  assert h(And(Var("p"), Var("q"))) == 2;
  assert size(And(Var("p"), Var("q"))) == 3;
}

lemma h_le_size_induction_true(f : Formula)
  ensures h(f) <= size(f)
{
}

lemma {:induction false} h_le_size(f : Formula)
  ensures h(f) <= size(f)
{
  if f.Var? {
    assert h(f) == 1;
    assert size(f) == 1;
  } else if f.Not? {
    assert h(f) == h(f.f1) + 1;
    assert size(f) == size(f.f1) + 1;
    h_le_size(f.f1); // h(f.f1) <= size(f.f1)
  } else if f.And? {
    assert h(f) == 1 + max(h(f.f1), h(f.f2));
    assert size(f) == 1 + size(f.f1) + size(f.f2);
    h_le_size(f.f1);
    h_le_size(f.f2);
  } else if f.Or? {
    assert h(f) == 1 + max(h(f.f1), h(f.f2));
    assert size(f) == 1 + size(f.f1) + size(f.f2);
    h_le_size(f.f1);
    h_le_size(f.f2);
  } else if f.Impl? {
    assert h(f) == 1 + max(h(f.f1), h(f.f2));
    assert size(f) == 1 + size(f.f1) + size(f.f2);
    h_le_size(f.f1);
    h_le_size(f.f2);
  }
}

// Refinement types = tip de baza + un predicat pe care trebuie sa-l
//                    respecte valorile de tipul respectiv

type Nat = x : int | x >= 0

lemma exemplu6()
{
  var x : Nat := 10;
  //var y : Nat := -3;
}

type numarstrictpozitiv = x : int | x > 0 witness 42

function imparte100lax'(x : numarstrictpozitiv) : Nat
{
  100 / x
}

function imparte100lax(x : int) : int
  requires x > 0
{
  100 / x
}

type LP_and_or_not = f : Formula | connectives(f) <= { CAnd, COr, CNot } witness Var("p")

method exemplu9()
{
  var f1 : Formula := Impl(Var("p"), Var("q"));
  //var f2 : LP_and_or_not := f1;
  var f3 : Formula := And(Var("p"), Var("q"));
  var f4 : LP_and_or_not := f3;
}

function removeImpl'(f : Formula) : LP_and_or_not
{
  Var("p")
}

type TruthAssignment = string -> bool

function eval(f : Formula, tau : TruthAssignment) : bool
{
  match f
    case Var(x) => tau(x)
    case Not(f1) => !eval(f1, tau)
    case And(f1, f2) => eval(f1, tau) && eval(f2, tau)
    case Or(f1, f2) => eval(f1, tau) || eval(f2, tau)
    case Impl(f1, f2) => (eval(f1, tau) ==> eval(f2, tau))
}

ghost function equivalent(f1 : Formula, f2 : Formula) : bool
{
  forall tau : TruthAssignment :: eval(f1, tau) == eval(f2, tau)
}

function tau1(x : string) : bool
{
  if x == "p" || x == "q" then
    true
  else
    false
}

function tau2(x : string) : bool
{
  x in { "p", "p1", "r" }
}

lemma exemplu10()
{
  assert eval(And(Var("p"), Var("q")), tau1) == true;
  assert eval(And(Var("p"), Var("q")), tau2) == false;
  assert equivalent(Not(And(Var("p"), Var("q"))),
    Or(Not(Var("p")), Not(Var("q"))));
}

function removeImpl(f : Formula) : LP_and_or_not
  ensures equivalent(f, removeImpl(f))
{
  match f
    case Var(x) => Var(x)
    case Not(f1) => Not(removeImpl(f1))
    case And(f1, f2) => And(removeImpl(f1), removeImpl(f2))
    case Or(f1, f2) => Or(removeImpl(f1), removeImpl(f2))
    case Impl(f1, f2) =>
      assert connectives(Or(Not(removeImpl(f1)), removeImpl(f2))) == { COr, CNot } +
      connectives(removeImpl(f1)) + connectives(removeImpl(f2));
      Or(Not(removeImpl(f1)), removeImpl(f2))
}

ghost function valid(f : Formula) : bool
{
  forall tau : TruthAssignment :: eval(f, tau) == true
}

lemma exemplu11()
{
  assert valid(Or(Var("p"), Not(Var("p"))));
}

ghost function conseq(gamma : set<Formula>, f : Formula) : bool
{
  forall tau : TruthAssignment :: 
    (forall psi :: psi in gamma ==> eval(psi, tau) == true) ==>
    eval(f, tau) == true
}

lemma {:induction false} implication_conseq(f1 : Formula, f2 : Formula)
   ensures conseq({ f1 }, f2) <==> valid(Impl(f1, f2))
{
  assert conseq({ f1 }, f2) ==> valid(Impl(f1, f2));
  if valid(Impl(f1, f2)) {
    forall tau : TruthAssignment
      ensures (forall psi :: psi in { f1 } ==> eval(psi, tau) == true) ==>
      eval(f2, tau) == true
    {
      if forall psi :: psi in { f1 } ==> eval(psi, tau) == true
      {
        assert eval(f1, tau) == true;
        assert eval(Impl(f1, f2), tau) == true;
        assert eval(f2, tau) == true;
      }
    }
  }
}
