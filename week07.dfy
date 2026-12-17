// 3. Implement a method minArray that computes the minimum in an array of integers.

method minArray(a : array<int>) returns (value : int)
  requires a.Length > 0
  // ce garanteaza metoda?
  ensures exists i :: 0 <= i < a.Length && a[i] == value
  // (1) value apare in tabloul a
  ensures forall i :: 0 <= i < a.Length ==> value <= a[i]
  // (2) orice valoare din a e mai mare decat sau egala cu value
{
  value := a[0];
  var i := 1;
  while i < a.Length
    invariant 1 <= i <= a.Length
    invariant forall i' :: 0 <= i' < i ==> value <= a[i']
    invariant exists i' :: 0 <= i' < i && a[i'] == value
    /*
       INVARIANTII SUNT ADEVARATI LA INITIALIZARE:
       a.Length > 0
       value == a[0]
       i == 1
       ------------/
       1 <= i <= a.Length && 
       forall i' :: 0 <= i' < i ==> value <= a[i']
       --------------------------------------//
       
       INVARIANTII SUNT MENTINUTI DE CORPUL BUCLEI WHILE:
       a.Length > 0
       1 <= i <= a.Length
       forall i' :: 0 <= i' < i ==> value <= a[i']
       i < a.Length
       in = i + 1
       valuen = if a[i] < value then a[i] else value
       ------------/
       1 <= in <= a.Length &&                          
       forall i' :: 0 <= i' < in ==> valuen <= a[i']
       --------------------------------------//


       LA SFARSITUL BUCLEI, POSTCONDITIA ARE LOC
       1 <= i <= a.Length                          (1)
       forall i' :: 0 <= i' < i ==> value <= a[i']      (2)
       i >= a.Length                               (3)      (1)+(3) ==> i == a.Length
       --------------------/
       forall i' :: 0 <= i' < a.Length ==> value <= a[i']
       ---------------------------------------------/
     */
  {
    if a[i] < value {
      value := a[i];
    }
    i := i + 1;
  }
}


method minArrayv2(a : array<int>) returns (value : int)
  // requires a.Length > 0
  // a = [ 10, -1, 8 ] 
  ensures value >= 0 ==> exists i :: 0 <= i < a.Length && a[i] == value
  ensures forall i :: 0 <= i < a.Length ==> value <= a[i]
{
  if a.Length == 0 {
    return -1; /// NOT THE BEST WAY TO
               // SIGNAL THAT ARRAY IS EMPTY
  }
  value := a[0];
  var i := 1;
  while i < a.Length
    invariant 1 <= i <= a.Length
    invariant forall i' :: 0 <= i' < i ==> value <= a[i']
    invariant exists i' :: 0 <= i' < i && a[i'] == value
  {
    if a[i] < value {
      value := a[i];
    }
    i := i + 1;
  }
}

datatype Maybe = Some(value : int) | None

method minArrayv3(a : array<int>) returns (result : Maybe)
  // requires a.Length > 0
  ensures result != None ==>
    exists i :: 0 <= i < a.Length && a[i] == result.value
  ensures result != None ==>
    forall i :: 0 <= i < a.Length ==> result.value <= a[i]
  ensures result == None <==> a.Length == 0
{
  if a.Length == 0 {
    return None;
  }
  var value := a[0];
  var i := 1;
  while i < a.Length
    invariant 1 <= i <= a.Length
    invariant forall i' :: 0 <= i' < i ==> value <= a[i']
    invariant exists i' :: 0 <= i' < i && a[i'] == value
  {
    if a[i] < value {
      value := a[i];
    }
    i := i + 1;
  }
  result := Some(value);
}

method minArrayv4(a : array<int>) returns (value : int)
  requires a.Length > 0
  // ensures exists i :: 0 <= i < a.Length && a[i] == value

  // a[..] transforma un array<T> intr-un seq<T>
  ensures value in a[..]
  ensures forall i :: 0 <= i < a.Length ==> value <= a[i]
{
  value := a[0];
  var i := 1;
  while i < a.Length
    invariant 1 <= i <= a.Length
    invariant forall i' :: 0 <= i' < i ==> value <= a[i']
    invariant value in a[..i]
  {
    if a[i] < value {
      value := a[i];
    }
    i := i + 1;
  }
}


// Pentru [ 4, 7, 9, 3, 2 ], avem value == 7
// Pentru [ 4, 7, 9, 9, 3, 2 ], avem value == ...
// Pentru [ 4 ], avem value == ???
// Pentru [ ], avem value == ???
// Pentru [ 9, 9, 9, 9, 9 ], value == ????
method secondMax(a : array<int>)
  returns (value : int,
  ghost poz_max1 : int,
  ghost poz_max2 : int)
  requires a.Length >= 2
  requires forall i, j :: 0 <= i < j < a.Length ==> a[i] != a[j]
  ensures 0 <= poz_max1 < a.Length
  ensures forall i :: 0 <= i < a.Length ==> a[i] <= a[poz_max1]
  ensures 0 <= poz_max2 < a.Length
  ensures forall i :: 0 <= i < a.Length && i != poz_max1 ==> a[i] <= a[poz_max2]
  ensures a[poz_max2] <= a[poz_max1]
{
  var pos_max1 := 0;
  var pos_max2 := 1;
  if a[pos_max1] < a[pos_max2]
  {
    pos_max1 := 1;
    pos_max2 := 0;
  }
  var i := 2;
  while i < a.Length
    invariant 2 <= i <= a.Length
    invariant 0 <= pos_max1 < i
    invariant 0 <= pos_max2 < i
    invariant a[pos_max2] < a[pos_max1]
    invariant forall i' :: 0 <= i' < i ==> a[i'] <= a[pos_max1]
    invariant forall i' :: 0 <= i' < i && i' != pos_max1 ==> a[i'] <= a[pos_max2]
  {
    if a[i] > a[pos_max1] {
      pos_max2 := pos_max1;
      pos_max1 := i;
    } else if (a[i] > a[pos_max2]) {
      pos_max2 := i;
    }
    i := i + 1;
  }
  return a[pos_max2], pos_max1, pos_max2;
}


function distinct(s : seq<int>) : bool
{
  forall i, j :: 0 <= i < j < |s| ==>
    s[i] != s[j]
}

ghost predicate distinct'(s : seq<int>)
{
  forall i, j :: 0 <= i < j < |s| ==>
    s[i] != s[j]
}

function set_from_seq(s : seq<int>) : set<int>
{
  if |s| == 0 then
    { }
  else
    { s[0] } + set_from_seq(s[1..])
}

lemma set_from_seq_l1(s : seq<int>)
  ensures forall x :: x in set_from_seq(s) ==> x in s
{
}

lemma {:induction false} set_from_seq_l2(s : seq<int>)
  ensures forall x :: x in s ==> x in set_from_seq(s)
{
  if |s| == 0 {
    // nothing
  } else {
    set_from_seq_l2(s[1..]);
  }
}

ghost function seq_from_set(s : set<int>) : seq<int>
  ensures |seq_from_set(s)| == |s|
{
  if s == {} then
    []
  else
    var x :| x in s; // fie x apartine s
    [ x ] + seq_from_set(s - { x })
}

lemma set_seq(s : set<int>)
  ensures set_from_seq(seq_from_set(s)) == s
{
}

// "in general, seq_from_set(set_from_seq(s)) != s"
// exista un s astfel incat seq_from_set(set_from_seq(s)) != s
// lemma seq_set(s : seq<int>)
//   ensures seq_from_set(set_from_seq(s)) == s
// {
//   // [ 1, 1, 2, 3 ] --> { 1, 2, 3 } --> [ 1, 2, 3 ]
// }
lemma in_general_nu()
  ensures exists s :: seq_from_set(set_from_seq(s)) != s
{
  var s := [ 1, 1, 2, 3 ];
  var s' := set_from_seq(s);
  assert s' == { 1, 2, 3 };
  // assert |seq_from_set(s')| == 3;
}

method contains_duplicates(a : array<int>) returns (b : bool)
  ensures b ==> exists x, y :: 0 <= x < y < a.Length && a[x] == a[y]
  ensures !b ==> forall x, y :: 0 <= x < y < a.Length ==> a[x] != a[y]
{
  for i := 0 to a.Length
    invariant 0 <= i <= a.Length
    invariant forall x, y :: 0 <= x < i && x < y < a.Length ==> a[x] != a[y]
  {
    for j := i + 1 to a.Length   
      invariant i + 1 <= j <= a.Length
      invariant forall y :: i + 1 <= y < j ==> a[i] != a[y]
    {
      if a[i] == a[j] {
        return true;
      }
    }
  }
  return false;
}

method swap(a : array<int>, i : int, j : int)
  requires 0 <= i < a.Length
  requires 0 <= j < a.Length
  // requires i != j
  modifies a
  ensures a[i] == old(a[j])
  ensures a[j] == old(a[i])
  ensures forall x :: 0 <= x < a.Length && x != i && x != j ==>
    a[x] == old(a[x])
{
  var t := a[i];
  a[i] := a[j];
  a[j] := t;
}

predicate sorted(s : seq<int>)
{
  forall i, j :: 0 <= i < j < |s| ==> s[i] <= s[j]
}

method insert(a : array<int>, n : int)
  requires 0 <= n < a.Length
  requires sorted(a[0..n])
  modifies a
  ensures sorted(a[0..n+1])
{
  var i := n;
  while i > 0 && a[i] < a[i - 1]
    invariant 0 <= i <= n
    invariant forall x, y :: 0 <= x < y <= n && x != i && y != i ==>
      a[x] <= a[y]
    invariant
      forall y :: i <= y <= n ==> a[i] <= a[y]
  {
    swap(a, i, i - 1);
    i := i - 1;
  }
  assert i != 0 ==> a[i - 1] <= a[i];
  assert forall y :: 0 <= y < i ==> a[y] <= a[i];
}
