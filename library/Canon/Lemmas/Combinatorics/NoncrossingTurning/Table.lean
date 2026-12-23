/-
Tables for pairs of noncrossing partitions against chains.
-/
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Bitwise

/-!
# Tables of noncrossing partitions for kernel checks

Partitions of `m + 1` points are listed by labellings by least representatives, in the order of
rank. A table packs for each of them the set of its vectors, rank and comparable partitions, and
for each chosen pair of points the partitions outside its product set. Positions of lowest bits
are hints found through a table modulo a prime; what they point to is always tested.

## Main definitions

* `NoncrossingPartition.Turning.Table`: the data.
* `NoncrossingPartition.Turning.Table.checkRow`, `checkRelation`, `checkPair`, `checkStates`,
  `checkGood`: the tests.
-/

namespace NoncrossingPartition.Turning

/-- The value at `x` of a labelling. -/
def lab (l : List ℕ) (x : ℕ) : ℕ := l.getD x 0

/-- No earlier two points of one block separate a point of the block of `j` from the next one. -/
def canJoin (l : List ℕ) (j : ℕ) : Bool :=
  Nat.beq j l.length || Nat.beq (lab l j) j &&
    (List.range l.length).all fun c => (List.range c).all fun b => (List.range b).all fun a =>
      !(Nat.beq (lab l a) (lab l c) && Nat.beq (lab l b) j) || Nat.beq (lab l a) (lab l b)

/-- The labellings of noncrossing partitions by least representatives. -/
def labellings : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => (labellings k).flatMap fun l =>
      ((List.range (k + 1)).filter (canJoin l)).map fun j => l ++ [j]

/-- The number of points less that of representatives. -/
def rankOf (n : ℕ) (l : List ℕ) : ℕ :=
  n - ((List.range n).filter fun x => Nat.beq (lab l x) x).length

/-- The labellings in the order of rank. -/
def sortedLabellings (n : ℕ) : List (List ℕ) :=
  (List.range n).flatMap fun r => (labellings n).filter fun l => Nat.beq (rankOf n l) r

/-- A labelling by least representatives whose fibres do not cross. -/
def isLabelling (n : ℕ) (l : List ℕ) : Bool :=
  ((List.range n).all fun x => Nat.ble (lab l x) x && Nat.beq (lab l (lab l x)) (lab l x)) &&
    (List.range n).all fun d => (List.range d).all fun c => (List.range c).all fun b =>
      (List.range b).all fun a =>
        !(Nat.beq (lab l a) (lab l c) && Nat.beq (lab l b) (lab l d)) ||
          Nat.beq (lab l a) (lab l b)

/-- The block of `x` among the first `m` points, in binary. -/
def blockMask (m : ℕ) (l : List ℕ) (x : ℕ) : ℕ :=
  ((List.range m).filter fun y => Nat.beq (lab l y) (lab l x)).foldr
    (fun y acc => Nat.lor (2 ^ y) acc) 0

/-- The blocks off the last point, in binary. -/
def otherMasks (m : ℕ) (l : List ℕ) : List ℕ :=
  ((List.range m).filter fun x => Nat.beq (lab l x) x && !Nat.beq x (lab l m)).map (blockMask m l)

/-- The number of points among the first `m` in a set is odd. -/
def parity (m f : ℕ) : Bool := Nat.beq (((List.range m).filter f.testBit).length % 2) 1

/-- The partition has the point `i` alone or with `j`. -/
def inProduct (n : ℕ) (l : List ℕ) (i j : ℕ) : Bool :=
  ((List.range n).all fun y => !Nat.beq (lab l i) (lab l y) || Nat.beq y i) ||
    Nat.beq (lab l i) (lab l j)

/-- The number with the bit `k` where the `k`-th element satisfies `p`. -/
def maskBy {α : Type*} (p : α → Bool) (l : List α) : ℕ :=
  l.foldr (fun o acc => Nat.add (Nat.mul 2 acc) (bif p o then 1 else 0)) 0

/-- The slot `i` of width `w`. -/
def slot (w P i : ℕ) : ℕ := Nat.land (Nat.shiftRight P (Nat.mul w i)) (2 ^ w - 1)

/-- The data of the partitions of `points + 1` points. -/
structure Table where
  /-- One less than the number of points. -/
  points : ℕ
  /-- The number of partitions. -/
  count : ℕ
  /-- The sets of vectors, `2 ^ points` bits each. -/
  subs : ℕ
  /-- The ranks, four bits each. -/
  ranks : ℕ
  /-- The comparable partitions, `count` bits each. -/
  comps : ℕ
  /-- The comparable partitions in reverse order, as hints. -/
  revComps : ℕ
  /-- The odd sets. -/
  oddSets : ℕ
  /-- A prime modulo which the powers of two below `2 ^ count` differ. -/
  modulus : ℕ
  /-- The exponents by residue, nine bits each. -/
  positions : ℕ
  /-- Two points and the partitions outside their product set. -/
  products : List (ℕ × ℕ × ℕ)
  /-- The partitions covered by each partition. -/
  covers : List (List ℕ)
  /-- Masks of chains ending at each partition. -/
  states : List (List ℕ)
  /-- Masks that meet all of the last states. -/
  goods : List ℕ
  /-- The masks of `goods`, in binary. -/
  goodBits : ℕ

namespace Table

variable (T : Table)

/-- The set of vectors of a partition. -/
def sub (i : ℕ) : ℕ := slot (2 ^ T.points) T.subs i

/-- The rank of a partition. -/
def rk (i : ℕ) : ℕ := slot 4 T.ranks i

/-- The partitions comparable to one. -/
def comp (i : ℕ) : ℕ := slot T.count T.comps i

/-- A hint for the lowest bit. -/
def low (x : ℕ) : ℕ :=
  slot 9 T.positions (Nat.mod (Nat.xor x (Nat.land x (Nat.sub x 1))) T.modulus)

/-- The product sets containing a partition. -/
def maskAt (i : ℕ) : ℕ := maskBy (fun o => !o.2.2.testBit i) T.products

/-- The product sets containing every partition of a set. -/
def pairMask (c : ℕ) : ℕ := maskBy (fun o => Nat.beq (Nat.land o.2.2 c) 0) T.products

/-- The sets of vectors nest. -/
def leCode (i j : ℕ) : Bool := Nat.beq (Nat.land (T.sub i) (T.sub j)) (T.sub i)

/-- The table of odd sets is right. -/
def checkOdd : Bool := (List.range (2 ^ T.points)).all fun f =>
  Bool.decEq (T.oddSets.testBit f) (parity T.points f) |>.decide

/-- The tests of one partition. -/
def checkRow (l : List ℕ) (i : ℕ) : Bool :=
  isLabelling (T.points + 1) l && Nat.beq (T.rk i) (rankOf (T.points + 1) l) &&
    ((List.range (2 ^ T.points)).all fun f => Bool.decEq ((T.sub i).testBit f)
      ((otherMasks T.points l).all fun B => !T.oddSets.testBit (Nat.land f B)) |>.decide) &&
    T.products.all fun o => inProduct (T.points + 1) l o.1 o.2.1 || o.2.2.testBit i

/-- The tests of an ordered pair: the order, the comparable partitions and the covers. -/
def checkRelation (cov : List ℕ) (j i : ℕ) : Bool :=
  !T.leCode i j ||
    Nat.ble i j && (T.comp i).testBit j && (T.comp j).testBit i &&
      (Nat.beq i j || cov.any (Nat.beq i) ||
        Nat.blt i (T.low (Nat.shiftLeft
            (Nat.shiftRight (Nat.land (T.comp i) (T.comp j)) (i + 1)) (i + 1))) &&
          Nat.blt (T.low (Nat.shiftLeft
            (Nat.shiftRight (Nat.land (T.comp i) (T.comp j)) (i + 1)) (i + 1))) j &&
          T.leCode i (T.low (Nat.shiftLeft
            (Nat.shiftRight (Nat.land (T.comp i) (T.comp j)) (i + 1)) (i + 1))) &&
          T.leCode (T.low (Nat.shiftLeft
            (Nat.shiftRight (Nat.land (T.comp i) (T.comp j)) (i + 1)) (i + 1))) j)

/-- The test of a pair once the common comparable partitions `c` and the hints are given. -/
def checkPairWith (i j c z z' : ℕ) : Bool :=
  Nat.blt z T.count && Nat.blt z' T.count &&
      Nat.beq (T.sub z) (Nat.land (T.sub i) (T.sub j)) && T.leCode i z' && T.leCode j z' &&
      Nat.beq (Nat.add (T.rk z') (T.rk z)) (Nat.add (T.rk i) (T.rk j)) ||
    T.goodBits.testBit (T.pairMask c)

/-- The test of a pair: closed in the subspaces, or of a good mask. -/
def checkPair (i j : ℕ) : Bool :=
  T.checkPairWith i j (Nat.land (T.comp i) (T.comp j))
    (T.count - 1 - T.low (Nat.shiftLeft (Nat.shiftRight
      (Nat.land (slot T.count T.revComps i) (slot T.count T.revComps j))
        (T.count - 1 - i)) (T.count - 1 - i)))
    (T.low (Nat.shiftLeft (Nat.shiftRight (Nat.land (T.comp i) (T.comp j)) j) j))

/-- The tests of the states of one partition. -/
def checkStates (st : List ℕ) (cov : List ℕ) (j : ℕ) : Bool :=
  !st.isEmpty && (st.all fun s => Nat.beq (Nat.land s (T.maskAt j)) s) &&
    T.leCode j (T.count - 1) &&
    cov.all fun c => Nat.blt c j && (T.states.getD c []).all fun s => st.any fun s' =>
      Nat.beq (Nat.land s' (Nat.land s (T.maskAt j))) s'

/-- The good masks meet the last states and make the table of good bits. -/
def checkGood : Bool :=
  (T.goods.all fun g => (T.states.getD (T.count - 1) []).all fun c => !Nat.beq (Nat.land g c) 0) &&
    Nat.beq T.goodBits (T.goods.foldr (fun g acc => Nat.lor (2 ^ g) acc) 0)

end Table

end NoncrossingPartition.Turning
