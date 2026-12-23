/-
A search through the tilings of a diagram, made for the kernel.
-/
import Mathlib.Data.Nat.Notation
import Mathlib.Util.CompileInductive

/-!
# A search through tilings

A diagram falls into one part with a given rim and parts with four ends.  They are found one after
the other: an open end of the known parts leads to a new part, and each of the three other ends of
the new part leads to an open end or to parts that are not known yet.  A list of numbers says which
open end comes next in each case, and by which unions of parts the cases are excluded in which too
few arcs lead out of a union of parts.

All functions here are made for quick evaluation by the kernel, and so they use recursors and the
functions that the kernel knows.  The number `128 ^ i` stands for the arc with the number `i`, and
parts and holes are given by the sums of the numbers of their arcs.

## Main definition

* `RefinedNotions.TilingSearch.run`: the search.
-/

namespace RefinedNotions.TilingSearch

/-- Goes on with the instructions `p`, unless there are none. -/
def next (p : List ℕ) (f : List ℕ → List ℕ) : List ℕ := p.rec [] fun a l _ => f (a :: l)

/-- The least number of parts with `i` ends together. -/
def least (i : ℕ) : ℕ := Nat.div (Nat.add i 3) 4

/-- A new end leads to one of the open ends `t`, which are the ends `u` from the place `i` on.  The
ends before this place lie round a hole of their own then. -/
def joins (K : ℕ → ℕ → Bool)
    (h : ℕ → ℕ → List ℕ → ℕ → List ℕ → ℕ → List (ℕ × List ℕ) → List ℕ → List ℕ)
    (u : List ℕ) (s : ℕ) (e : List ℕ) (z : ℕ) (R : List (ℕ × List ℕ)) (t : List ℕ) :
    ℕ → ℕ → List ℕ → List ℕ :=
  t.rec (fun _ _ p => p) fun y B r i a p =>
    (Nat.beq (Nat.land i 1) 0).rec (r (Nat.succ i) (Nat.add a y) p)
      ((Nat.beq i 0).rec
        ((K a (least i)).rec
          (next (h 0 0 B (Nat.sub (Nat.sub s a) y) (y :: e) (Nat.add z y) ((a, u.take i) :: R) p)
            (r (Nat.succ i) (Nat.add a y)))
          (r (Nat.succ i) (Nat.add a y) p))
        (next (h 0 0 B (Nat.sub s y) (y :: e) (Nat.add z y) R p) (r (Nat.succ i) (Nat.add a y))))

/-- The new ends lead to parts that are not known, and get the numbers `W`, or to open ends. -/
def place (K : ℕ → ℕ → Bool) (g : List ℕ → ℕ → List (ℕ × List ℕ) → List ℕ → List ℕ)
    (W : List ℕ) :
    ℕ → ℕ → List ℕ → ℕ → List ℕ → ℕ → List (ℕ × List ℕ) → List ℕ → List ℕ :=
  W.rec
    (fun _ _ u s e z R p => (Nat.beq s 0).rec
      ((K s (least (Nat.mod s 127))).rec (g e z ((s, u) :: R) p) p) (g e z R p))
    fun w _ h f a u s e z R p =>
      next (h (Nat.succ f) (Nat.add a w) (w :: u) (Nat.add s w) (w :: e) (Nat.add z w) R p)
        (joins K h u s e z R (u.drop f) f a)

/-- The parts with the binary digits `q`: the exclusive disjunction of their codes, and their number
less one. -/
def pick (k : ℕ) (P : List (ℕ × List ℕ)) : ℕ → ℕ → ℕ → (ℕ → ℕ → List ℕ) → List ℕ :=
  P.rec
    (fun _ A n c => (Nat.succ A).rec [] fun A _ => n.rec [] fun n _ =>
      (Nat.ble (Nat.add n 2) k).rec [] (c A n))
    fun e _ r q A n c => (Nat.beq (Nat.land q 1) 0).rec
      (r (Nat.div q 2) (Nat.xor A e.1) (Nat.succ n) c) (r (Nat.div q 2) A n c)

/-- Tests for the code `a` of at least `l` parts: together with one of `m` unions of known parts, or
alone, they have too few ends. -/
def tests (lim : ℕ → ℕ) (P : List (ℕ × List ℕ)) (k m : ℕ) :
    ℕ → ((ℕ → ℕ → Bool) → List ℕ) → List ℕ :=
  m.rec (fun _ c => c fun a l => Nat.ble (Nat.mod a 127) (lim l)) fun _ h q c =>
    pick k P q 0 0 fun A n => h (Nat.shiftRight q k) fun T => c fun a l =>
      (Nat.ble (Nat.mod (Nat.xor A a) 127) (lim (Nat.succ (Nat.add n l)))).rec (T a l) true

/-- The tests for a new part with the code `z` and for what lies in the holes `Q`, where `r` parts
are left. -/
def kills (T : ℕ → ℕ → Bool) (r z : ℕ) (Q : List (ℕ × List ℕ)) : Bool :=
  (T z 1).rec (Q.rec false fun s Q' _ => Q'.rec (T s.1 r) fun _ _ _ => Q.rec false fun s _ h =>
    (T (Nat.xor z s.1) (Nat.succ (least (Nat.mod s.1 127)))).rec h true) true

/-- The search.  The lists `P` and `H` give the known parts and the holes, `k` is the number of the
known parts, and `o` is the code of the part `0` and the known parts together. -/
def walk (lim : ℕ → ℕ) (M e : ℕ) (leaf : List (ℕ × List ℕ) → List (ℕ × List ℕ) → ℕ → Bool)
    (n : ℕ) : List (ℕ × List ℕ) → ℕ → ℕ → List (ℕ × List ℕ) → List ℕ → List ℕ :=
  n.rec (fun _ _ _ _ _ => []) fun _ h P k o H p => p.rec [] fun p q _ =>
    (Nat.beq (Nat.land p 1) 0).rec
      (let i := Nat.land (Nat.shiftRight p 1) 7
      let a := Nat.land (Nat.shiftRight p 4) 31
      let c := Nat.pow 128 (Nat.add e (Nat.mul 3 k))
      let r := Nat.sub M (Nat.succ k)
      tests lim P k (Nat.land (Nat.shiftRight p 9) 15) (Nat.shiftRight p 13) fun T =>
        ((H.getD i (0, [])).2.drop a ++ (H.getD i (0, [])).2.take a).rec [] fun x u _ =>
          place T (fun e z R p => (Nat.ble (Nat.mod (Nat.xor o z) 127) (Nat.mul 4 r)).rec p
              ((kills T r z R).rec (h ((z, e) :: P) (Nat.succ k) (Nat.xor o z) R p) p))
            [c, Nat.mul 128 c, Nat.mul 16384 c] 0 0 u (Nat.sub (H.getD i (0, [])).1 x) [x] x
            (H.eraseIdx i) q)
      ((leaf P H (Nat.div p 2)).rec [] q)

/-- The arcs with the numbers `l`, with their sum. -/
def arcs (l : List ℕ) : ℕ × List ℕ := ((l.map fun i => 128 ^ i).sum, l.map fun i => 128 ^ i)

/-- The search for a part `0` with `e` ends, from the state on in which parts with the ends `P` are
known and the holes `H` are left. -/
def run (lim : ℕ → ℕ) (M e : ℕ) (leaf : List (ℕ × List ℕ) → List (ℕ × List ℕ) → ℕ → Bool)
    (P H : List (List ℕ)) (p : List ℕ) : Bool :=
  (walk lim M e leaf (Nat.succ (Nat.succ M)) (P.map arcs) P.length
    ((P.map arcs).foldl (fun A s => Nat.xor A s.1) (arcs (List.range e)).1) (H.map arcs) p).rec
      false fun _ _ _ => true

/-- A test that is extended by searches which begin at the states `X`. -/
def resume (X : List (List (List ℕ) × List (List ℕ))) (leaf : List (ℕ × List ℕ) → ℕ → Bool)
    (P H : List (ℕ × List ℕ)) (q : ℕ) : Bool :=
  (Nat.land q 1).rec (leaf P (Nat.div q 2)) fun _ _ => X.any fun x =>
    (P, H) == (x.1.map arcs, x.2.map arcs)

end RefinedNotions.TilingSearch
