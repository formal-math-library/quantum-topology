import Canon.Computability.Counting.SharpP
import Mathlib.Data.Nat.Bits
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Exact evaluation as a function problem

Let `S` be a class of instances, written as binary words by an encoding `e`, and let `v a` be a
list of integers for every instance `a`.

* `Computability.natListEncoding`, `Computability.intListCode`: the binary words of a list of
  natural numbers and of a list of integers.
* `Computability.exactEvaluation e S v q`: the function problem that answers the word of an
  instance `a` in `S` by the word of `v a`, and every other word of length `n` by letters `1`; the
  answers are filled up with letters `1` to the length `q(n)`.
* `Computability.Fits e S v q`: the answers of this problem are not cut short.

The answer of this problem also tells whether a word is the word of an instance in `S`. That the
values of the instances in `S` can be computed in polynomial time, or that computing them is
#P-hard, is said without that information by `Complexity.InFP` and `Complexity.SharpPHard`, for
the instances `a : S` with the codes `e.encode a` and the values `v a`.
-/

namespace Computability

def natCode (m : ℕ) : List (Fin 2) :=
  (Nat.bits m).flatMap (fun b => [0, bif b then 1 else 0]) ++ [1, 0]

def readNats : List (Fin 2) → List Bool → Option (List ℕ)
  | [], acc => if acc = [] then some [] else none
  | [_], _ => none
  | a :: b :: w, acc =>
    if a = 0 then readNats w (decide (b = 1) :: acc)
    else if b = 0 then (readNats w []).map (acc.foldl (fun m c => Nat.bit c m) 0 :: ·)
    else none

def natListEncoding : Encoding (List ℕ) (Fin 2) where
  encode l := l.flatMap natCode
  decode w := (readNats w []).filter fun l => l.flatMap natCode == w
  decode_encode := by
    have h₁ (L acc : List Bool) (w : List (Fin 2)) :
        readNats (L.flatMap (fun b => [0, bif b then 1 else 0]) ++ 1 :: 0 :: w) acc =
          (readNats w []).map ((L.reverse ++ acc).foldl (fun m c => Nat.bit c m) 0 :: ·) := by
      induction L generalizing acc with
      | nil => simp [readNats]
      | cons b L ih =>
        rw [List.flatMap_cons, List.append_assoc]
        show readNats (0 :: (bif b then 1 else 0) :: _) acc = _
        rw [readNats, if_pos rfl]
        show readNats (L.flatMap (fun b => [0, bif b then 1 else 0]) ++ 1 :: 0 :: w) _ = _
        rw [ih]
        cases b <;> simp
    have h₂ (m : ℕ) : (Nat.bits m).foldr Nat.bit 0 = m := by
      induction m using Nat.binaryRec' with
      | zero => simp [Nat.zero_bits]
      | bit b n hb ih => rw [Nat.bits_append_bit n b hb, List.foldr_cons, ih]
    have h₃ (l : List ℕ) : readNats (l.flatMap natCode) [] = some l := by
      induction l with
      | nil => rfl
      | cons m l ih =>
        rw [List.flatMap_cons, natCode, List.append_assoc, List.cons_append, List.cons_append,
          List.nil_append, h₁, ih]
        simp [List.foldl_reverse, h₂]
    intro l
    simp [h₃]

def intListCode (l : List ℤ) : List (Fin 2) :=
  l.flatMap fun z => natCode (if z < 0 then 1 else 0) ++ natCode z.natAbs

variable {α : Type*}

open Classical in
noncomputable def exactEvaluation (e : Encoding α (Fin 2)) (S : Set α) (v : α → List ℤ)
    (q : Polynomial ℕ) : ComputingProblem where
  outLength n := q.eval n
  toFun _ w i :=
    match e.decode (List.ofFn w) with
    | some a => if a ∈ S then (intListCode (v a)).getD i 1 else 1
    | none => 1

def Fits (e : Encoding α (Fin 2)) (S : Set α) (v : α → List ℤ) (q : Polynomial ℕ) : Prop :=
  ∀ (w : List (Fin 2)) (a : α), e.decode w = some a → a ∈ S →
    (intListCode (v a)).length ≤ q.eval w.length

end Computability

namespace Module.Basis

noncomputable def intCoords {m : ℕ} {K : Type*} [AddCommGroup K] [Module ℚ K]
    (b : Basis (Fin m) ℚ K) (z : K) : List ℤ :=
  (List.ofFn fun i => [(b.repr z i).num, ((b.repr z i).den : ℤ)]).flatten

end Module.Basis
