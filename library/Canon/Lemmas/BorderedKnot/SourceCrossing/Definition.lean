/-
The operations of a positive crossing as Ozsváth and Szabó define them.
-/
import Canon.BorderedKnot.Crossing

/-!
# The source's operations of a positive crossing

Ozsváth and Szabó define the operations of a positive crossing in two steps.  First comes the
crossing of two strands, over the algebra `B(2)`: a diagram, tables for two inputs and for exterior
generators, and rules that extend them.  For more strands, a term is one of the right weight whose
type is a term for two strands.  This file writes down the first step and the types; page numbers are
those of `ozsvath-szabo-kauffman-states-bordered`.

This file contains definitions for lemmas only.

## Main definitions

* `BorderedKnot.SourceCrossing.Action`: the terms of the operations for two strands.
* `BorderedKnot.SourceCrossing.typeAt`: the type of a pure element.
-/

namespace BorderedKnot.SourceCrossing

open SliceState DAOperations

/-! ### The crossing of two strands -/

/-- The seven products of shifts in elementary elements of `B(2)` (p. 55). -/
inductive Shifts : Type
  | one
  | L₁
  | R₁
  | L₂
  | R₂
  | L₁L₂
  | R₂R₁
  deriving DecidableEq

/-- An elementary element of `B(2)` (p. 55): `⟨e, a, b⟩` is the product `e U₁ᵃ U₂ᵇ`. -/
@[ext]
structure Elementary : Type where
  /-- The product of shifts. -/
  shifts : Shifts
  /-- The exponent of `U₁`. -/
  u₁ : ℕ
  /-- The exponent of `U₂`. -/
  u₂ : ℕ
  deriving DecidableEq

/-- The product with `U₁ʳ U₂ˢ`. -/
def Elementary.mul (a : Elementary) (r s : ℕ) : Elementary :=
  ⟨a.shifts, a.u₁ + r, a.u₂ + s⟩

/-- The solid arrows of the diagram of p. 54: `(X, a, b, Y)` stands for the label `b ⊗ a` on the
arrow from `X` to `Y`, which says that `b ⊗ Y` appears in `δ¹₂(X, a)`. -/
def diagram : List (Corner × Elementary × Elementary × Corner) :=
  [(.north, ⟨.one, 0, 0⟩, ⟨.one, 0, 0⟩, .north),
    (.north, ⟨.L₁L₂, 0, 0⟩, ⟨.L₁L₂, 0, 0⟩, .north),
    (.north, ⟨.R₂R₁, 0, 0⟩, ⟨.R₂R₁, 0, 0⟩, .north),
    (.west, ⟨.one, 0, 0⟩, ⟨.one, 0, 0⟩, .west),
    (.east, ⟨.one, 0, 0⟩, ⟨.one, 0, 0⟩, .east),
    (.south, ⟨.one, 0, 0⟩, ⟨.one, 0, 0⟩, .south),
    (.north, ⟨.L₁, 0, 0⟩, ⟨.one, 0, 1⟩, .west),
    (.north, ⟨.R₂, 0, 0⟩, ⟨.R₂R₁, 0, 0⟩, .west),
    (.west, ⟨.R₁, 0, 0⟩, ⟨.one, 0, 0⟩, .north),
    (.west, ⟨.L₂, 1, 0⟩, ⟨.L₁L₂, 0, 0⟩, .north),
    (.east, ⟨.L₂, 0, 0⟩, ⟨.one, 0, 0⟩, .north),
    (.east, ⟨.R₁, 0, 1⟩, ⟨.R₂R₁, 0, 0⟩, .north),
    (.north, ⟨.R₂, 0, 0⟩, ⟨.one, 1, 0⟩, .east),
    (.north, ⟨.L₁, 0, 0⟩, ⟨.L₁L₂, 0, 0⟩, .east),
    (.west, ⟨.one, 1, 0⟩, ⟨.L₁L₂, 0, 0⟩, .east),
    (.east, ⟨.one, 0, 1⟩, ⟨.R₂R₁, 0, 0⟩, .west)]

/-- `b ⊗ Y` appears in `δ¹₂(X, a)`, for elements without exterior generators: the diagram and the
local extension rules (p. 55). -/
inductive One : Corner → Elementary → Elementary → Corner → Prop
  | arrow {X Y a b} : (X, a, b, Y) ∈ diagram → One X a b Y
  | both {X Y a b} : One X a b Y → One X (a.mul 1 1) (b.mul 1 1) Y
  | north₁ {Y a b} : One .north a b Y → One .north (a.mul 1 0) (b.mul 0 1) Y
  | north₂ {Y a b} : One .north a b Y → One .north (a.mul 0 1) (b.mul 1 0) Y
  | west₁ {Y a b} : One .west a b Y → One .west (a.mul 1 0) (b.mul 0 1) Y
  | east₂ {Y a b} : One .east a b Y → One .east (a.mul 0 1) (b.mul 1 0) Y

/-- `b ⊗ Y` appears in `δ¹₃(S, a, a')`, for elements without exterior generators: the table of
p. 55, line by line, and its extension by `U₁ U₂` (p. 56). -/
inductive Two : Elementary → Elementary → Elementary → Corner → Prop
  | east (t : ℕ) : Two ⟨.R₁, 0, 0⟩ ⟨.R₂, 0, t⟩ ⟨.R₁, t, 0⟩ .east
  | east_lt {n t : ℕ} {a a' : Elementary} (h : n < t)
      (ha : (a, a') = (⟨.one, n + 1, 0⟩, ⟨.one, 0, t⟩) ∨ (a, a') = (⟨.R₁, n, 0⟩, ⟨.L₁, 0, t⟩) ∨
        (a, a') = (⟨.L₂, n + 1, 0⟩, ⟨.R₂, 0, t - 1⟩)) : Two a a' ⟨.L₂, t, n⟩ .east
  | east_le {n t : ℕ} {a a' : Elementary} (h : 1 ≤ t ∧ t ≤ n)
      (ha : (a, a') = (⟨.one, 0, t⟩, ⟨.one, n + 1, 0⟩) ∨ (a, a') = (⟨.R₁, 0, t⟩, ⟨.L₁, n, 0⟩) ∨
        (a, a') = (⟨.L₂, 0, t - 1⟩, ⟨.R₂, n + 1, 0⟩)) : Two a a' ⟨.L₂, t, n⟩ .east
  | west (n : ℕ) : Two ⟨.L₂, 0, 0⟩ ⟨.L₁, n, 0⟩ ⟨.L₂, 0, n⟩ .west
  | west_lt {n t : ℕ} {a a' : Elementary} (h : t < n)
      (ha : (a, a') = (⟨.one, 0, t + 1⟩, ⟨.one, n, 0⟩) ∨ (a, a') = (⟨.L₂, 0, t⟩, ⟨.R₂, n, 0⟩) ∨
        (a, a') = (⟨.R₁, 0, t + 1⟩, ⟨.L₁, n - 1, 0⟩)) : Two a a' ⟨.R₁, t, n⟩ .west
  | west_le {n t : ℕ} {a a' : Elementary} (h : 1 ≤ n ∧ n ≤ t)
      (ha : (a, a') = (⟨.one, n, 0⟩, ⟨.one, 0, t + 1⟩) ∨ (a, a') = (⟨.L₂, n, 0⟩, ⟨.R₂, 0, t⟩) ∨
        (a, a') = (⟨.R₁, n - 1, 0⟩, ⟨.L₁, 0, t + 1⟩)) : Two a a' ⟨.R₁, t, n⟩ .west
  | north_lt {n t : ℕ} {a a' : Elementary} (h : n < t)
      (ha : (a, a') = (⟨.one, n + 1, 0⟩, ⟨.L₂, 0, t⟩) ∨ (a, a') = (⟨.R₁, n, 0⟩, ⟨.L₁L₂, 0, t⟩) ∨
        (a, a') = (⟨.L₂, n + 1, 0⟩, ⟨.one, 0, t⟩)) : Two a a' ⟨.L₂, t, n⟩ .north
  | north_le {n t : ℕ} {a a' : Elementary} (h : 1 ≤ t ∧ t ≤ n)
      (ha : (a, a') = (⟨.L₂, 0, t⟩, ⟨.one, n + 1, 0⟩) ∨ (a, a') = (⟨.one, 0, t⟩, ⟨.L₂, n + 1, 0⟩) ∨
        (a, a') = (⟨.R₁, 0, t⟩, ⟨.L₁L₂, n, 0⟩)) : Two a a' ⟨.L₂, t, n⟩ .north
  | north_zero (n : ℕ) : Two ⟨.L₂, 0, 0⟩ ⟨.one, n + 1, 0⟩ ⟨.L₂, 0, n⟩ .north
  | north_lt' {n t : ℕ} {a a' : Elementary} (h : t < n)
      (ha : (a, a') = (⟨.one, 0, t + 1⟩, ⟨.R₁, n, 0⟩) ∨ (a, a') = (⟨.L₂, 0, t⟩, ⟨.R₂R₁, n, 0⟩) ∨
        (a, a') = (⟨.R₁, 0, t + 1⟩, ⟨.one, n, 0⟩)) : Two a a' ⟨.R₁, t, n⟩ .north
  | north_le' {n t : ℕ} {a a' : Elementary} (h : 1 ≤ n ∧ n ≤ t)
      (ha : (a, a') = (⟨.R₁, n, 0⟩, ⟨.one, 0, t + 1⟩) ∨ (a, a') = (⟨.one, n, 0⟩, ⟨.R₁, 0, t + 1⟩) ∨
        (a, a') = (⟨.L₂, n, 0⟩, ⟨.R₂R₁, 0, t⟩)) : Two a a' ⟨.R₁, t, n⟩ .north
  | north_zero' (t : ℕ) : Two ⟨.R₁, 0, 0⟩ ⟨.one, 0, t + 1⟩ ⟨.R₁, t, 0⟩ .north
  | first {Y a a' b} : Two a a' b Y → Two (a.mul 1 1) a' (b.mul 1 1) Y
  | second {Y a a' b} : Two a a' b Y → Two a (a'.mul 1 1) (b.mul 1 1) Y

/-- The further actions from `S` with exterior generators (p. 64): `(a, J, b, K, Y)` says that
`b C_K ⊗ Y` appears in `δ¹₂(S, a C_J)`. -/
def exteriorActions : List (Elementary × Finset ℕ × Elementary × Finset ℕ × Corner) :=
  [(⟨.one, 0, 0⟩, {2}, ⟨.R₁, 0, 0⟩, ∅, .west),
    (⟨.one, 0, 0⟩, {1}, ⟨.L₂, 0, 0⟩, ∅, .east),
    (⟨.one, 0, 0⟩, {1, 2}, ⟨.R₁, 0, 0⟩, {2}, .west),
    (⟨.one, 0, 0⟩, {1, 2}, ⟨.L₂, 0, 0⟩, {1}, .east),
    (⟨.one, 1, 0⟩, {2}, ⟨.L₂, 1, 0⟩, ∅, .east),
    (⟨.one, 1, 0⟩, {1, 2}, ⟨.L₂, 1, 0⟩, {2}, .east),
    (⟨.one, 0, 1⟩, {1}, ⟨.R₁, 0, 1⟩, ∅, .west),
    (⟨.one, 0, 1⟩, {1, 2}, ⟨.R₁, 0, 1⟩, {1}, .west),
    (⟨.R₁, 0, 0⟩, {2}, ⟨.R₁, 0, 0⟩, ∅, .north),
    (⟨.R₁, 0, 0⟩, {1, 2}, ⟨.R₁, 0, 0⟩, {2}, .north),
    (⟨.L₂, 0, 0⟩, {1}, ⟨.L₂, 0, 0⟩, ∅, .north),
    (⟨.L₂, 0, 0⟩, {1, 2}, ⟨.L₂, 0, 0⟩, {1}, .north),
    (⟨.R₁, 0, 1⟩, {1}, ⟨.R₁, 0, 1⟩, ∅, .north),
    (⟨.R₁, 0, 1⟩, {1, 2}, ⟨.R₁, 0, 1⟩, {1}, .north),
    (⟨.L₂, 1, 0⟩, {2}, ⟨.L₂, 1, 0⟩, ∅, .north),
    (⟨.L₂, 1, 0⟩, {1, 2}, ⟨.L₂, 1, 0⟩, {2}, .north)]

/-- `b C_K ⊗ Y` appears in `δ¹(X, a₁ C_{J₁}, …, aₗ C_{Jₗ})`: the dashed arrows of the diagram, the
terms above with `C₁` and `C₂` exchanged, and the further actions from `S`, which commute with
`U₁ U₂` (p. 54, p. 64). -/
inductive Action : Corner → List (Elementary × Finset ℕ) → Elementary × Finset ℕ → Corner → Prop
  | west : Action .west [] (⟨.L₁, 0, 0⟩, ∅) .south
  | east : Action .east [] (⟨.R₂, 0, 0⟩, ∅) .south
  | one {X Y a b} (h : One X a b Y) (J : Finset ℕ) :
      Action X [(a, J)] (b, J.image (Equiv.swap 1 2)) Y
  | exterior {Y a b J K} (h : (a, J, b, K, Y) ∈ exteriorActions) (r : ℕ) :
      Action .south [(a.mul r r, J)] (b.mul r r, K) Y
  | two {Y a a' b} (h : Two a a' b Y) {J J' : Finset ℕ} (hJ : Disjoint J J') :
      Action .south [(a, J), (a', J')] (b, (J ∪ J').image (Equiv.swap 1 2)) Y

variable {m k i : ℕ} {S : Finset ℕ}

/-- The points `i` and `i + 1` of a set, numbered `1` and `2` (p. 66). -/
def pairPoints (i : ℕ) (J : Finset ℕ) : Finset ℕ :=
  ({1, 2} : Finset ℕ).filter fun j => i + j - 1 ∈ J

open Classical in
/-- The type of a pure element at the strands `i` and `i + 1`: an elementary element of `B(2)`
(p. 60) and the set of the `j` for which `C_j` divides it (p. 66).  If there are just two strands and
`i = 1`, it is the element itself without its idempotents. -/
noncomputable def typeAt (i : ℕ) (a : PureElement m k S) : Elementary × Finset ℕ :=
  (⟨if Odd (a.weight i) then
      if Odd (a.weight (i + 1)) then
        if countFrom a.left.1 (i + 1) < countFrom a.right.1 (i + 1) then .R₂R₁ else .L₁L₂
      else if countFrom a.left.1 i < countFrom a.right.1 i then .R₁ else .L₁
    else if Odd (a.weight (i + 1)) then
      if countFrom a.left.1 (i + 1) < countFrom a.right.1 (i + 1) then .R₂ else .L₂
    else .one, a.weight i / 2, a.weight (i + 1) / 2⟩, pairPoints i a.gens)

/-- The weight of a corner (p. 56), a vector with the coordinates `±1/4` at `i` and `i + 1`. -/
def cornerWeight (i : ℕ) (q : Corner) (t : ℕ) : ℚ :=
  if t = i then q.grading.1 / 4 else if t = i + 1 then q.grading.2 / 4 else 0

end BorderedKnot.SourceCrossing
