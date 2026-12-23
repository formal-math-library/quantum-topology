/-
The Jacobi identity for the entries of a pair of 2 × 2 matrices.
-/
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Jacobi identity for the entries of two matrices

Let `N(0)`, `N(1)` be two 2 × 2 matrices with entries `x a i j` in a commutative ring, and let `B`
be a biadditive map on the ring that is a derivation in its second argument. Write `r₊` and `r₋`
for the two classical r-matrices of `sl₂`. Suppose that on the entries

* `{N(a) ⊗ N(a)} = r₊ (N(a) ⊗ N(a)) - (N(a) ⊗ N(a)) r₊` for each `a`, and
* `{N(0) ⊗ N(1)} = r₊ (N(0) ⊗ N(1)) + (N(0) ⊗ N(1)) r₋`,

the second with the opposite sign when the two matrices change places. Then the cyclic sum of the
Jacobi identity vanishes on every triple of entries, and the two determinants commute with every
entry. The hypotheses `same` and `mixed` are these two equations written out.

With `r₊` in place of `r₋` in the second equation the cyclic sum does not vanish.

## Main results

* `ComplementaryLemmas.HeisenbergDouble.cyclic_sum`: the cyclic sum on entries vanishes.
* `ComplementaryLemmas.HeisenbergDouble.entry_det`: both determinants commute with every entry.
-/

namespace ComplementaryLemmas.HeisenbergDouble

variable {A : Type*} [CommRing A] {B : A →+ A →+ A} {x : Fin 2 → Fin 2 → Fin 2 → A}
  (leib : ∀ f g h, B f (g * h) = g * B f h + h * B f g)
  (same : ∀ a i j k l, B (x a i j) (x a k l) =
    (if i = k then (if j = l then 0 else x a i j * x a k l)
      else (if j = l then -(x a i j * x a k l) else 0)) +
      (if i = 1 ∧ k = 0 then 2 * (x a 0 j * x a 1 l) else 0) -
      (if j = 0 ∧ l = 1 then 2 * (x a i 1 * x a k 0) else 0))
  (mixed : ∀ i j k l, B (x 0 i j) (x 1 k l) =
    (if i = k then (if j = l then x 0 i j * x 1 k l else 0)
      else (if j = l then 0 else -(x 0 i j * x 1 k l))) +
      (if i = 1 ∧ k = 0 then 2 * (x 0 0 j * x 1 1 l) else 0) +
      (if j = 1 ∧ l = 0 then 2 * (x 0 i 0 * x 1 k 1) else 0))
  (mixed' : ∀ i j k l, B (x 1 k l) (x 0 i j) = -B (x 0 i j) (x 1 k l))

include leib same

/-- The cyclic sum vanishes on three entries of one matrix. -/
theorem cyclic_sum_same (a i j k l m n : Fin 2) :
    B (x a i j) (B (x a k l) (x a m n)) + B (x a k l) (B (x a m n) (x a i j)) +
      B (x a m n) (B (x a i j) (x a k l)) = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> fin_cases m <;> fin_cases n <;>
    simp (config := {decide := true}) only [same, leib, map_add, map_sub, map_neg, two_mul,
      map_zero, ↓reduceIte, Fin.isValue, Fin.zero_eta, Fin.mk_one, add_zero, zero_add, sub_zero,
      zero_sub] <;> ring

include mixed mixed'

/-- The cyclic sum vanishes on two entries of the first matrix and one of the second. -/
theorem cyclic_sum_left (i j k l m n : Fin 2) :
    B (x 0 i j) (B (x 0 k l) (x 1 m n)) + B (x 0 k l) (B (x 1 m n) (x 0 i j)) +
      B (x 1 m n) (B (x 0 i j) (x 0 k l)) = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> fin_cases m <;> fin_cases n <;>
    simp (config := {decide := true}) only [same, mixed, mixed', leib, map_add, map_sub, map_neg,
      two_mul, map_zero, ↓reduceIte, Fin.isValue, Fin.zero_eta, Fin.mk_one, neg_zero, add_zero,
      zero_add, sub_zero, zero_sub, neg_neg] <;> ring

/-- The cyclic sum vanishes on two entries of the second matrix and one of the first. -/
theorem cyclic_sum_right (i j k l m n : Fin 2) :
    B (x 1 i j) (B (x 1 k l) (x 0 m n)) + B (x 1 k l) (B (x 0 m n) (x 1 i j)) +
      B (x 0 m n) (B (x 1 i j) (x 1 k l)) = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> fin_cases m <;> fin_cases n <;>
    simp (config := {decide := true}) only [same, mixed, mixed', leib, map_add, map_sub, map_neg,
      two_mul, map_zero, ↓reduceIte, Fin.isValue, Fin.zero_eta, Fin.mk_one, neg_zero, add_zero,
      zero_add, sub_zero, zero_sub, neg_neg] <;> ring

/-- The cyclic sum of the Jacobi identity vanishes on all triples of entries of the two
matrices. -/
theorem cyclic_sum (a i j b k l c m n : Fin 2) :
    B (x a i j) (B (x b k l) (x c m n)) + B (x b k l) (B (x c m n) (x a i j)) +
      B (x c m n) (B (x a i j) (x b k l)) = 0 := by
  have hs := cyclic_sum_same leib same
  have hl := cyclic_sum_left leib same mixed mixed'
  have hr := cyclic_sum_right leib same mixed mixed'
  obtain rfl | rfl := Fin.exists_fin_two.mp ⟨a, rfl⟩ <;>
    obtain rfl | rfl := Fin.exists_fin_two.mp ⟨b, rfl⟩ <;>
    obtain rfl | rfl := Fin.exists_fin_two.mp ⟨c, rfl⟩
  · exact hs 0 i j k l m n
  · exact hl i j k l m n
  · linear_combination hl m n i j k l
  · linear_combination hr k l m n i j
  · linear_combination hl k l m n i j
  · linear_combination hr m n i j k l
  · exact hr i j k l m n
  · exact hs 1 i j k l m n

/-- Both determinants commute with every entry of either matrix. -/
theorem entry_det (a i j b : Fin 2) :
    B (x a i j) (x b 0 0 * x b 1 1 - x b 0 1 * x b 1 0) = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp (config := {decide := true}) only [same, mixed, mixed', leib, map_sub, ↓reduceIte,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, add_zero, zero_add, sub_zero, zero_sub] <;> ring

end ComplementaryLemmas.HeisenbergDouble
