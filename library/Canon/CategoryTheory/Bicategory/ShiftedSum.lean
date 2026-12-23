/-
The shifted direct sum of a 1-morphism of a bicategory with additive hom categories and shifts.
-/
import Canon.CategoryTheory.Shift.QuantumSum
import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# The shifted direct sum `⊕[n] x` of a 1-morphism

In the categorified quantum `sl₂` the 1-morphisms between two objects form an additive category
with a grading shift `x ↦ x{t}`, and the relations between the generating 1-morphisms are
written with the sums `⊕[n] x = x{n-1} ⊕ x{n-3} ⊕ ⋯ ⊕ x{1-n}`.  This file names that sum for a
1-morphism of any bicategory whose hom categories are preadditive, have finite direct sums and
carry a shift by the integers: it is `CategoryTheory.quantumSum`, the direct sum attached to the
quantum integer `[n]`, formed in the hom category of the 1-morphism.

## Main definitions

* `CategoryTheory.Bicategory.shiftedDirectSum n x`: the 1-morphism `⊕[n] x`.
-/

namespace CategoryTheory.Bicategory

universe w v u

open Limits

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, HasFiniteBiproducts (a ⟶ b)] [∀ a b : B, HasShift (a ⟶ b) ℤ]

/-- The shifted direct sum `⊕[n] x = x{n-1} ⊕ x{n-3} ⊕ ⋯ ⊕ x{1-n}` of a 1-morphism `x : a ⟶ b`
of a bicategory `B`, for a natural number `n`: the direct sum, formed in the category `a ⟶ b` of
1-morphisms from `a` to `b`, of `n` copies of `x`, the copy number `k = 0, …, n - 1` shifted by
`n - 1 - 2k`.  Here every hom category of `B` is preadditive, has finite direct sums and carries
a shift by the integers, `x{t}` being the shift of `x` by `t`; the sum is
`CategoryTheory.quantumSum n x` in the category `a ⟶ b`.

See more: lauda-categorification-quantum-sl2 p.43
See more: lauda-categorification-quantum-sl2 p.43
Convention: for n = 0, outside the source's range n > 0, the sum has no summand and is a zero 1-morphism; stated for a bicategory whose hom categories are preadditive with finite direct sums and a shift by the integers, as are those of the source's 2-category, whose 2-morphisms are the maps of degree zero. -/
noncomputable def shiftedDirectSum (n : ℕ) {a b : B} (x : a ⟶ b) : a ⟶ b :=
  quantumSum n x

end CategoryTheory.Bicategory
