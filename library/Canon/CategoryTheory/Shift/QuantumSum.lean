/-
The direct sum of shifted copies of an object attached to a quantum integer.
-/
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Shift.Basic

/-!
# The direct sum `⊕_[a] x`

The quantum integer `[a]` is the Laurent polynomial `q^{a-1} + q^{a-3} + ⋯ + q^{1-a}`.  In a
category with direct sums and a grading shift `x ↦ x{t}`, as are the categories of 1-morphisms
of the categorified quantum `sl₂`, the object `⊕_[a] x` is the direct sum
`x{a-1} ⊕ x{a-3} ⊕ ⋯ ⊕ x{1-a}` of the `a` shifted copies of `x` that the monomials of `[a]`
list.

## Main definitions

* `CategoryTheory.quantumSum a x`: the object `⊕_[a] x`.
-/

namespace CategoryTheory

universe v u

open Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C] [HasShift C ℤ]

/-- The direct sum `⊕_[a] x = x{a-1} ⊕ x{a-3} ⊕ ⋯ ⊕ x{1-a}` attached to the quantum integer
`[a]`, for a natural number `a` and an object `x` of a preadditive category with finite direct
sums and a shift by the integers: the direct sum, over `k = 0, …, a - 1`, of the `a` objects
`x{a - 1 - 2k}`, where `x{t}` is the shift of `x` by the integer `t`.  For `a = 0` the sum has
no summand and is a zero object.

See more: lauda-categorification-quantum-sl2 p.74
See more: lauda-categorification-quantum-sl2 p.74
Convention: stated for an object of any preadditive category with finite direct sums and a shift by the integers, x{t} being the shift of x by t; in the source this category is a category of 1-morphisms of the 2-category, with its grading shift. -/
noncomputable def quantumSum (a : ℕ) (x : C) : C :=
  ⨁ fun k : Fin a => x⟦(a : ℤ) - 1 - 2 * (k : ℤ)⟧

end CategoryTheory
