/-
Lines on which a one-dimensional Lie algebra acts by a weight.
-/
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# The line of a weight

The field `k` is a one-dimensional Lie algebra, and for `c` in `k` there is a line on which `x` acts
by the scalar `c x`.

## Main definitions

* `ComplementaryLemmas.WeightLine`
-/

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ComplementaryLemmas

variable {k : Type*} [Field k]

/-- The line on which `x ∈ 𝔤𝔩₁` acts by the scalar `c x`. -/
def WeightLine (_ : k) : Type _ := k

variable (c : k)

noncomputable instance : AddCommGroup (WeightLine c) := inferInstanceAs (AddCommGroup k)
noncomputable instance : Module k (WeightLine c) := inferInstanceAs (Module k k)
instance : FiniteDimensional k (WeightLine c) := inferInstanceAs (FiniteDimensional k k)

noncomputable instance : LieRingModule k (WeightLine c) where
  bracket x v := (c * x) • v
  add_lie x y v := by
    change (c * (x + y)) • v = (c * x) • v + (c * y) • v
    rw [mul_add, add_smul]
  lie_add x v w := smul_add _ _ _
  leibniz_lie x y v := by
    change (c * x) • (c * y) • v = (c * (x * y - y * x)) • v + (c * y) • (c * x) • v
    rw [mul_comm x, sub_self, mul_zero, zero_smul, zero_add, smul_comm]

instance : LieModule k k (WeightLine c) where
  smul_lie t x v := by
    change (c * (t * x)) • v = t • (c * x) • v
    rw [smul_smul, mul_left_comm]
  lie_smul t x v := smul_comm _ _ _

end ComplementaryLemmas
