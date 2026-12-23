import Mathlib.Analysis.Complex.Basic

/-!
# The circle group

The complex numbers of absolute value `1` with the group structure that multiplication of
complex numbers gives them. `Sanity.lean` identifies this group with Mathlib's `Circle`.
-/

/-- The set of complex numbers of absolute value `1`. -/
def Complex.unitCircleSet : Set ℂ :=
  {z | ‖z‖ = 1}

/-- The circle group `U1` (also written `U(1)` or `𝕋`): the group whose elements are the complex
numbers `z` with `|z| = 1`, whose product is the product of complex numbers, whose unit is `1`
and in which the inverse of `z` is the complex number `z⁻¹`.
See more: clay-harmonic-analysis-trace-formula p.285 -/
@[instance_reducible] noncomputable def Complex.circleGroup : Group Complex.unitCircleSet where
  mul a b := ⟨a.1 * b.1, (norm_mul a.1 b.1).trans (by rw [a.2, b.2, mul_one])⟩
  one := ⟨1, norm_one⟩
  inv a := ⟨a.1⁻¹, (norm_inv a.1).trans (by rw [a.2, inv_one])⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)
  inv_mul_cancel a := Subtype.ext (inv_mul_cancel₀ (norm_ne_zero_iff.mp (a.2 ▸ one_ne_zero)))
