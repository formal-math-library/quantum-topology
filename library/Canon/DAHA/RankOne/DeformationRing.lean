/-
The ring of deformation parameters of the rank-one double affine Hecke algebra.
-/
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The ring of the deformation parameter

The parameter `t` of the algebra of type A₁ varies in `ℂ[t^{±1}]` with `t + t⁻¹` inverted, and
the value `t = 1` is allowed there.

## Main definitions

* `DAHA.RankOne.DeformationRing`: the ring.
* `DAHA.RankOne.parameter`: the unit `t`.
* `DAHA.RankOne.evalOne`: the evaluation at `t = 1`.
* `DAHA.RankOne.OneParameterRing`, `DAHA.RankOne.TwoParameterRing`: the rings `ℂ[q^{±1}, t^{±1}]`
  and `ℂ[q^{±1}, t₁^{±1}, t₂^{±1}]`.
-/

open LaurentPolynomial

noncomputable section

namespace DAHA.RankOne

/-- The element `t + t⁻¹` of `ℂ[t^{±1}]`, the denominator of the symmetrising idempotent
`(T + t⁻¹) / (t + t⁻¹)`. It is inverted in the ring of deformation parameters and takes the value
`2` at `t = 1`.

See more: berest-samuelson-double-affine-hecke p.17
Convention: the denominator t₃ + t₃⁻¹ of the source's idempotent, at t₃ = t, as a Laurent polynomial over ℂ in the variable t. -/
abbrev deformationDenominator : ℂ[T;T⁻¹] :=
  T 1 + T (-1)

/-- The ring of Laurent polynomials `ℂ[t^{±1}]` with `t + t⁻¹` inverted.

See more: berest-samuelson-double-affine-hecke p.17
Convention: the smallest ring over ℂ[t^{±1}] in which the idempotent (T + t⁻¹) / (t + t⁻¹) makes sense. -/
abbrev DeformationRing : Type :=
  Localization.Away deformationDenominator

/-- The parameter `t` as a unit of the ring of deformation parameters.

See more: berest-samuelson-double-affine-hecke p.19 -/
def parameter : DeformationRingˣ :=
  Units.map (algebraMap ℂ[T;T⁻¹] DeformationRing).toMonoidHom (isUnit_T (R := ℂ) 1).unit

theorem coe_parameter : (parameter : DeformationRing) = algebraMap ℂ[T;T⁻¹] _ (T 1) := rfl

theorem coe_parameter_inv :
    ((parameter⁻¹ : DeformationRingˣ) : DeformationRing) = algebraMap ℂ[T;T⁻¹] _ (T (-1)) := by
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [coe_parameter, ← map_mul, ← T_add]
  simp

theorem isUnit_parameter_add_inv :
    IsUnit ((parameter : DeformationRing) + ↑parameter⁻¹) := by
  rw [coe_parameter, coe_parameter_inv, ← map_add]
  exact IsLocalization.Away.algebraMap_isUnit _

/-- The evaluation at `t = 1`, where `t + t⁻¹` takes the invertible value `2`.

See more: berest-samuelson-double-affine-hecke p.17 -/
def evalOne : DeformationRing →+* ℂ :=
  IsLocalization.Away.lift deformationDenominator
    (g := LaurentPolynomial.eval₂ (RingHom.id ℂ) 1)
    (by simp [deformationDenominator, one_add_one_eq_two])

theorem evalOne_parameter : evalOne (parameter : DeformationRing) = 1 := by
  rw [coe_parameter, evalOne, IsLocalization.Away.lift_eq]
  simp

theorem evalOne_algebraMap (c : ℂ) : evalOne (algebraMap ℂ DeformationRing c) = c := by
  rw [IsScalarTower.algebraMap_apply ℂ ℂ[T;T⁻¹] DeformationRing, evalOne,
    IsLocalization.Away.lift_eq]
  simp

/-- At `t = 1` the sum `t + t⁻¹` is invertible. -/
theorem isUnit_one_add_inv_one : IsUnit (((1 : ℂˣ) : ℂ) + ↑(1 : ℂˣ)⁻¹) := by
  simp [one_add_one_eq_two]

/-- Evaluation at `t = 1` sends `t` to the unit `1`. -/
theorem evalOne_parameter_one : evalOne (parameter : DeformationRing) = ((1 : ℂˣ) : ℂ) :=
  evalOne_parameter.trans Units.val_one.symm

/-- Evaluation at `t = 1` fixes the constant units. -/
theorem evalOne_units_map (c : ℂˣ) :
    evalOne (Units.map (algebraMap ℂ DeformationRing : ℂ →* DeformationRing) c : DeformationRing) =
      (c : ℂ) :=
  evalOne_algebraMap c

/-- The ring `ℂ[q^{±1}, t^{±1}]`, as Laurent polynomials in `t` over `ℂ[q^{±1}]`.

See more: berest-samuelson-double-affine-hecke p.7 -/
abbrev OneParameterRing : Type :=
  LaurentPolynomial ℂ[T;T⁻¹]

/-- The ring `ℂ[q^{±1}, t₁^{±1}, t₂^{±1}]` of the three-variable polynomials: the group algebra
of `ℤ × ℤ` over `ℂ[q^{±1}]`, whose element at `(i, j)` is `t₁^i t₂^j`.

See more: berest-samuelson-double-affine-hecke p.8 -/
abbrev TwoParameterRing : Type :=
  AddMonoidAlgebra ℂ[T;T⁻¹] (ℤ × ℤ)

end DAHA.RankOne

end
