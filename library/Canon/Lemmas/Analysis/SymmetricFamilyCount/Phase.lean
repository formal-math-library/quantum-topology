/-
The phase rotations of an operator with cube minus itself, and the phase fixing retraction.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Phase rotations

For a bounded operator `J` with `J ^ 3 = -J` (a complex structure on a summand, zero on another)
the maps `x ↦ x + sin θ J x + (1 - cos θ) J² x` are the rotations by the phases.  Two functionals
which these rotations turn into one another select one phase near a point.

## Main definitions and results

* `SymmetricFamilyCount.phaseRot J θ`: the rotation by `θ`.
* `SymmetricFamilyCount.phaseAngle p J`: the angle which kills the functional `p`.
* `SymmetricFamilyCount.hasFDerivAt_phaseRot`: the derivative of `x ↦ phaseRot J (θ x) x`.
-/

open Real

namespace SymmetricFamilyCount

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- The rotation by the phase `θ` of the operator `J`. -/
noncomputable def phaseRot (J : D →L[ℝ] D) (θ : ℝ) : D →L[ℝ] D :=
  ContinuousLinearMap.id ℝ D + sin θ • J + (1 - cos θ) • (J ∘L J)

theorem phaseRot_apply (J : D →L[ℝ] D) (θ : ℝ) (x : D) :
    phaseRot J θ x = x + sin θ • J x + (1 - cos θ) • J (J x) := by
  simp [phaseRot]

variable {J : D →L[ℝ] D} (hJ : ∀ x, J (J (J x)) = -J x)

include hJ in
theorem phaseRot_phaseRot (θ φ : ℝ) (x : D) :
    phaseRot J θ (phaseRot J φ x) = phaseRot J (θ + φ) x := by
  simp only [phaseRot_apply, map_add, map_smul, hJ, map_neg, sin_add, cos_add, smul_neg]
  module

include hJ in
theorem apply_phaseRot (θ : ℝ) (x : D) :
    J (phaseRot J θ x) = cos θ • J x + sin θ • J (J x) := by
  simp only [phaseRot_apply, map_add, map_smul, hJ]
  module

/-- The angle by which the rotation makes the functional `p` vanish, where `p ∘ J` is positive. -/
noncomputable def phaseAngle (p : D →L[ℝ] ℝ) (J : D →L[ℝ] D) (x : D) : ℝ :=
  -arctan (p x / p (J x))

variable {p : D →L[ℝ] ℝ} (hp : ∀ x, p (J (J x)) = -p x)

include hp in
theorem functional_phaseRot (θ : ℝ) (x : D) :
    p (phaseRot J θ x) = cos θ * p x + sin θ * p (J x) := by
  simp only [phaseRot_apply, map_add, map_smul, smul_eq_mul, hp]
  ring

include hJ hp in
theorem functional_apply_phaseRot (θ : ℝ) (x : D) :
    p (J (phaseRot J θ x)) = cos θ * p (J x) - sin θ * p x := by
  simp only [apply_phaseRot hJ, map_add, map_smul, smul_eq_mul, hp]
  ring

include hJ hp in
theorem functional_phaseRot_phaseAngle {x : D} (hx : 0 < p (J x)) :
    p (phaseRot J (phaseAngle p J x) x) = 0 ∧ 0 < p (J (phaseRot J (phaseAngle p J x) x)) := by
  rw [functional_phaseRot hp, functional_apply_phaseRot hJ hp, phaseAngle, cos_neg, sin_neg,
    cos_arctan, sin_arctan]
  set r := p x / p (J x) with hr
  have hs : 0 < sqrt (1 + r ^ 2) := by positivity
  have hpx : p x = r * p (J x) := by rw [hr]; field_simp
  constructor
  · rw [hpx]
    field_simp
    ring
  · rw [hpx]
    field_simp
    nlinarith [sq_nonneg r]

include hJ hp in
/-- Only the trivial rotation keeps `p` zero and `p ∘ J` positive. -/
theorem phaseRot_eq_self {θ : ℝ} {x : D} (h0 : p x = 0) (h1 : 0 < p (J x))
    (h0' : p (phaseRot J θ x) = 0) (h1' : 0 < p (J (phaseRot J θ x))) : phaseRot J θ x = x := by
  rw [functional_phaseRot hp, h0, mul_zero, zero_add, mul_eq_zero] at h0'
  rw [functional_apply_phaseRot hJ hp, h0, mul_zero, sub_zero] at h1'
  have hs : sin θ = 0 := h0'.resolve_right h1.ne'
  have hc : cos θ = 1 := by
    have hpos : 0 < cos θ := (mul_pos_iff_of_pos_right h1).1 h1'
    nlinarith [sin_sq_add_cos_sq θ]
  simp [phaseRot_apply, hs, hc]

theorem phaseAngle_eq_zero {x : D} (h0 : p x = 0) : phaseAngle p J x = 0 := by
  simp [phaseAngle, h0]

theorem differentiableAt_phaseAngle {x : D} (hx : p (J x) ≠ 0) :
    DifferentiableAt ℝ (phaseAngle p J) x :=
  ((p.differentiableAt.mul ((p.comp J).differentiableAt.inv hx)).arctan).neg

include hJ in
/-- The derivative of a rotation by a variable angle. -/
theorem hasFDerivAt_phaseRot {θ : D → ℝ} {θ' : D →L[ℝ] ℝ} {x : D} (hθ : HasFDerivAt θ θ' x) :
    HasFDerivAt (fun y => phaseRot J (θ y) y)
      (phaseRot J (θ x) + θ'.smulRight (J (phaseRot J (θ x) x))) x := by
  have h := (((hasFDerivAt_id x).add (hθ.sin.smul (J.hasFDerivAt (x := x)))).add
    ((hθ.cos.const_sub (1 : ℝ)).smul ((J ∘L J).hasFDerivAt (x := x))))
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)).congr_fderiv ?_
  · simp [phaseRot_apply]
  · ext w
    rw [apply_phaseRot hJ]
    simp only [phaseRot_apply, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_id', id_eq,
      ContinuousLinearMap.comp_apply, _root_.neg_apply, smul_eq_mul]
    module

end SymmetricFamilyCount
