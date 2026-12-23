/-
The second derivative along the axis of functions on the product of the line with the plane.
-/
import Canon.Lemmas.Analysis.LinearEquationLine
import Canon.Lemmas.EmbeddedContact.Flat.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The Hessian along the axis

Let `H` be a function of `(t, z)` in `ℝ × ℂ`.  Its second derivative in `z` at `z = 0` is a
symmetric endomorphism of the plane for each `t`.

## Main definition

* `EmbeddedContact.Flat.hessian H t`: this endomorphism.

## Main results

* `EmbeddedContact.Flat.quadraticPart_eq`: the quadratic part of `H`.
* `EmbeddedContact.Flat.gradient_quadraticPart`: its gradient.
* `EmbeddedContact.Flat.exists_linearFlow`: the linear flow of `i` times the gradient.
-/

open Complex
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Flat

/-- The endomorphism of the plane that is the second derivative of `H (t, ·)` at zero. -/
def hessian (H : ℝ × ℂ → ℝ) (t : ℝ) : ℂ →L[ℝ] ℂ :=
  let D := (fderiv ℝ (fderiv ℝ H) (t, 0)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)
  (D.flip (0, 1)).smulRight 1 + (D.flip (0, I)).smulRight I

variable {H : ℝ × ℂ → ℝ}

theorem inner_hessian (t : ℝ) (v w : ℂ) :
    ⟪hessian H t v, w⟫ = fderiv ℝ (fderiv ℝ H) (t, 0) (0, v) (0, w) := by
  have h1 : ((0 : ℝ), w) = w.re • (0, 1) + w.im • (0, I) := by
    ext <;> simp
  rw [h1, map_add, map_smul, map_smul]
  simp [hessian, Complex.inner]

theorem periodic_hessian {T : ℝ} (hp : ∀ t z, H (t + T, z) = H (t, z)) :
    Function.Periodic (hessian H) T := fun t => by
  have h1 : (fun p => H (p + (T, 0))) = H := funext fun p => by
    have h1 : p + (T, 0) = (p.1 + T, p.2) := Prod.ext rfl (add_zero p.2)
    rw [h1, hp]
  have h2 (p : ℝ × ℂ) : fderiv ℝ H (p + (T, 0)) = fderiv ℝ H p := by
    rw [← fderiv_comp_add_right, h1]
  have h3 : fderiv ℝ (fderiv ℝ H) (t + T, 0) = fderiv ℝ (fderiv ℝ H) (t, 0) := by
    have h4 := fderiv_comp_add_right (𝕜 := ℝ) (f := fderiv ℝ H) (x := (t, (0 : ℂ))) (T, 0)
    rw [funext h2, Prod.mk_add_mk, add_zero] at h4
    exact h4.symm
  simp only [hessian, h3]

variable (hH : ContDiff ℝ ∞ H)
include hH

theorem contDiff_hessian : ContDiff ℝ ∞ (hessian H) := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => fderiv ℝ (fderiv ℝ H) (t, 0) :=
    ((hH.fderiv_right (m := ∞) le_rfl).fderiv_right (m := ∞) le_rfl).comp (by fun_prop)
  have h2 (w : ℂ) : ContDiff ℝ ∞ fun t : ℝ => ((fderiv ℝ (fderiv ℝ H) (t, 0)).comp
      (ContinuousLinearMap.inr ℝ ℝ ℂ)).flip (0, w) :=
    (contDiff_const (c := ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), w))).clm_comp
      (h1.clm_comp contDiff_const)
  exact ((h2 1).smulRight contDiff_const).add ((h2 I).smulRight contDiff_const)

/-- The Hessian is symmetric. -/
theorem inner_hessian_right (t : ℝ) (v w : ℂ) : ⟪v, hessian H t w⟫ = ⟪hessian H t v, w⟫ := by
  rw [real_inner_comm, inner_hessian, inner_hessian]
  exact (hH.contDiffAt.isSymmSndFDerivAt
    (by simpa using WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))).eq _ _

/-- The derivative in the plane. -/
theorem hasFDerivAt_slice (p : ℝ × ℂ) :
    HasFDerivAt (fun w => H (p.1, w)) ((fderiv ℝ H p).comp (.inr ℝ ℝ ℂ)) p.2 :=
  (hH.differentiable (by simp) p).hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)

/-- The quadratic part of a function is given by the Hessian. -/
theorem quadraticPart_eq (p : ℝ × ℂ) : quadraticPart H p = ⟪p.2, hessian H p.1 p.2⟫ / 2 := by
  have h1 : fderiv ℝ (fun w => H (p.1, w)) =
      fun w => (fderiv ℝ H (p.1, w)).comp (.inr ℝ ℝ ℂ) :=
    funext fun w => (hasFDerivAt_slice hH (p.1, w)).fderiv
  have h2 : HasFDerivAt (fun w => fderiv ℝ H (p.1, w))
      ((fderiv ℝ (fderiv ℝ H) (p.1, 0)).comp (.inr ℝ ℝ ℂ)) 0 :=
    ((hH.fderiv_right (m := ∞) le_rfl).differentiable (by simp) _).hasFDerivAt.comp 0
      (hasFDerivAt_prodMk_right p.1 0)
  have h3 := (h2.clm_comp (hasFDerivAt_const (ContinuousLinearMap.inr ℝ ℝ ℂ) 0)).fderiv
  rw [quadraticPart, iteratedFDeriv_two_apply, h1, h3, inner_hessian_right hH, inner_hessian]
  simp

/-- The gradient of the quadratic part. -/
theorem gradient_quadraticPart (t : ℝ) (z : ℂ) :
    gradient (fun w => quadraticPart H (t, w)) z = hessian H t z := by
  have h1 : (fun w => quadraticPart H (t, w)) = fun w => ⟪w, hessian H t w⟫ * 2⁻¹ :=
    funext fun w => (quadraticPart_eq hH (t, w)).trans (div_eq_mul_inv _ _)
  refine HasGradientAt.gradient ?_
  rw [h1]
  refine (((hasFDerivAt_id z).inner ℝ (hessian H t).hasFDerivAt).mul_const 2⁻¹).congr_fderiv
    (ContinuousLinearMap.ext fun v => ?_)
  have h2 : ⟪v, hessian H t z⟫ = ⟪hessian H t z, v⟫ := real_inner_comm _ _
  simp only [smul_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, id, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, h2, inner_hessian_right hH]
  ring

/-- The linear flow of the quadratic part. -/
theorem exists_linearFlow : ∃ Φ : ℝ → ℂ →L[ℝ] ℂ, Φ 0 = ContinuousLinearMap.id ℝ ℂ ∧
    ∀ t v, HasDerivAt (fun s => Φ s v)
      (I * gradient (fun w => quadraticPart H (t, w)) (Φ t v)) t := by
  obtain ⟨Φ, hΦ0, hΦ⟩ := LinearEquationLine.exists_solution
    ((contDiff_hessian hH).continuous.const_smul I)
  refine ⟨Φ, hΦ0, fun t v => ?_⟩
  rw [gradient_quadraticPart hH]
  exact (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp_hasDerivAt t (hΦ t)

end EmbeddedContact.Flat
