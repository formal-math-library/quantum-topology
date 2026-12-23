import Canon.Lemmas.CobordismGeneral.Sites.AxisFunction

/-!
# A profile along an axis with a form across it

A function of the coordinate of index `p` plus a bilinear form which vanishes on the axis, is
negative on the coordinates before `p` and positive on those after it has the axis as a fold as
soon as the third derivative of the function is positive.

## Main results

* `CobordismGeneral.Sites.fderiv_fderiv_axisBilin`: the second derivative.
* `CobordismGeneral.Sites.isAxisFunction_axisBilin`: the fold.
-/

open scoped ContDiff

noncomputable section

namespace CobordismGeneral.Sites

variable {N : ℕ} {p : Fin N} {g : ℝ → ℝ} {A : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) →L[ℝ] ℝ}

/-- The derivative of a function of one coordinate plus a form. -/
theorem hasFDerivAt_axisBilin (hg : Differentiable ℝ g) (x : Fin N → ℝ) :
    HasFDerivAt (fun y ↦ g (y p) + A y y)
      (deriv g (x p) • (ContinuousLinearMap.proj p : (Fin N → ℝ) →L[ℝ] ℝ) + (A x + A.flip x)) x :=
  ((hg (x p)).hasDerivAt.comp_hasFDerivAt x
    (ContinuousLinearMap.proj p : (Fin N → ℝ) →L[ℝ] ℝ).hasFDerivAt).add
      ((A.hasFDerivAt.clm_apply (hasFDerivAt_id x)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp))

/-- **The second derivative.** -/
theorem fderiv_fderiv_axisBilin (hg : ContDiff ℝ 2 g) (x u w : Fin N → ℝ) :
    fderiv ℝ (fderiv ℝ fun y ↦ g (y p) + A y y) x u w =
      deriv (deriv g) (x p) * (u p * w p) + (A u w + A w u) := by
  have h₁ := funext fun y ↦
    (hasFDerivAt_axisBilin (p := p) (A := A) (hg.differentiable (by simp)) y).fderiv
  let π : (Fin N → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj p
  have h₂ : HasFDerivAt (fun y ↦ deriv g (y p) • π + (A y + A.flip y))
      ((deriv (deriv g) (x p) • π).smulRight π + (A + A.flip)) x :=
    ((((hg.differentiable_deriv_two _).hasDerivAt.comp_hasFDerivAt x π.hasFDerivAt)).smul_const π).add
      (A + A.flip).hasFDerivAt
  rw [h₁, h₂.fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.flip_apply,
    _root_.smul_apply, smul_eq_mul, π, ContinuousLinearMap.proj_apply]
  ring

/-- The restriction to the axis is the function. -/
theorem axisRestriction_axisBilin (hl : ∀ v, A (Pi.single p 1) v = 0) :
    axisRestriction (fun y ↦ g (y p) + A y y) p = g :=
  funext fun X ↦ by simp [axisRestriction, single_eq_smul p X, hl]

/-- **The fold.** -/
theorem isAxisFunction_axisBilin (hg : ContDiff ℝ 2 g) (hg₃ : ∀ X, 0 < iteratedDeriv 3 g X)
    (hl : ∀ v, A (Pi.single p 1) v = 0) (hr : ∀ v, A v (Pi.single p 1) = 0)
    (hneg : ∀ v, v ≠ 0 → (∀ i, p ≤ i → v i = 0) → A v v < 0)
    (hpos : ∀ v, v ≠ 0 → (∀ i, i ≤ p → v i = 0) → 0 < A v v) :
    IsAxisFunction (fun y ↦ g (y p) + A y y) p where
  neg x v hv h := by
    rw [fderiv_fderiv_axisBilin hg, h p le_rfl]
    linarith [hneg v hv h]
  pos x v hv h := by
    rw [fderiv_fderiv_axisBilin hg, h p le_rfl]
    linarith [hpos v hv h]
  axis X v hv := by
    rw [(hasFDerivAt_axisBilin (hg.differentiable (by simp)) _).fderiv]
    simp [single_eq_smul p X, hv, hl, hr]
  third X := by rw [axisRestriction_axisBilin hl]; exact hg₃ X

end CobordismGeneral.Sites
