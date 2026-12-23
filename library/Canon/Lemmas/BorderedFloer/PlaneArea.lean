/-
Weighted area swept by a map of a rectangle to the plane.
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Weighted area of a plane map on a rectangle

For a map `F = (X, Y)` of a rectangle to the plane with nonnegative Jacobian and a nonnegative
weight `a` the boundary integral of `a(X) (Y - c) dX`, taken clockwise, is nonnegative: by Green's
formula it is the integral of `a(X)` times the Jacobian.  This shows that some loops bound no
orientation preserving immersed disc or annulus.  The same formula shows that the boundary
integral of a logarithmic derivative vanishes.
-/

open Set MeasureTheory
open scoped Interval

namespace BorderedFloer.PlaneArea

/-- The integrand `a(X) (Y - c) ∂ᵥX` of the boundary integral along the direction `v`. -/
noncomputable def boundaryTerm (F : ℝ × ℝ → ℝ × ℝ) (a : ℝ → ℝ) (c : ℝ) (v z : ℝ × ℝ) : ℝ :=
  a (F z).1 * ((F z).2 - c) * (fderiv ℝ F z v).1

/-- The Jacobian of a map of the plane. -/
noncomputable def jacobian (F : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) : ℝ :=
  (fderiv ℝ F z (1, 0)).1 * (fderiv ℝ F z (0, 1)).2 -
    (fderiv ℝ F z (1, 0)).2 * (fderiv ℝ F z (0, 1)).1

variable {F : ℝ × ℝ → ℝ × ℝ} {a : ℝ → ℝ}

/-- The boundary term is continuously differentiable. -/
theorem contDiff_boundaryTerm (hF : ContDiff ℝ 2 F) (ha : ContDiff ℝ 1 a) (c : ℝ) (v : ℝ × ℝ) :
    ContDiff ℝ 1 (boundaryTerm F a c v) := by
  have h1 : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  exact ((ha.comp h1.fst).mul (h1.snd.sub contDiff_const)).mul
    (((hF.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const).fst)

/-- The derivative of the boundary term of the direction `v` along `w`. -/
theorem fderiv_boundaryTerm (hF : ContDiff ℝ 2 F) (ha : ContDiff ℝ 1 a) (c : ℝ)
    (v w z : ℝ × ℝ) :
    fderiv ℝ (boundaryTerm F a c v) z w =
      a (F z).1 * (fderiv ℝ F z w).2 * (fderiv ℝ F z v).1 +
        deriv a (F z).1 * (fderiv ℝ F z w).1 * ((F z).2 - c) * (fderiv ℝ F z v).1 +
        a (F z).1 * ((F z).2 - c) * (fderiv ℝ (fderiv ℝ F) z w v).1 := by
  have h1 : HasFDerivAt F (fderiv ℝ F z) z := (hF.differentiable (by norm_num) z).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) z) z :=
    (((hF.fderiv_right (m := 1) le_rfl).differentiable (by norm_num)) z).hasFDerivAt
  have hX := h1.fst
  have hY := h1.snd.sub_const c
  have hA := ((ha.differentiable (by norm_num) (F z).1).hasDerivAt).comp_hasFDerivAt z hX
  have hV := (h2.clm_apply (hasFDerivAt_const v z)).fst
  have h : HasFDerivAt (boundaryTerm F a c v) _ z := (hA.mul hY).mul hV
  rw [h.fderiv]
  simp [ContinuousLinearMap.comp_apply, smul_eq_mul]
  ring

/-- Green's formula: the clockwise boundary integral is the weighted area. -/
theorem boundary_integral_eq (hF : ContDiff ℝ 2 F) (ha : ContDiff ℝ 1 a) (c : ℝ) (u₀ u₁ v₀ v₁ : ℝ) :
    (∫ u in u₀..u₁, boundaryTerm F a c (1, 0) (u, v₁)) -
        (∫ u in u₀..u₁, boundaryTerm F a c (1, 0) (u, v₀)) -
      ((∫ v in v₀..v₁, boundaryTerm F a c (0, 1) (u₁, v)) -
        ∫ v in v₀..v₁, boundaryTerm F a c (0, 1) (u₀, v)) =
      ∫ x in u₀..u₁, ∫ y in v₀..v₁, a (F (x, y)).1 * jacobian F (x, y) := by
  let f := fun z => -boundaryTerm F a c (0, 1) z
  let g := boundaryTerm F a c (1, 0)
  have hf : ContDiff ℝ 1 f := (contDiff_boundaryTerm hF ha c _).neg
  have hg : ContDiff ℝ 1 g := contDiff_boundaryTerm hF ha c _
  have key : ∀ z, fderiv ℝ f z (1, 0) + fderiv ℝ g z (0, 1) = a (F z).1 * jacobian F z := fun z => by
    have hs := hF.contDiffAt.isSymmSndFDerivAt (x := z) (by simp) (1, 0) (0, 1)
    rw [show fderiv ℝ f z = -fderiv ℝ (boundaryTerm F a c (0, 1)) z from fderiv_neg]
    simp only [neg_apply, g, fderiv_boundaryTerm hF ha, hs, jacobian]
    ring
  have hi : IntegrableOn (fun z => fderiv ℝ f z (1, 0) + fderiv ℝ g z (0, 1))
      ([[u₀, u₁]] ×ˢ [[v₀, v₁]]) :=
    (((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const).add
      ((hg.continuous_fderiv (by norm_num)).clm_apply
        continuous_const)).continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)
  have h := integral2_divergence_prod_of_hasFDerivAt f g (fderiv ℝ f) (fderiv ℝ g) u₀ v₀ u₁ v₁
    hf.continuous.continuousOn hg.continuous.continuousOn
    (fun x _ => (hf.differentiable (by norm_num) x).hasFDerivAt)
    (fun x _ => (hg.differentiable (by norm_num) x).hasFDerivAt) hi
  simp only [key, f, g, intervalIntegral.integral_neg] at h
  rw [h]
  ring

/-- With a nonnegative Jacobian the clockwise boundary integral is nonnegative. -/
theorem boundary_integral_nonneg (hF : ContDiff ℝ 2 F) (ha : ContDiff ℝ 1 a)
    (ha₀ : ∀ x, 0 ≤ a x) (c : ℝ) {u₀ u₁ v₀ v₁ : ℝ} (hu : u₀ ≤ u₁) (hv : v₀ ≤ v₁)
    (hdet : ∀ z ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, 0 ≤ jacobian F z) :
    0 ≤ (∫ u in u₀..u₁, boundaryTerm F a c (1, 0) (u, v₁)) -
        (∫ u in u₀..u₁, boundaryTerm F a c (1, 0) (u, v₀)) -
      ((∫ v in v₀..v₁, boundaryTerm F a c (0, 1) (u₁, v)) -
        ∫ v in v₀..v₁, boundaryTerm F a c (0, 1) (u₀, v)) := by
  rw [boundary_integral_eq hF ha]
  exact intervalIntegral.integral_nonneg hu fun x hx => intervalIntegral.integral_nonneg hv fun y hy =>
    mul_nonneg (ha₀ _) (hdet _ ⟨hx, hy⟩)

/-- With a nonpositive Jacobian the clockwise boundary integral is nonpositive. -/
theorem boundary_integral_nonpos (hF : ContDiff ℝ 2 F) (ha : ContDiff ℝ 1 a)
    (ha₀ : ∀ x, 0 ≤ a x) (c : ℝ) {u₀ u₁ v₀ v₁ : ℝ} (hu : u₀ ≤ u₁) (hv : v₀ ≤ v₁)
    (hdet : ∀ z ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, jacobian F z ≤ 0) :
    (∫ u in u₀..u₁, boundaryTerm F a c (1, 0) (u, v₁)) -
        (∫ u in u₀..u₁, boundaryTerm F a c (1, 0) (u, v₀)) -
      ((∫ v in v₀..v₁, boundaryTerm F a c (0, 1) (u₁, v)) -
        ∫ v in v₀..v₁, boundaryTerm F a c (0, 1) (u₀, v)) ≤ 0 := by
  rw [boundary_integral_eq hF ha]
  have h : 0 ≤ ∫ x in u₀..u₁, ∫ y in v₀..v₁, -(a (F (x, y)).1 * jacobian F (x, y)) :=
    intervalIntegral.integral_nonneg hu fun x hx => intervalIntegral.integral_nonneg hv fun y hy =>
      neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (ha₀ _) (hdet _ ⟨hx, hy⟩))
  simp only [intervalIntegral.integral_neg] at h
  linarith

/-- The boundary integral of the logarithmic derivative of a map to `ℂ ∖ {0}` vanishes. -/
theorem log_boundary_integral_eq_zero {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ 2 g) {u₀ u₁ v₀ v₁ : ℝ}
    (hu : u₀ ≤ u₁) (hv : v₀ ≤ v₁) (h0 : ∀ z ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, g z ≠ 0) :
    (∫ u in u₀..u₁, fderiv ℝ g (u, v₁) (1, 0) / g (u, v₁)) -
        (∫ u in u₀..u₁, fderiv ℝ g (u, v₀) (1, 0) / g (u, v₀)) -
      ((∫ v in v₀..v₁, fderiv ℝ g (u₁, v) (0, 1) / g (u₁, v)) -
        ∫ v in v₀..v₁, fderiv ℝ g (u₀, v) (0, 1) / g (u₀, v)) = 0 := by
  let f := fun z => -(fderiv ℝ g z (0, 1) / g z)
  let k := fun z => fderiv ℝ g z (1, 0) / g z
  have hD : ∀ v : ℝ × ℝ, ContDiff ℝ 1 fun z => fderiv ℝ g z v := fun v =>
    (hg.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have hq : ∀ v z, g z ≠ 0 → HasFDerivAt (fun y => fderiv ℝ g y v / g y)
      (fderiv ℝ g z v • ((-ContinuousLinearMap.mulLeftRight ℝ ℂ (g z)⁻¹ (g z)⁻¹).comp (fderiv ℝ g z)) +
        (g z)⁻¹ • (fderiv ℝ (fderiv ℝ g) z).flip v) z := fun v z hz => by
    have h1 := (hg.differentiable (by norm_num) z).hasFDerivAt
    have h2 := ((((hg.fderiv_right (m := 1) le_rfl).differentiable
      (by norm_num)) z).hasFDerivAt).clm_apply (hasFDerivAt_const v z)
    simp only [div_eq_mul_inv]
    have h3 := h2.fun_mul ((hasFDerivAt_inv' hz).comp z h1)
    simp only [Function.comp_apply, ContinuousLinearMap.comp_zero, zero_add] at h3
    exact h3
  have hzero : ∀ z, g z ≠ 0 →
      fderiv ℝ f z (1, 0) + fderiv ℝ k z (0, 1) = 0 := fun z hz => by
    have hs := hg.contDiffAt.isSymmSndFDerivAt (x := z) (by simp) (1, 0) (0, 1)
    rw [show f = fun z => -(fderiv ℝ g z (0, 1) / g z) from rfl,
      show k = fun z => fderiv ℝ g z (1, 0) / g z from rfl, (hq _ z hz).fun_neg.fderiv,
      (hq _ z hz).fderiv]
    simp [hs]
    ring
  have hI : [[u₀, u₁]] ×ˢ [[v₀, v₁]] = Icc u₀ u₁ ×ˢ Icc v₀ v₁ := by
    rw [uIcc_of_le hu, uIcc_of_le hv]
  have hc : ∀ v, ContinuousOn (fun z => fderiv ℝ g z v / g z) (Icc u₀ u₁ ×ˢ Icc v₀ v₁) := fun v =>
    (hD v).continuous.continuousOn.div hg.continuous.continuousOn h0
  have hin : ∀ x ∈ Ioo (min u₀ u₁) (max u₀ u₁) ×ˢ Ioo (min v₀ v₁) (max v₀ v₁), g x ≠ 0 := by
    rintro x ⟨h1, h2⟩
    rw [min_eq_left hu, max_eq_right hu] at h1
    rw [min_eq_left hv, max_eq_right hv] at h2
    exact h0 x ⟨Ioo_subset_Icc_self h1, Ioo_subset_Icc_self h2⟩
  have hi : IntegrableOn (fun z => fderiv ℝ f z (1, 0) + fderiv ℝ k z (0, 1))
      ([[u₀, u₁]] ×ˢ [[v₀, v₁]]) := by
    rw [hI]
    refine (integrableOn_zero).congr_fun (fun z hz => (hzero z (h0 z hz)).symm) ?_
    exact measurableSet_Icc.prod measurableSet_Icc
  have h := integral2_divergence_prod_of_hasFDerivAt f k (fderiv ℝ f) (fderiv ℝ k) u₀ v₀ u₁ v₁
    (hI ▸ (hc _).neg) (hI ▸ hc _)
    (fun x hx => (hq _ x (hin x hx)).neg.differentiableAt.hasFDerivAt)
    (fun x hx => (hq _ x (hin x hx)).differentiableAt.hasFDerivAt) hi
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℂ))] at h
  · simp only [intervalIntegral.integral_zero, f, k, intervalIntegral.integral_neg] at h
    linear_combination -h
  · intro x hx
    rw [uIcc_of_le hu] at hx
    simp only
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℂ))]
    · simp
    · intro y hy
      rw [uIcc_of_le hv] at hy
      exact hzero _ (h0 _ ⟨hx, hy⟩)

end BorderedFloer.PlaneArea
