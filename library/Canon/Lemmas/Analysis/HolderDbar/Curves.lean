/-
Solutions of the equation of a holomorphic curve with a Lipschitz structure.
-/
import Canon.Lemmas.Analysis.HolderDbar.Representation
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.Convex

/-!
# Curves for Lipschitz structures

Let `v` solve `∂v/∂y = J(v) ∂v/∂x` on a disc or a half-disc, where `J` is near `i` and has a small
Lipschitz constant, and let `v` be real on the real line.  If `v` is near a linear holomorphic map,
so are its derivatives, and they are Hölder continuous of order one half.
-/

open Bornology Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Real

noncomputable section

namespace HolderDbar

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] [StarAddMonoid F]
  [NormedStarGroup F] [StarModule ℂ F] {H : Set ℂ} {w : ℂ → F} {κ : ℝ} {z₀ : ℂ}

theorem IsHalf.convex (hH : IsHalf H) : Convex ℝ H := by
  rcases hH with rfl | rfl
  · exact convex_univ
  · exact convex_halfSpace_im_ge 0

theorem IsHalf.isClosed (hH : IsHalf H) : IsClosed H := by
  rcases hH with rfl | rfl
  · exact isClosed_univ
  · exact isClosed_le continuous_const continuous_im

theorem IsHalf.zero_mem (hH : IsHalf H) : (0 : ℂ) ∈ H := by
  rcases hH with rfl | rfl
  · exact mem_univ _
  · exact (le_refl (0 : ℝ) :)

theorem IsHalf.uniqueDiffOn (hH : IsHalf H) : UniqueDiffOn ℝ H := by
  refine uniqueDiffOn_convex hH.convex ?_
  rcases hH with rfl | rfl
  · simp
  · rw [interior_setOfPred_le_im]
    exact ⟨I, by simp⟩

omit [CompleteSpace F] [StarAddMonoid F] [NormedStarGroup F] [StarModule ℂ F] in
/-- A map has a derivative if it is linear up to an error of the order `3/2`. -/
theorem hasFDerivWithinAt_of_taylor {v : ℂ → F} {p q : F} {z : ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ y ∈ H, ‖y - z‖ ≤ r → ‖v y - v z - ((y - z).re • p + (y - z).im • q)‖ ≤
      κ * (‖y - z‖ * √‖y - z‖)) :
    HasFDerivWithinAt v (reCLM.smulRight p + imCLM.smulRight q) H z := by
  rw [hasFDerivWithinAt_iff_isLittleO]
  have h1 : (fun y : ℂ => ‖y - z‖ * √‖y - z‖) =o[𝓝[H] z] fun y => ‖y - z‖ * 1 :=
    (Asymptotics.isBigO_refl _ _).mul_isLittleO ((Asymptotics.isLittleO_one_iff ℝ).2
      ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds))
  simp only [mul_one] at h1
  refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound κ ?_)
    (Asymptotics.isLittleO_norm_right.1 h1)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (closedBall_mem_nhds z hr)] with y hy hyr
  rw [Real.norm_of_nonneg (by positivity)]
  exact h y hy (mem_closedBall_iff_norm.1 hyr)

/-- A map with real boundary values has a derivative with a small error at a point of `H` if
`∂w/∂x + i ∂w/∂y` has a zero of order one half there. -/
theorem exists_taylor_of_dbar (hH : IsHalf H) (hw : ContDiff ℝ 1 w)
    (hs : ∀ ζ, 1 ≤ ‖ζ - z₀‖ → w ζ = 0) (hr : ∀ z ∈ frontier H, star (w z) = w z) (hz₀ : z₀ ∈ H)
    (hκ0 : 0 ≤ κ) (hκ : ∀ ζ ∈ H, ‖dbar w ζ‖ ≤ κ * √‖ζ - z₀‖) :
    ∃ p : F, ‖p‖ ≤ κ * (bound (ball 0 1) + bound (ball 0 1)) ∧
      ∀ z ∈ H, ‖w z - w z₀ - (z - z₀) • p‖ ≤ κ * constant * (‖z - z₀‖ * √‖z - z₀‖) := by
  have hsc : HasCompactSupport w := HasCompactSupport.intro (isCompact_closedBall z₀ 1) fun ζ hζ =>
    hs ζ (by rw [mem_closedBall_iff_norm, not_le] at hζ; exact hζ.le)
  have h0 (ζ : ℂ) (hζ : ζ ∉ closedBall z₀ 1) : dbar w ζ = 0 := by
    have h1 : w =ᶠ[𝓝 ζ] 0 := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hζ] with x hx
      rw [mem_compl_iff, mem_closedBall_iff_norm, not_le] at hx
      exact hs x hx.le
    rw [dbar, h1.fderiv_eq]
    simp
  set S : Set ℂ := closedBall z₀ 1 ∪ closedBall (conj z₀) 1 with hS
  have hbd : bound S ≤ bound (ball 0 1) + bound (ball 0 1) := by
    have h1 : volume.real S ≤ volume.real (ball (0 : ℂ) 1) + volume.real (ball (0 : ℂ) 1) := by
      refine (measureReal_union_le _ _).trans (le_of_eq ?_)
      simp only [measureReal_def, Measure.addHaar_closedBall_eq_addHaar_ball,
        Measure.addHaar_ball_center]
    have h2 : 0 ≤ ∫ ζ : ℂ in ball 0 1, (‖ζ‖ * √‖ζ‖)⁻¹ := integral_nonneg fun ζ => by positivity
    simp only [bound]
    linarith
  have hσ := hH.norm_reflect_le hz₀ hκ0 hκ
  have hσS (ζ : ℂ) (hζ : ζ ∉ S) : reflect H (dbar w) ζ = 0 := by
    rw [hS, mem_union, not_or] at hζ
    by_cases h : ζ ∈ H
    · rw [reflect_of_mem h, h0 ζ hζ.1]
    · rw [reflect_of_notMem h, h0 _ fun h => hζ.2 ?_, star_zero]
      rw [mem_closedBall_iff_norm] at h ⊢
      rwa [← norm_conj, map_sub, conj_conj]
  obtain ⟨p, hp, h⟩ := exists_taylor (aestronglyMeasurable_reflect hH
    (continuous_dbar hw).aestronglyMeasurable) hσ hκ0
    (isBounded_closedBall.union isBounded_closedBall)
    (measurableSet_closedBall.union measurableSet_closedBall) hσS
  refine ⟨p, hp.trans (mul_le_mul_of_nonneg_left hbd hκ0), fun z hz => ?_⟩
  have h1 := h z
  rwa [transform_reflect_dbar hH hw hsc hr hz, transform_reflect_dbar hH hw hsc hr hz₀] at h1

/-- A complex structure near `i` becomes `i` by a change of coordinates that fixes the real
vectors. -/
theorem exists_straighten {T : F →L[ℝ] F} (hT : ∀ x, T (T x) = -x)
    (hTi : ∀ x, ‖T x - I • x‖ ≤ 1 / 2 * ‖x‖) :
    ∃ B : F ≃L[ℝ] F, (∀ x, B (T x) = I • B x) ∧ (∀ x, star x = x → B x = x) ∧
      (∀ x, ‖B x‖ ≤ 2 * ‖x‖) ∧ ∀ x, ‖B.symm x‖ ≤ 2 * ‖x‖ := by
  let i : F →L[ℝ] F := I • ContinuousLinearMap.id ℝ F
  let m : F →L[ℝ] F := (1 / 2 : ℝ) •
    i.comp ((starL' ℝ : F ≃L[ℝ] F).toContinuousLinearMap - ContinuousLinearMap.id ℝ F)
  have hi (x : F) : i x = I • x := rfl
  have hm (x : F) : m x = (1 / 2 : ℝ) • I • (star x - x) := rfl
  have hmn (x : F) : ‖m x‖ ≤ ‖x‖ := by
    rw [hm, norm_smul, norm_smul, norm_I, one_mul, Real.norm_of_nonneg (by norm_num)]
    have := norm_sub_le (star x) x
    rw [norm_star] at this
    linarith
  let A : F →L[ℝ] F := -(T - i).comp m
  have hA (x : F) : ‖A x‖ ≤ 1 / 2 * ‖x‖ := by
    have h1 : A x = -(T (m x) - I • m x) := rfl
    rw [h1, norm_neg]
    exact (hTi _).trans (by gcongr; exact hmn x)
  have hA1 : ‖A‖ < 1 := (ContinuousLinearMap.opNorm_le_bound _ (by norm_num) hA).trans_lt
    (by norm_num)
  let D : F ≃L[ℝ] F := ContinuousLinearEquiv.unitsEquiv ℝ F (Units.oneSub A hA1)
  have hD (x : F) : D x = x + (T (m x) - I • m x) := by
    have h1 : D x = x - A x := rfl
    have h2 : A x = -(T (m x) - I • m x) := rfl
    rw [h1, h2, sub_neg_eq_add]
  have hDT (x : F) : D (I • x) = T (D x) := by
    have e (y : F) : I • I • y = -y := by rw [smul_smul, I_mul_I, neg_one_smul]
    have h1 : m (I • x) = x - I • m x := by
      rw [hm, hm, star_smul, Complex.star_def, conj_I, neg_smul, smul_comm I (1 / 2 : ℝ)]
      simp only [smul_sub, smul_neg, e]
      module
    have h2 : I • m (I • x) = I • x + m x := by
      rw [h1, smul_sub, e, sub_neg_eq_add]
    rw [hD, hD, h2, h1, map_add, map_sub, map_sub, hT]
    abel
  refine ⟨D.symm, fun x => ?_, fun x hx => ?_, fun x => ?_, fun x => ?_⟩
  · rw [ContinuousLinearEquiv.symm_apply_eq, hDT, D.apply_symm_apply]
  · rw [ContinuousLinearEquiv.symm_apply_eq, hD, hm, hx]
    simp
  · obtain ⟨y, rfl⟩ := D.surjective x
    rw [D.symm_apply_apply]
    have h1 := norm_sub_norm_le y (A y)
    have h2 : D y = y - A y := rfl
    rw [h2]
    linarith [hA y]
  · have h1 := norm_sub_le x (A x)
    have h2 : D x = x - A x := rfl
    rw [ContinuousLinearEquiv.symm_symm, h2]
    linarith [hA x, norm_nonneg x]

/-- The height of the points of `H` near `z₀`, or of their distance from `z₀` if the boundary is far
away. -/
theorem IsHalf.exists_height (hH : IsHalf H) (hz₀ : z₀ ∈ H) :
    ∃ h : ℝ, (∀ ζ, ‖ζ - z₀‖ < 1 → |ζ.im - h| ≤ 2) ∧
      (h = 0 ∨ ∀ ζ ∈ frontier H, 1 ≤ ‖ζ - z₀‖) := by
  have h1 (ζ : ℂ) : |ζ.im - z₀.im| ≤ ‖ζ - z₀‖ := by
    simpa using abs_im_le_norm (ζ - z₀)
  rcases hH with rfl | rfl
  · exact ⟨z₀.im, fun ζ hζ => (h1 ζ).trans (by linarith), .inr (by simp)⟩
  · have h2 : 0 ≤ z₀.im := hz₀
    by_cases h3 : z₀.im < 1
    · refine ⟨0, fun ζ hζ => ?_, .inl rfl⟩
      have := abs_le.1 ((h1 ζ).trans hζ.le)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · refine ⟨z₀.im, fun ζ hζ => (h1 ζ).trans (by linarith), .inr fun ζ hζ => ?_⟩
      rw [frontier_setOfPred_le_im] at hζ
      have h4 : ζ.im = 0 := hζ
      have := h1 ζ
      rw [h4, zero_sub, abs_neg, abs_of_nonneg h2] at this
      linarith

variable (F) in
/-- **The derivative of a curve at a point**, with its error, if the curve is near a linear map on
the disc of radius one. -/
theorem exists_taylor_of_curve : ∃ C : ℝ, 0 < C ∧ ∀ {H : Set ℂ}, IsHalf H → ∀ {v : ℂ → F},
    ContDiff ℝ 1 v → ∀ {T : ℂ → F →L[ℝ] F} {z₀ : ℂ} {e c : F} {μ : ℝ}, z₀ ∈ H →
    (∀ x, T z₀ (T z₀ x) = -x) → (∀ x, ‖T z₀ x - I • x‖ ≤ 1 / 2 * ‖x‖) →
    (∀ ζ ∈ H, ‖ζ - z₀‖ < 1 → fderiv ℝ v ζ I = T ζ (fderiv ℝ v ζ 1)) →
    (∀ ζ ∈ frontier H, ‖ζ - z₀‖ < 1 → star (v ζ) = v ζ) → star e = e → star c = c →
    (∀ ζ ∈ H, ‖ζ - z₀‖ < 1 → ‖T ζ (fderiv ℝ v ζ 1) - T z₀ (fderiv ℝ v ζ 1)‖ ≤ μ * ‖ζ - z₀‖) →
    (∀ ζ ∈ H, ‖ζ - z₀‖ < 1 → ‖v ζ - (ζ • e + c)‖ ≤ μ) → ‖T z₀ e - I • e‖ ≤ μ →
    ∃ P : F, ‖P - e‖ ≤ C * μ ∧ ∀ z ∈ H, ‖z - z₀‖ ≤ 1 / 2 →
      ‖v z - v z₀ - ((z - z₀).re • P + (z - z₀).im • T z₀ P)‖ ≤
        C * μ * (‖z - z₀‖ * √‖z - z₀‖) := by
  let η : ContDiffBump (0 : ℂ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  obtain ⟨K, hK⟩ := (η.contDiff.continuous_fderiv (n := 1) one_ne_zero
    ).bounded_above_of_compact_support (η.hasCompactSupport.fderiv ℝ)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hb0 := bound_nonneg (ball 0 1)
  have hc0 := constant_nonneg
  refine ⟨(3 + 24 * K) * (4 * bound (ball 0 1) + 2 * constant + 1), by positivity, ?_⟩
  intro H hH v hv T z₀ e c μ hz₀ hT hTi hvT hvr he hc hμ hδ hμe
  obtain ⟨B, hBT, hBr, hB, hB'⟩ := exists_straighten hT hTi
  obtain ⟨h, hh, hh'⟩ := hH.exists_height hz₀
  have hμ0 : 0 ≤ μ := (norm_nonneg _).trans hμe
  let ℓ : ℂ → F := fun ζ => ζ.re • e + (ζ.im - h) • T z₀ e + (h • I • e + c)
  let w : ℂ → F := fun ζ => η (ζ - z₀) • B (v ζ - ℓ ζ)
  have hℓ (ζ : ℂ) : HasFDerivAt ℓ (reCLM.smulRight e + imCLM.smulRight (T z₀ e)) ζ :=
    ((reCLM.hasFDerivAt.smul_const e).add
      ((imCLM.hasFDerivAt.sub_const h).smul_const (T z₀ e))).add_const _
  have hℓc : ContDiff ℝ 1 ℓ := ((reCLM.contDiff.smul contDiff_const).add
    ((imCLM.contDiff.sub contDiff_const).smul contDiff_const)).add contDiff_const
  have hηc : ContDiff ℝ 1 fun ζ => η (ζ - z₀) := η.contDiff.comp (contDiff_id.sub contDiff_const)
  have hd {ζ : ℂ} (hζ : ζ ∈ H) (h1 : ‖ζ - z₀‖ < 1) : ‖v ζ - ℓ ζ‖ ≤ 3 * μ := by
    have h2 : v ζ - ℓ ζ = (v ζ - (ζ • e + c)) - (ζ.im - h) • (T z₀ e - I • e) := by
      have h3 : ζ • e = ζ.re • e + ζ.im • I • e := by
        conv_lhs => rw [← re_add_im ζ]
        rw [add_smul, mul_smul, coe_smul, coe_smul]
      simp only [ℓ, h3]
      module
    rw [h2]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have := mul_le_mul (hh ζ h1) hμe (norm_nonneg _) zero_le_two
    linarith [hδ ζ hζ h1]
  have hwc : ContDiff ℝ 1 w := hηc.smul ((B : F →L[ℝ] F).contDiff.comp (hv.sub hℓc))
  have hηz {ζ : ℂ} (hζ : 1 ≤ ‖ζ - z₀‖) : η (ζ - z₀) = 0 :=
    η.zero_of_le_dist (by
      rw [dist_zero_right]
      exact le_trans (by norm_num) hζ)
  have hws (ζ : ℂ) (hζ : 1 ≤ ‖ζ - z₀‖) : w ζ = 0 := by
    simp only [w]
    rw [hηz hζ, zero_smul]
  have hwr : ∀ z ∈ frontier H, star (w z) = w z := by
    intro z hz
    by_cases h1 : 1 ≤ ‖z - z₀‖
    · rw [hws z h1, star_zero]
    have h2 : h = 0 := hh'.resolve_right fun h2 => h1 (h2 z hz)
    have h3 : z.im = 0 := by
      rcases hH with rfl | rfl
      · simp at hz
      · rw [frontier_setOfPred_le_im] at hz
        exact hz
    have h4 (r : ℝ) (x : F) : star (r • x) = r • star x := (starL' ℝ : F ≃L[ℝ] F).map_smul r x
    have h5 : star (v z - ℓ z) = v z - ℓ z := by
      simp only [ℓ, h2, h3, sub_zero, zero_smul, add_zero, zero_add, star_sub, star_add, h4, he, hc,
        hvr z hz (not_le.1 h1)]
    simp only [w]
    rw [hBr _ h5, h4, h5]
  have hκ : ∀ ζ ∈ H, ‖dbar w ζ‖ ≤ (3 + 24 * K) * μ * √‖ζ - z₀‖ := by
    intro ζ hζ
    by_cases h1 : ‖ζ - z₀‖ < 1
    swap
    · have h2 : w =ᶠ[𝓝 ζ] 0 := by
        have h3 : Continuous fun ζ => ‖ζ - z₀‖ := by fun_prop
        filter_upwards [h3.continuousAt.eventually
          (eventually_gt_nhds (by linarith : 3 / 4 < ‖ζ - z₀‖))] with x hx
        have h4 : η (x - z₀) = 0 := η.zero_of_le_dist (by
          rw [dist_zero_right]
          exact hx.le)
        simp only [w]
        rw [h4, zero_smul]
        rfl
      rw [dbar, h2.fderiv_eq]
      simp only [Pi.zero_def, fderiv_fun_const, Pi.ofNat_apply, _root_.zero_apply, smul_zero,
        add_zero, norm_zero]
      positivity
    set r := ‖ζ - z₀‖ with hr
    have hr0 : 0 ≤ r := norm_nonneg _
    have hrs : r ≤ √r := Real.le_sqrt_of_sq_le (by nlinarith)
    set a := fderiv ℝ η (ζ - z₀) with ha
    have hη' : HasFDerivAt (fun ζ => η (ζ - z₀)) a ζ := by
      have h2 := (η.contDiff.differentiable (n := 1) one_ne_zero (ζ - z₀)).hasFDerivAt.comp ζ
        ((hasFDerivAt_id ζ).sub_const z₀)
      simpa [Function.comp_def] using h2
    have hw' : HasFDerivAt w (η (ζ - z₀) • (B : F →L[ℝ] F).comp (fderiv ℝ v ζ -
        (reCLM.smulRight e + imCLM.smulRight (T z₀ e))) + a.smulRight (B (v ζ - ℓ ζ))) ζ :=
      hη'.fun_smul ((B : F →L[ℝ] F).hasFDerivAt.comp ζ
        ((hv.differentiable one_ne_zero ζ).hasFDerivAt.sub (hℓ ζ)))
    have h2 : dbar w ζ = η (ζ - z₀) • B (T z₀ (T ζ (fderiv ℝ v ζ 1) - T z₀ (fderiv ℝ v ζ 1))) +
        (a 1 • B (v ζ - ℓ ζ) + a I • I • B (v ζ - ℓ ζ)) := by
      have h3 : fderiv ℝ w ζ 1 = η (ζ - z₀) • B (fderiv ℝ v ζ 1 - e) + a 1 • B (v ζ - ℓ ζ) := by
        rw [hw'.fderiv]
        simp
      have h4 : fderiv ℝ w ζ I = η (ζ - z₀) • B (T ζ (fderiv ℝ v ζ 1) - T z₀ e) +
          a I • B (v ζ - ℓ ζ) := by
        rw [hw'.fderiv, ← hvT ζ hζ h1]
        simp
      have h5 (x : F) : I • η (ζ - z₀) • B x = η (ζ - z₀) • B (T z₀ x) := by
        rw [smul_comm, hBT]
      rw [dbar, h3, h4, smul_add, h5, smul_comm I (a I), map_sub (T z₀), map_sub (T z₀), hT, hT]
      simp only [map_sub, map_neg, smul_sub, smul_neg]
      abel
    have h3 : ‖T z₀ (T ζ (fderiv ℝ v ζ 1) - T z₀ (fderiv ℝ v ζ 1))‖ ≤ 3 / 2 * (μ * r) := by
      set x := T ζ (fderiv ℝ v ζ 1) - T z₀ (fderiv ℝ v ζ 1)
      have h4 := norm_le_norm_sub_add (T z₀ x) (I • x)
      rw [norm_smul, norm_I, one_mul] at h4
      linarith [hTi x, hμ ζ hζ h1]
    have h4 : ‖a 1 • B (v ζ - ℓ ζ) + a I • I • B (v ζ - ℓ ζ)‖ ≤ 24 * K * μ * √r := by
      by_cases h5 : r < 1 / 2
      · have h6 : a = 0 := by
          have h7 : (η : ℂ → ℝ) =ᶠ[𝓝 (ζ - z₀)] fun _ => 1 := by
            filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h5)] with x hx
              using η.one_of_mem_closedBall (ball_subset_closedBall hx)
          rw [ha, h7.fderiv_eq, fderiv_fun_const]
          rfl
        rw [h6]
        simp only [_root_.zero_apply, zero_smul, add_zero, norm_zero]
        positivity
      · have h6 : 1 / 2 ≤ √r := Real.le_sqrt_of_sq_le (by linarith)
        have h7 : ‖B (v ζ - ℓ ζ)‖ ≤ 6 * μ := (hB _).trans (by linarith [hd hζ h1])
        have h8 (x : ℂ) (hx : ‖x‖ = 1) : ‖a x‖ ≤ K := by
          simpa [hx] using a.le_of_opNorm_le (hK _) x
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, norm_smul, norm_I, one_mul]
        have h9 := mul_le_mul (h8 1 norm_one) h7 (norm_nonneg _) hK0
        have h10 := mul_le_mul (h8 I norm_I) h7 (norm_nonneg _) hK0
        have h11 : 12 * (K * μ) ≤ 12 * (K * μ) * (2 * √r) :=
          le_mul_of_one_le_right (by positivity) (by linarith)
        linarith
    rw [h2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg η.nonneg]
    have h5 : η (ζ - z₀) * ‖B (T z₀ (T ζ (fderiv ℝ v ζ 1) - T z₀ (fderiv ℝ v ζ 1)))‖ ≤
        1 * (2 * (3 / 2 * (μ * r))) :=
      mul_le_mul η.le_one ((hB _).trans (by linarith)) (norm_nonneg _) zero_le_one
    have h6 : μ * r ≤ μ * √r := mul_le_mul_of_nonneg_left hrs hμ0
    linarith
  obtain ⟨p, hp, hpT⟩ := exists_taylor_of_dbar hH hwc hws hwr hz₀ (by positivity) hκ
  refine ⟨e + B.symm p, ?_, fun z hz hzz => ?_⟩
  · rw [add_sub_cancel_left]
    have h1 : 0 ≤ (3 + 24 * K) * μ * (2 * constant + 1) := by positivity
    linarith [hB' p]
  · have hη1 {z : ℂ} (hz : ‖z - z₀‖ ≤ 1 / 2) : η (z - z₀) = 1 :=
      η.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hz)
    have h1 := hpT z hz
    have h2 : w z - w z₀ - (z - z₀) • p =
        B (v z - v z₀ - ((z - z₀).re • (e + B.symm p) + (z - z₀).im • T z₀ (e + B.symm p))) := by
      have h3 : (z - z₀) • p = B ((z - z₀).re • B.symm p + (z - z₀).im • T z₀ (B.symm p)) := by
        rw [map_add, map_smul, map_smul, hBT, B.apply_symm_apply]
        conv_lhs => rw [← re_add_im (z - z₀)]
        rw [add_smul, mul_smul, coe_smul, coe_smul]
      have h4 : ℓ z - ℓ z₀ = (z - z₀).re • e + (z - z₀).im • T z₀ e := by
        simp only [ℓ, sub_re, sub_im]
        module
      simp only [w]
      rw [hη1 hzz, hη1 (by simp), one_smul, one_smul, h3, ← map_sub, ← map_sub, map_add (T z₀),
        smul_add, smul_add]
      congr 1
      rw [sub_sub_sub_comm, h4]
      abel
    rw [h2] at h1
    have h5 := hB' (B (v z - v z₀ -
      ((z - z₀).re • (e + B.symm p) + (z - z₀).im • T z₀ (e + B.symm p))))
    rw [B.symm_apply_apply] at h5
    refine h5.trans ?_
    have h6 : 0 ≤ (3 + 24 * K) * (4 * bound (ball 0 1) + 1) * μ * (‖z - z₀‖ * √‖z - z₀‖) := by
      positivity
    linarith

theorem IsHalf.mem_scale (hH : IsHalf H) {ρ x : ℝ} (hρ : 0 < ρ) (τ : ℂ) :
    (x + ρ * τ ∈ H ↔ τ ∈ H) ∧ (x + ρ * τ ∈ frontier H ↔ τ ∈ frontier H) := by
  have h1 : ((x : ℂ) + ρ * τ).im = ρ * τ.im := by simp
  rcases hH with rfl | rfl
  · simp
  · rw [frontier_setOfPred_le_im]
    constructor
    · show 0 ≤ ((x : ℂ) + ρ * τ).im ↔ 0 ≤ τ.im
      rw [h1]
      exact mul_nonneg_iff_of_pos_left hρ
    · show ((x : ℂ) + ρ * τ).im = 0 ↔ τ.im = 0
      rw [h1]
      simp [hρ.ne']

variable (F) in
/-- **The derivative of a curve at a point**, with its error, if the curve is near a linear map on
the disc of radius `ρ`. -/
theorem exists_taylor_of_scale : ∃ C : ℝ, 0 < C ∧ ∀ {H : Set ℂ}, IsHalf H → ∀ {v : ℂ → F},
    ContDiff ℝ 1 v → ∀ {T : ℂ → F →L[ℝ] F} {z₀ : ℂ} {e c : F} {μ ρ : ℝ}, 0 < ρ → z₀ ∈ H →
    (∀ x, T z₀ (T z₀ x) = -x) → (∀ x, ‖T z₀ x - I • x‖ ≤ 1 / 2 * ‖x‖) →
    (∀ ζ ∈ H, ‖ζ - z₀‖ < ρ → fderiv ℝ v ζ I = T ζ (fderiv ℝ v ζ 1)) →
    (∀ ζ ∈ frontier H, ‖ζ - z₀‖ < ρ → star (v ζ) = v ζ) → star e = e → star c = c →
    (∀ ζ ∈ H, ‖ζ - z₀‖ < ρ →
      ρ ^ 2 * ‖T ζ (fderiv ℝ v ζ 1) - T z₀ (fderiv ℝ v ζ 1)‖ ≤ μ * ‖ζ - z₀‖) →
    (∀ ζ ∈ H, ‖ζ - z₀‖ < ρ → ‖v ζ - (ζ • e + c)‖ ≤ μ) → ρ * ‖T z₀ e - I • e‖ ≤ μ →
    ρ * ‖fderiv ℝ v z₀ 1 - e‖ ≤ C * μ ∧ ∀ z ∈ H, ‖z - z₀‖ ≤ ρ / 2 →
      ‖v z - v z₀ - ((z - z₀).re • fderiv ℝ v z₀ 1 + (z - z₀).im • T z₀ (fderiv ℝ v z₀ 1))‖ ≤
        C * μ * (‖z - z₀‖ / ρ * √(‖z - z₀‖ / ρ)) := by
  obtain ⟨C, hC, h⟩ := exists_taylor_of_curve F
  refine ⟨C, hC, ?_⟩
  intro H hH v hv T z₀ e c μ ρ hρ hz₀ hT hTi hvT hvr he hc hμ hδ hμe
  let s : ℂ → ℂ := fun τ => z₀.re + ρ * τ
  let τ₀ : ℂ := (z₀.im / ρ : ℝ) * I
  have hρ' : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  have hs0 : s τ₀ = z₀ := by
    apply Complex.ext
    · simp [s, τ₀]
    · simp [s, τ₀]
      field_simp
  have hsub (τ : ℂ) : s τ - z₀ = ρ * (τ - τ₀) := by
    rw [← hs0]
    simp only [s]
    ring
  have hsn (τ : ℂ) : ‖s τ - z₀‖ = ρ * ‖τ - τ₀‖ := by
    rw [hsub, norm_mul, norm_real, Real.norm_of_nonneg hρ.le]
  have hsH (τ : ℂ) : (s τ ∈ H ↔ τ ∈ H) ∧ (s τ ∈ frontier H ↔ τ ∈ frontier H) :=
    hH.mem_scale hρ τ
  have hsc : ContDiff ℝ 1 s := contDiff_const.add (contDiff_const.mul contDiff_id)
  have hd (τ : ℂ) : HasFDerivAt (fun τ => v (s τ)) (ρ • fderiv ℝ v (s τ)) τ := by
    have h1 : HasFDerivAt s (ρ • ContinuousLinearMap.id ℝ ℂ) τ := by
      have h2 := ((hasFDerivAt_id (𝕜 := ℝ) τ).const_smul ρ).const_add (z₀.re : ℂ)
      simpa [s, Complex.real_smul] using h2
    have h2 := (hv.differentiable one_ne_zero (s τ)).hasFDerivAt.comp τ h1
    rwa [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id] at h2
  have hlt {τ : ℂ} (h1 : ‖τ - τ₀‖ < 1) : ‖s τ - z₀‖ < ρ := by
    rw [hsn]
    exact mul_lt_of_lt_one_right hρ h1
  have hstar (r : ℝ) (x : F) : star (r • x) = r • star x := (starL' ℝ : F ≃L[ℝ] F).map_smul r x
  have hv' : ContDiff ℝ 1 fun τ => v (s τ) := hv.comp hsc
  obtain ⟨P, hP, hPT⟩ := h hH hv' (T := fun τ => T (s τ)) (z₀ := τ₀) (e := ρ • e)
    (c := z₀.re • e + c) (μ := μ) ((hsH τ₀).1.1 (hs0.symm ▸ hz₀)) (by rwa [hs0]) (by rwa [hs0])
    (fun τ hτ h1 => by
      rw [(hd τ).fderiv, smul_apply, smul_apply, map_smul, hvT _ ((hsH τ).1.2 hτ) (hlt h1)])
    (fun τ hτ h1 => hvr _ ((hsH τ).2.2 hτ) (hlt h1))
    (by rw [hstar, he]) (by rw [star_add, hstar, he, hc])
    (fun τ hτ h1 => by
      rw [(hd τ).fderiv, smul_apply, map_smul, map_smul, ← smul_sub, norm_smul,
        Real.norm_of_nonneg hρ.le, hs0]
      have h2 := hμ _ ((hsH τ).1.2 hτ) (hlt h1)
      rw [hsn] at h2
      refine le_of_mul_le_mul_left ?_ hρ
      linarith)
    (fun τ hτ h1 => by
      have h2 := hδ _ ((hsH τ).1.2 hτ) (hlt h1)
      have h3 : s τ • e = τ • ρ • e + z₀.re • e := by
        simp only [s]
        rw [add_smul, mul_smul, coe_smul, coe_smul, smul_comm, add_comm]
      rwa [h3, add_assoc] at h2)
    (by
      rw [hs0, map_smul, smul_comm I ρ, ← smul_sub, norm_smul, Real.norm_of_nonneg hρ.le]
      exact hμe)
  have hτ₀ : τ₀ ∈ H := (hsH τ₀).1.1 (hs0.symm ▸ hz₀)
  have hPe : P = ρ • fderiv ℝ v z₀ 1 := by
    have h1 := (hH.uniqueDiffOn τ₀ hτ₀).eq (hasFDerivWithinAt_of_taylor one_half_pos hPT)
      (hd τ₀).hasFDerivWithinAt
    simpa [hs0] using DFunLike.congr_fun h1 1
  subst hPe
  refine ⟨?_, fun z hz hzz => ?_⟩
  · rwa [← smul_sub, norm_smul, Real.norm_of_nonneg hρ.le] at hP
  · have h1 : s (τ₀ + (z - z₀) / ρ) = z := by
      have h2 := hsub (τ₀ + (z - z₀) / ρ)
      rw [add_sub_cancel_left, mul_div_cancel₀ _ hρ'] at h2
      exact sub_left_injective h2
    have h2 : ‖(z - z₀) / ρ‖ = ‖z - z₀‖ / ρ := by
      rw [norm_div, norm_real, Real.norm_of_nonneg hρ.le]
    have h3 := hPT (τ₀ + (z - z₀) / ρ) ((hsH _).1.1 (h1.symm ▸ hz)) (by
      rw [add_sub_cancel_left, h2, div_le_iff₀ hρ]
      linarith)
    rw [h1, hs0, add_sub_cancel_left, h2, map_smul, div_ofReal_re, div_ofReal_im, smul_smul,
      smul_smul, div_mul_cancel₀ _ hρ.ne', div_mul_cancel₀ _ hρ.ne'] at h3
    exact h3

omit [CompleteSpace F] [StarAddMonoid F] [NormedStarGroup F] [StarModule ℂ F] in
/-- A map is Lipschitz where its derivative along the real axis is bounded. -/
theorem IsHalf.norm_image_sub_le (hH : IsHalf H) {v : ℂ → F} (hv : ContDiff ℝ 1 v) {z : ℂ} {ρ N : ℝ}
    (hz : z ∈ H) (hN : ∀ ζ ∈ H, ‖ζ - z‖ < ρ → ‖fderiv ℝ v ζ 1‖ ≤ N ∧ ‖fderiv ℝ v ζ I‖ ≤ 2 * N)
    {ζ : ℂ} (hζ : ζ ∈ H) (h : ‖ζ - z‖ < ρ) : ‖v ζ - v z‖ ≤ 3 * N * ‖ζ - z‖ := by
  refine (hH.convex.inter (convex_ball z ρ)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun x _ => hv.differentiable one_ne_zero x) (fun x hx => ?_)
    ⟨hz, mem_ball_self ((norm_nonneg _).trans_lt h)⟩ ⟨hζ, mem_ball_iff_norm.2 h⟩
  obtain ⟨h1, h2⟩ := hN x hx.1 (mem_ball_iff_norm.1 hx.2)
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith [norm_nonneg (fderiv ℝ v x 1)])
    fun w => ?_
  have h3 : fderiv ℝ v x w = w.re • fderiv ℝ v x 1 + w.im • fderiv ℝ v x I := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    rw [Complex.real_smul, Complex.real_smul, mul_one, re_add_im]
  rw [h3]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h4 := mul_le_mul (abs_re_le_norm w) h1 (norm_nonneg _) (norm_nonneg _)
  have h5 := mul_le_mul (abs_im_le_norm w) h2 (norm_nonneg _) (norm_nonneg _)
  linarith

variable (F) in
/-- **The derivative of a curve near a line**, with its error, for a structure with a small
Lipschitz constant. -/
theorem exists_taylor_of_lipschitz : ∃ C : ℝ, 0 < C ∧ ∀ {H : Set ℂ}, IsHalf H → ∀ {v : ℂ → F},
    ContDiff ℝ 1 v → ∀ {T : ℂ → F →L[ℝ] F} {z₁ : ℂ} {e c : F} {ε : ℝ}, ε ≤ C⁻¹ → ‖e‖ ≤ 1 →
    star e = e → star c = c →
    (∀ ζ ∈ H, ‖ζ - z₁‖ < 1 → (∀ x, T ζ (T ζ x) = -x) ∧ (∀ x, ‖T ζ x - I • x‖ ≤ ε * ‖x‖) ∧
      fderiv ℝ v ζ I = T ζ (fderiv ℝ v ζ 1) ∧ ‖v ζ - (ζ • e + c)‖ ≤ ε) →
    (∀ ζ ∈ H, ‖ζ - z₁‖ < 1 → ∀ ζ' ∈ H, ‖ζ' - z₁‖ < 1 → ∀ x,
      ‖T ζ x - T ζ' x‖ ≤ ε * ‖v ζ - v ζ'‖ * ‖x‖) →
    (∀ ζ ∈ frontier H, ‖ζ - z₁‖ < 1 → star (v ζ) = v ζ) →
    ∀ z₀ ∈ H, ‖z₀ - z₁‖ ≤ 1 / 2 → ‖fderiv ℝ v z₀ 1 - e‖ ≤ C * ε ∧
      ∀ z ∈ H, ‖z - z₀‖ ≤ 1 / 8 → ‖v z - v z₀ -
        ((z - z₀).re • fderiv ℝ v z₀ 1 + (z - z₀).im • T z₀ (fderiv ℝ v z₀ 1))‖ ≤
          C * ε * (‖z - z₀‖ * √‖z - z₀‖) := by
  obtain ⟨C, hC, h⟩ := exists_taylor_of_scale F
  refine ⟨96 * C + 2, by positivity, ?_⟩
  intro H hH v hv T z₁ e c ε hε he1 he hc hT hTL hvr z₀ hz₀ hz₀₁
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hT z₀ hz₀ (by linarith)).2.2.2
  have hε2 : ε ≤ 1 / 2 := hε.trans (by
    rw [← one_div]
    exact one_div_le_one_div_of_le two_pos (by linarith))
  have hεC : 12 * C * ε ≤ 1 / 8 := by
    rw [← one_div, le_div_iff₀ (by positivity)] at hε
    linarith
  have key (z : ℂ) (hz : z ∈ H) (ρ N : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
      (hb : ∀ ζ, ‖ζ - z‖ < ρ → ‖ζ - z₁‖ < 1)
      (hN : ∀ ζ ∈ H, ‖ζ - z‖ < ρ → ‖fderiv ℝ v ζ 1‖ ≤ N) (hρN : ρ * N ≤ 2) :
      ρ * ‖fderiv ℝ v z 1 - e‖ ≤ C * (12 * ε) ∧ ∀ z' ∈ H, ‖z' - z‖ ≤ ρ / 2 →
        ‖v z' - v z - ((z' - z).re • fderiv ℝ v z 1 + (z' - z).im • T z (fderiv ℝ v z 1))‖ ≤
          C * (12 * ε) * (‖z' - z‖ / ρ * √(‖z' - z‖ / ρ)) := by
    have hz1 : ‖z - z₁‖ < 1 := hb z (by simpa using hρ)
    have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN z hz (by simpa using hρ))
    have hI (ζ : ℂ) (hζ : ζ ∈ H) (h1 : ‖ζ - z‖ < ρ) : ‖fderiv ℝ v ζ I‖ ≤ 2 * N := by
      obtain ⟨-, h2, h3, -⟩ := hT ζ hζ (hb ζ h1)
      have h4 := norm_le_norm_sub_add (T ζ (fderiv ℝ v ζ 1)) (I • fderiv ℝ v ζ 1)
      rw [norm_smul, norm_I, one_mul] at h4
      rw [h3]
      nlinarith [h2 (fderiv ℝ v ζ 1), hN ζ hζ h1, norm_nonneg (fderiv ℝ v ζ 1)]
    refine h hH hv hρ hz (hT z hz hz1).1 (fun x => ((hT z hz hz1).2.1 x).trans (by gcongr))
      (fun ζ hζ h1 => (hT ζ hζ (hb ζ h1)).2.2.1) (fun ζ hζ h1 => hvr ζ hζ (hb ζ h1)) he hc
      (fun ζ hζ h1 => ?_) (fun ζ hζ h1 => ?_) ?_
    · have h2 := hTL ζ hζ (hb ζ h1) z hz hz1 (fderiv ℝ v ζ 1)
      have h3 := hH.norm_image_sub_le hv hz (fun x hx h => ⟨hN x hx h, hI x hx h⟩) hζ h1
      have h4 : ε * ‖v ζ - v z‖ * ‖fderiv ℝ v ζ 1‖ ≤ ε * (3 * N * ‖ζ - z‖) * N := by
        gcongr
        exact hN ζ hζ h1
      have h5 : (ρ * N) ^ 2 ≤ 4 := by nlinarith [mul_nonneg hρ.le hN0]
      calc ρ ^ 2 * ‖T ζ (fderiv ℝ v ζ 1) - T z (fderiv ℝ v ζ 1)‖
          ≤ ρ ^ 2 * (ε * (3 * N * ‖ζ - z‖) * N) := by gcongr; exact h2.trans h4
        _ = 3 * ε * ‖ζ - z‖ * (ρ * N) ^ 2 := by ring
        _ ≤ 3 * ε * ‖ζ - z‖ * 4 := by gcongr
        _ = 12 * ε * ‖ζ - z‖ := by ring
    · exact (hT ζ hζ (hb ζ h1)).2.2.2.trans (by linarith)
    · have h2 := (hT z hz hz1).2.1 e
      have h3 : ε * ‖e‖ ≤ ε := mul_le_of_le_one_right hε0 he1
      have h4 : ρ * ‖T z e - I • e‖ ≤ 1 * ‖T z e - I • e‖ := by gcongr
      linarith
  have hG : ∀ z ∈ H, ‖z - z₁‖ ≤ 1 → (1 - ‖z - z₁‖) * ‖fderiv ℝ v z 1‖ ≤ 2 := by
    have hcv : Continuous fun z => (1 - ‖z - z₁‖) * ‖fderiv ℝ v z 1‖ :=
      (continuous_const.sub (by fun_prop)).mul
        ((hv.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm
    obtain ⟨z, ⟨hz, hz1⟩, hm⟩ := ((isCompact_closedBall z₁ 1).inter_left hH.isClosed
      ).exists_isMaxOn ⟨z₀, hz₀, mem_closedBall_iff_norm.2 (by linarith)⟩ hcv.continuousOn
    rw [mem_closedBall_iff_norm] at hz1
    refine fun x hx hx1 => (hm ⟨hx, mem_closedBall_iff_norm.2 hx1⟩).trans (not_lt.1 fun hlt => ?_)
    set N := ‖fderiv ℝ v z 1‖ with hN
    set d := 1 - ‖z - z₁‖ with hd
    have hN0 : 0 ≤ N := norm_nonneg _
    have hd0 : 0 ≤ d := by linarith
    have hd1 : d ≤ 1 := by linarith [norm_nonneg (z - z₁)]
    have hN2 : 2 < N := hlt.trans_le (mul_le_of_le_one_left hN0 hd1)
    have hNd : N⁻¹ < d / 2 := by
      rw [inv_lt_iff_one_lt_mul₀ (by linarith)]
      linarith
    have hb (ζ : ℂ) (hζ : ‖ζ - z‖ < N⁻¹) : d / 2 < 1 - ‖ζ - z₁‖ := by
      linarith [norm_sub_le_norm_sub_add_norm_sub ζ z z₁]
    have hbN (ζ : ℂ) (hζ : ζ ∈ H) (h1 : ‖ζ - z‖ < N⁻¹) : ‖fderiv ℝ v ζ 1‖ ≤ 2 * N := by
      have h2 : (1 - ‖ζ - z₁‖) * ‖fderiv ℝ v ζ 1‖ ≤ d * N :=
        hm ⟨hζ, mem_closedBall_iff_norm.2 (by linarith [hb ζ h1])⟩
      have h3 : d / 2 * ‖fderiv ℝ v ζ 1‖ ≤ d * N :=
        (mul_le_mul_of_nonneg_right (hb ζ h1).le (norm_nonneg _)).trans h2
      have h4 : 0 < d := by linarith [inv_pos.2 (by linarith : 0 < N)]
      nlinarith
    obtain ⟨h1, -⟩ := key z hz N⁻¹ (2 * N) (by positivity) (by linarith)
      (fun ζ hζ => by linarith [hb ζ hζ]) hbN (by field_simp; rfl)
    have h2 := norm_le_norm_sub_add (fderiv ℝ v z 1) e
    rw [inv_mul_le_iff₀ (by linarith)] at h1
    nlinarith
  have hb8 (ζ : ℂ) (hζ : ζ ∈ H) (h1 : ‖ζ - z₀‖ < 1 / 4) : ‖fderiv ℝ v ζ 1‖ ≤ 8 := by
    have h2 := norm_sub_le_norm_sub_add_norm_sub ζ z₀ z₁
    have h3 := hG ζ hζ (by linarith)
    have h4 : 1 / 4 * ‖fderiv ℝ v ζ 1‖ ≤ (1 - ‖ζ - z₁‖) * ‖fderiv ℝ v ζ 1‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    linarith
  obtain ⟨h1, h2⟩ := key z₀ hz₀ (1 / 4) 8 (by norm_num) (by norm_num)
    (fun ζ hζ => by linarith [norm_sub_le_norm_sub_add_norm_sub ζ z₀ z₁]) hb8 (by norm_num)
  refine ⟨by linarith [mul_nonneg hC.le hε0], fun z hz hzz => (h2 z hz (by linarith)).trans ?_⟩
  have h3 : √(‖z - z₀‖ / (1 / 4)) = 2 * √‖z - z₀‖ := by
    rw [show ‖z - z₀‖ / (1 / 4) = 2 ^ 2 * ‖z - z₀‖ by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq zero_le_two]
  rw [h3]
  have h4 : 0 ≤ ε * (‖z - z₀‖ * √‖z - z₀‖) := by positivity
  linarith

omit [CompleteSpace F] [StarAddMonoid F] [NormedStarGroup F] [StarModule ℂ F] in
/-- **A derivative is Hölder continuous** if its error is of the order `3/2`. -/
theorem IsHalf.norm_sub_le_of_taylor (hH : IsHalf H) {v : ℂ → F} {p q p' q' : F} {z z' : ℂ}
    (hz : z ∈ H) (hne : z ≠ z')
    (h : ∀ y ∈ H, ‖y - z‖ ≤ 2 * ‖z - z'‖ →
      ‖v y - v z - ((y - z).re • p + (y - z).im • q)‖ ≤ κ * (‖y - z‖ * √‖y - z‖))
    (h' : ∀ y ∈ H, ‖y - z'‖ ≤ 2 * ‖z - z'‖ →
      ‖v y - v z' - ((y - z').re • p' + (y - z').im • q')‖ ≤ κ * (‖y - z'‖ * √‖y - z'‖)) :
    ‖p - p'‖ ≤ 5 * κ * √‖z - z'‖ := by
  set d := ‖z - z'‖ with hd
  have hd0 : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hy : z + d ∈ H := by
    have h1 := (hH.mem_scale one_pos z (x := d)).1.2 hz
    rwa [ofReal_one, one_mul, add_comm] at h1
  have hyz : ‖z + d - z‖ = d := by rw [add_sub_cancel_left, norm_real, Real.norm_of_nonneg hd0.le]
  have hyz' : ‖z + d - z'‖ ≤ 2 * d := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub (z + d) z z'
    linarith
  have h1 := h (z + d) hy (by linarith)
  have h2 := h' (z + d) hy hyz'
  have h3 := h' z hz (by linarith)
  have hκ : 0 ≤ κ := by
    have h4 := (norm_nonneg _).trans h1
    rw [hyz] at h4
    exact nonneg_of_mul_nonneg_left h4 (by positivity)
  have h4 : √‖z + d - z'‖ ≤ 3 / 2 * √d := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hd0.le]
    linarith
  have h5 : κ * (‖z + d - z'‖ * √‖z + d - z'‖) ≤ κ * (2 * d * (3 / 2 * √d)) := by gcongr
  have h6 : d • (p - p') = (v (z + d) - v z' -
      ((z + d - z').re • p' + (z + d - z').im • q')) - (v z - v z' -
        ((z - z').re • p' + (z - z').im • q')) - (v (z + d) - v z -
          ((z + d - z).re • p + (z + d - z).im • q)) := by
    simp only [sub_re, sub_im, add_re, add_im, ofReal_re, ofReal_im]
    module
  have h7 : d * ‖p - p'‖ ≤ d * (5 * κ * √d) := by
    rw [← Real.norm_of_nonneg hd0.le, ← norm_smul, h6, Real.norm_of_nonneg hd0.le]
    refine (norm_sub_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
    rw [hyz] at h1
    linarith
  exact le_of_mul_le_mul_left h7 hd0

end HolderDbar
