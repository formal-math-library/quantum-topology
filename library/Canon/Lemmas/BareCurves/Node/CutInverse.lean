/-
Lemmas only: diffeomorphisms of the plane near the identity, cut off.
-/
import Canon.Lemmas.Analysis.HalfPlaneInverse
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Maps near the identity, cut off

## Main result

* `BareCurves.exists_cut_inverse`: a map of a disc, or half disc, that is near the identity agrees
  on a smaller disc with a diffeomorphism that is the identity near the circle.
-/

open Filter Function Metric Set Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- A map of a disc, or half disc, that is near the identity with its derivative agrees on a smaller
disc with **a diffeomorphism that is the identity near the circle**. -/
theorem exists_cut_inverse {H : Set ℂ} (hH : H = univ ∨ H = {z | 0 ≤ z.im}) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ f : ℂ → ℂ, ContDiffOn ℝ ∞ f (H ∩ ball 0 (127 / 64)) →
      (∀ a ∈ frontier H, ‖a‖ < 127 / 64 → f a ∈ frontier H) →
      (∀ a ∈ H, ‖a‖ ≤ 63 / 32 → ‖f a - a‖ ≤ η ∧
        ‖fderivWithin ℝ f (H ∩ ball 0 2) a - ContinuousLinearMap.id ℝ ℂ‖ ≤ η) →
      ∃ F g : ℂ → ℂ, ContDiffOn ℝ ∞ F H ∧ ContDiffOn ℝ ∞ g H ∧ BijOn F H H ∧ InvOn g F H H ∧
        (∀ a ∈ H, 63 / 32 ≤ ‖a‖ → F a = a) ∧ (∀ b ∈ H, ‖b‖ < 15 / 8 → f (g b) = b) ∧
        ∀ b ∈ H, ‖g b - b‖ ≤ δ ∧ ‖fderivWithin ℝ g H b - ContinuousLinearMap.id ℝ ℂ‖ ≤ δ := by
  have hu : UniqueDiffOn ℝ H := by
    rcases hH with rfl | rfl
    · exact uniqueDiffOn_univ
    · refine uniqueDiffOn_convex (convex_halfSpace_im_ge 0) ?_
      rw [Complex.interior_setOfPred_le_im]
      exact ⟨Complex.I, by simp⟩
  let χ : ContDiffBump (0 : ℂ) := ⟨31 / 16, 63 / 32, by norm_num, by norm_num⟩
  have hχ0 {a : ℂ} (ha : 63 / 32 ≤ ‖a‖) : χ a = 0 := χ.zero_of_le_dist (by simpa using ha)
  have hχ1 {a : ℂ} (ha : ‖a‖ ≤ 31 / 16) : χ a = 1 :=
    χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 ha)
  have hχs : ContDiff ℝ ∞ χ := χ.contDiff
  obtain ⟨C, hC⟩ := (χ.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hχs.continuous_fderiv (by simp))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨min (1 / 64) (min δ 1 / (2 * (C + 1))), by positivity, fun f hf hfr hfa' => ?_⟩
  set η := min (1 / 64) (min δ 1 / (2 * (C + 1))) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : (C + 1) * η ≤ min δ 1 / 2 := by
    have h1 : η ≤ min δ 1 / (2 * (C + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  let F (a : ℂ) : ℂ := a + χ a • (f a - a)
  have hF0 {a : ℂ} (ha : 63 / 32 ≤ ‖a‖) : F a = a := by simp [F, hχ0 ha]
  have hF1 {a : ℂ} (ha : 63 / 32 < ‖a‖) : F =ᶠ[𝓝[H] a] fun a => a :=
    mem_nhdsWithin_of_mem_nhds (mem_of_superset
      ((isOpen_lt continuous_const continuous_norm).mem_nhds ha) fun b hb => hF0 (le_of_lt hb))
  have hfa {a : ℂ} (ha : a ∈ H) (ha2 : ‖a‖ < 127 / 64) : ContDiffWithinAt ℝ ∞ f H a :=
    (contDiffWithinAt_inter (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 ha2))).1
      (hf a ⟨ha, mem_ball_zero_iff.2 ha2⟩)
  have hFs : ContDiffOn ℝ ∞ F H := by
    intro a ha
    by_cases ha2 : ‖a‖ < 127 / 64
    · exact contDiffWithinAt_id.add
        (hχs.contDiffWithinAt.smul ((hfa ha ha2).sub contDiffWithinAt_id))
    · have h1 : 63 / 32 < ‖a‖ := lt_of_lt_of_le (by norm_num) (not_lt.1 ha2)
      exact contDiffWithinAt_id.congr_of_eventuallyEq (hF1 h1) (hF0 h1.le)
  have hFd : ∀ a ∈ H, ‖fderivWithin ℝ F H a - ContinuousLinearMap.id ℝ ℂ‖ ≤ (C + 1) * η := by
    intro a ha
    rcases le_or_gt ‖a‖ (63 / 32) with ha1 | ha1
    · have ha2 : ‖a‖ < 127 / 64 := ha1.trans_lt (by norm_num)
      obtain ⟨h1, h2⟩ := hfa' a ha ha1
      have h3 : HasFDerivWithinAt f (fderivWithin ℝ f (H ∩ ball 0 2) a) H a := by
        rw [fderivWithin_inter
          (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (ha2.trans (by norm_num))))]
        exact ((hfa ha ha2).differentiableWithinAt (by simp)).hasFDerivWithinAt
      have h4 := (hasFDerivWithinAt_id a H).add
        (((hχs.differentiable (by simp) a).hasFDerivAt.hasFDerivWithinAt (s := H)).smul
          (h3.sub (hasFDerivWithinAt_id a H)))
      have h5 : fderivWithin ℝ F H a - ContinuousLinearMap.id ℝ ℂ =
          χ a • (fderivWithin ℝ f (H ∩ ball 0 2) a - ContinuousLinearMap.id ℝ ℂ) +
            (fderiv ℝ χ a).smulRight (f a - a) :=
        sub_eq_iff_eq_add'.2 (h4.fderivWithin (hu a ha))
      rw [h5, add_mul, add_comm (C * η)]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
        exact mul_le_mul χ.le_one h2 (norm_nonneg _) zero_le_one
      · rw [ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul (hC a) h1 (norm_nonneg _) hC0
    · rw [(hF1 ha1).fderivWithin_eq (hF0 ha1.le), fderivWithin_fun_id (hu a ha), sub_self,
        norm_zero]
      positivity
  have hFa : ∀ a ∈ H, ‖F a - a‖ ≤ η := by
    intro a ha
    rcases le_or_gt ‖a‖ (63 / 32) with ha1 | ha1
    · have h1 : F a - a = χ a • (f a - a) := by simp [F]
      rw [h1, norm_smul, Real.norm_of_nonneg χ.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans (hfa' a ha ha1).1
    · rw [hF0 ha1.le, sub_self, norm_zero]
      exact hη0.le
  have hFr : MapsTo F (frontier H) (frontier H) := by
    rcases hH with rfl | rfl
    · simp
    · have h1 : frontier {z : ℂ | 0 ≤ z.im} = {z | z.im = 0} := Complex.frontier_setOfPred_le_im 0
      rw [h1] at hfr ⊢
      intro a ha
      by_cases ha2 : ‖a‖ < 127 / 64
      · have h2 : (f a).im = 0 := hfr a ha ha2
        have h3 : a.im = 0 := ha
        simp [F, h2, h3]
      · rwa [hF0 (lt_of_lt_of_le (by norm_num) (not_lt.1 ha2)).le]
  obtain ⟨g, hg, hb, hi⟩ := exists_inverse_of_near_id hH hFs (fun a ha => (hFd a ha).trans
    (hη1.trans (by linarith [min_le_right δ 1]))) hFr
  have hgH : MapsTo g H H := fun b hb' => by
    obtain ⟨a, ha, rfl⟩ := hb.surjOn hb'
    rwa [hi.1 ha]
  have hgb : ∀ b ∈ H, ‖g b - b‖ ≤ η := by
    intro b hb'
    have h1 := hFa (g b) (hgH hb')
    rwa [hi.2 hb', norm_sub_rev] at h1
  refine ⟨F, g, hFs, hg, hb, hi, fun a _ ha => hF0 ha, fun b hbH hb => ?_, fun b hb => ⟨?_, ?_⟩⟩
  · have h1 : ‖g b‖ ≤ 31 / 16 := by
      have h2 := norm_le_norm_add_norm_sub' (g b) b
      have h3 := hgb b hbH
      have h4 : η ≤ 1 / 64 := min_le_left _ _
      linarith
    have h2 := hi.2 hbH
    simpa [F, hχ1 h1] using h2
  · refine (hgb b hb).trans ?_
    nlinarith [min_le_left δ 1]
  · have h1 := hg b hb
    have h2 := ((hFs (g b) (hgH hb)).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp b
      ((hg b hb).differentiableWithinAt (by simp)).hasFDerivWithinAt hgH
    have h3 := (hu b hb).eq (h2.congr (fun b hb => (hi.2 hb).symm) (hi.2 hb).symm)
      (hasFDerivWithinAt_id b H)
    have h4 := hFd (g b) (hgH hb)
    set A := fderivWithin ℝ F H (g b)
    set B := fderivWithin ℝ g H b
    have h5 : B - ContinuousLinearMap.id ℝ ℂ = -(A - ContinuousLinearMap.id ℝ ℂ).comp B := by
      rw [ContinuousLinearMap.sub_comp, h3, ContinuousLinearMap.id_comp, neg_sub]
    have h6 : ‖B - ContinuousLinearMap.id ℝ ℂ‖ ≤ min δ 1 / 2 * ‖B‖ := by
      rw [h5, norm_neg]
      exact ((A - ContinuousLinearMap.id ℝ ℂ).opNorm_comp_le B).trans
        (mul_le_mul_of_nonneg_right (h4.trans hη1) (norm_nonneg _))
    have h7 : ‖B‖ ≤ 1 + ‖B - ContinuousLinearMap.id ℝ ℂ‖ := by
      have h8 := norm_le_norm_add_norm_sub' B (ContinuousLinearMap.id ℝ ℂ)
      have h9 := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := ℂ)
      linarith
    nlinarith [min_le_left δ 1, min_le_right δ 1, norm_nonneg (B - ContinuousLinearMap.id ℝ ℂ),
      lt_min hδ one_pos]

end BareCurves
