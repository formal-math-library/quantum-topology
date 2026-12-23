/-
Curves near a line have nearly its derivative.
-/
import Canon.Lemmas.Analysis.HolderDbar.Curves
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Canon.Lemmas.BareCurves.NearStandard

/-!
# Curves near a line

A curve in coordinates along the first axis that is near this axis has nearly its derivative, up to
the boundary, and the derivative is Hölder continuous with a small constant.

## Main results

* `HolderDbar.IsHalf.exists_contDiff_eqOn`: smooth maps on a half-plane extend.
* `BareCurves.exists_norm_deriv_sub_le`: the Hölder estimate.
* `BareCurves.exists_norm_fderivWithin_sub_le`: curves near a line have nearly its derivative.
-/

open Complex HolderDbar Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace HolderDbar

/-- Smooth maps on a part of `H` agree with smooth maps of the plane on closed sets. -/
theorem IsHalf.exists_contDiff_eqOn {H : Set ℂ} (hH : IsHalf H) {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {v : ℂ → F} {Q C : Set ℂ} (hQ : IsOpen Q) (hC : IsClosed C)
    (hCQ : C ⊆ Q) (hv : ContDiffOn ℝ ∞ v (H ∩ Q)) :
    ∃ w : ℂ → F, ContDiff ℝ ∞ w ∧ EqOn w v (H ∩ C) := by
  obtain ⟨w, hw, h⟩ := SeeleyExtension.exists_contMDiff_eqOn_of_local (I := 𝓘(ℝ, ℂ))
    (hH.isClosed.inter hC) (f := v) fun x hx => by
      rcases hH with rfl | rfl
      · exact ⟨Q, hQ.mem_nhds (hCQ hx.2), v, by
          rw [univ_inter] at hv
          exact hv.contMDiffOn, fun y _ => rfl⟩
      · obtain ⟨g, O, hO, hxO, hg, hgv⟩ :=
          SeeleyExtension.exists_contDiffOn_extension_halfSpace_nhds imCLM (e := I) (by simp)
            (a := 0) (f := v) (U := Q) (by rwa [inter_comm] at hv) (hQ.mem_nhds (hCQ hx.2))
        exact ⟨O, hO.mem_nhds hxO, g, hg.contMDiffOn, fun y hy => hgv y hy.1 hy.2.1⟩
  exact ⟨w, contMDiff_iff_contDiff.1 hw, h⟩

end HolderDbar

namespace BareCurves

/-- **Curves near a line**: their derivative is near that of the line, and Hölder continuous with a
small constant. -/
theorem exists_norm_deriv_sub_le {r : ℝ} (hr : 0 < r) : ∃ C : ℝ, 0 < C ∧ ∀ {H : Set ℂ}, IsHalf H →
    ∀ {J : Along → Along →L[ℝ] Along} {ε : ℝ}, ε ≤ C⁻¹ → IsNearStandard J ε →
    ∀ {Q S : Set ℂ} {v : ℂ → Along}, IsOpen Q → Q ⊆ ball 0 1 → IsCurveIn J H Q v →
    (∀ z ∈ H ∩ Q, ‖v z - (z, 0)‖ ≤ ε) → (∀ z ∈ S, ball z r ⊆ Q) → ∀ z ∈ H ∩ S,
      ‖fderivWithin ℝ v H z 1 - (1, 0)‖ ≤ C * ε ∧ ∀ y ∈ H ∩ S,
        ‖fderivWithin ℝ v H y 1 - fderivWithin ℝ v H z 1‖ ≤ C * ε * √‖y - z‖ := by
  obtain ⟨C, hC, h⟩ := exists_taylor_of_lipschitz Along
  obtain ⟨ρ, hρ, hρ1, hρr⟩ : ∃ ρ, 0 < ρ ∧ ρ ≤ 1 ∧ ρ < r :=
    ⟨min r 1 / 2, by positivity, by linarith [min_le_right r 1], by
      linarith [min_le_left r 1, lt_min hr one_pos]⟩
  refine ⟨8 * C / ρ ^ 2 + 2, by positivity, ?_⟩
  intro H hH J ε hε hJ Q S v hQ hQ1 hv hvε hS
  have key (z : ℂ) (hz : z ∈ H ∩ S) : ‖fderivWithin ℝ v H z 1 - (1, 0)‖ ≤ C * (ε / ρ) ∧
      ∀ y ∈ H, ‖y - z‖ < ρ / 16 → y ≠ z →
        ‖fderivWithin ℝ v H y 1 - fderivWithin ℝ v H z 1‖ ≤
          5 * (C * (ε / ρ)) * √(‖y - z‖ / ρ) := by
    have hzQ : z ∈ Q := hS z hz.2 (mem_ball_self hr)
    have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hvε z ⟨hz.1, hzQ⟩)
    have hε1 : ε < 1 ∧ ε / ρ ≤ C⁻¹ := by
      rw [← one_div, le_div_iff₀ (by positivity)] at hε
      constructor
      · have : 0 ≤ ε * (8 * C / ρ ^ 2) := by positivity
        linarith
      · rw [← one_div, div_le_div_iff₀ hρ hC]
        have h1 : C / ρ ≤ 8 * C / ρ ^ 2 := by
          rw [div_le_div_iff₀ hρ (by positivity)]
          have : 0 < C * ρ := by positivity
          nlinarith
        have h2 : ε * (C / ρ) ≤ 1 := (mul_le_mul_of_nonneg_left h1 hε0).trans (by linarith)
        rw [mul_div_assoc', div_le_one hρ] at h2
        linarith
    obtain ⟨F, hF, hFv⟩ := hH.exists_contDiff_eqOn hQ isClosed_closedBall
      ((closedBall_subset_ball hρr).trans (hS z hz.2)) hv.contDiffOn
    have hFd {ζ : ℂ} (hζ : ζ ∈ H) (h1 : ‖ζ - z‖ < ρ) :
        fderiv ℝ F ζ = fderivWithin ℝ v H ζ := by
      have h2 : v =ᶠ[𝓝[H] ζ] F := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_iff_norm.2 h1))] with y hy hy1
        exact (hFv ⟨hy, ball_subset_closedBall hy1⟩).symm
      rw [h2.fderivWithin_eq (hFv ⟨hζ, mem_closedBall_iff_norm.2 h1.le⟩).symm,
        (hF.differentiable (by simp) ζ).fderivWithin (hH.uniqueDiffOn ζ hζ)]
    let s : ℂ → ℂ := fun τ => z.re + ρ * τ
    let w : ℂ → Along := fun τ => ρ⁻¹ • F (s τ)
    let τ₁ : ℂ := (z.im / ρ : ℝ) * I
    have hρ' : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
    have hs1 : s τ₁ = z := by
      apply Complex.ext
      · simp [s, τ₁]
      · simp [s, τ₁]
        field_simp
    have hsn (τ : ℂ) : ‖s τ - z‖ = ρ * ‖τ - τ₁‖ := by
      have h1 : s τ - z = ρ * (τ - τ₁) := by
        rw [← hs1]
        simp only [s]
        ring
      rw [h1, norm_mul, norm_real, Real.norm_of_nonneg hρ.le]
    have hsH (τ : ℂ) : (s τ ∈ H ↔ τ ∈ H) ∧ (s τ ∈ frontier H ↔ τ ∈ frontier H) :=
      hH.mem_scale hρ τ
    have hsρ {τ : ℂ} (h1 : ‖τ - τ₁‖ < 1) : ‖s τ - z‖ < ρ := by
      rw [hsn]
      exact mul_lt_of_lt_one_right hρ h1
    have hF1 : ContDiff ℝ 1 F := hF.of_le (by simp)
    have hsc : ContDiff ℝ 1 s := contDiff_const.add (contDiff_const.mul contDiff_id)
    have hw : ContDiff ℝ 1 w := (hF1.comp hsc).const_smul ρ⁻¹
    have hwd (τ : ℂ) : fderiv ℝ w τ = fderiv ℝ F (s τ) := by
      have h1 : HasFDerivAt s (ρ • ContinuousLinearMap.id ℝ ℂ) τ := by
        have h2 := ((hasFDerivAt_id (𝕜 := ℝ) τ).const_smul ρ).const_add (z.re : ℂ)
        simpa [s, Complex.real_smul] using h2
      have h2 := ((hF.differentiable (by simp) (s τ)).hasFDerivAt.comp τ h1).const_smul ρ⁻¹
      rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, inv_smul_smul₀ hρ.ne'] at h2
      exact h2.fderiv
    have hFs {ζ : ℂ} (hζ : ζ ∈ H) (h1 : ‖ζ - τ₁‖ < 1) :
        s ζ ∈ H ∩ Q ∧ F (s ζ) = v (s ζ) ∧ F (s ζ) ∈ ball 0 2 := by
      have h2 := hsρ h1
      have h3 := (hsH ζ).1.2 hζ
      have h4 : s ζ ∈ H ∩ Q := ⟨h3, hS z hz.2 (mem_ball_iff_norm.2 (h2.trans hρr))⟩
      have h5 : F (s ζ) = v (s ζ) := hFv ⟨h3, mem_closedBall_iff_norm.2 h2.le⟩
      refine ⟨h4, h5, ?_⟩
      have h6 := hvε _ h4
      have h7 := mem_ball_zero_iff.1 (hQ1 h4.2)
      have h8 : ‖((s ζ, 0) : Along)‖ = ‖s ζ‖ := by simp [Prod.norm_def]
      rw [mem_ball_zero_iff, h5]
      linarith [norm_le_norm_sub_add (v (s ζ)) (s ζ, 0), hε1.1]
    have hερ : ε ≤ ε / ρ := le_div_self hε0 hρ hρ1
    have h1 := h hH hw (T := fun τ => J (F (s τ))) (z₁ := τ₁) (e := (1, 0))
      (c := ((z.re / ρ : ℝ), 0)) (ε := ε / ρ) hε1.2 (by simp [Prod.norm_def])
      (Prod.ext (star_one ℂ) (star_zero _)) (Prod.ext (conj_ofReal _) (star_zero _))
      (fun ζ hζ h1 => ?_) (fun ζ hζ h1 ζ' hζ' h2 x => ?_) (fun ζ hζ h1 => ?_)
    · have hτ₁ : τ₁ ∈ H := (hsH τ₁).1.1 (hs1.symm ▸ hz.1)
      refine ⟨?_, fun y hy hyz hne => ?_⟩
      · have h2 := (h1 τ₁ hτ₁ (by simp)).1
        rwa [hwd, hs1, hFd hz.1 (by simpa using hρ)] at h2
      · have h2 : s (τ₁ + (y - z) / ρ) = y := by
          have h3 : s (τ₁ + (y - z) / ρ) = s τ₁ + (y - z) := by
            simp only [s]
            field_simp
            ring
          rw [h3, hs1, add_sub_cancel]
        set τ := τ₁ + (y - z) / ρ with hτ
        have h3 : ‖τ - τ₁‖ = ‖y - z‖ / ρ := by
          rw [hτ, add_sub_cancel_left, norm_div, norm_real, Real.norm_of_nonneg hρ.le]
        have h4 : ‖τ - τ₁‖ < 1 / 16 := by
          rw [h3, div_lt_iff₀ hρ]
          linarith
        have hτH : τ ∈ H := (hsH τ).1.1 (h2.symm ▸ hy)
        have h5 : τ ≠ τ₁ := fun h5 => hne (by rw [← h2, h5, hs1])
        have h6 := hH.norm_sub_le_of_taylor hτH h5
          (fun x hx hxτ => (h1 τ hτH (by linarith)).2 x hx (by linarith))
          (fun x hx hxτ => (h1 τ₁ hτ₁ (by simp)).2 x hx (by linarith))
        rwa [hwd, hwd, h2, hs1, hFd hy (by linarith), hFd hz.1 (by simpa using hρ), h3] at h6
    · obtain ⟨h4, h5, h6⟩ := hFs hζ h1
      refine ⟨hJ.sq _ h6, fun x => (hJ.norm_sub_le _ h6 x).trans (by gcongr), ?_, ?_⟩
      · rw [hwd, hFd h4.1 (hsρ h1), h5]
        exact hv.fderivWithin_I _ h4
      · have h7 : ζ • ((1, 0) : Along) + (((z.re / ρ : ℝ) : ℂ), 0) = ρ⁻¹ • (s ζ, 0) := by
          refine Prod.ext ?_ (by simp)
          simp only [s, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one, Complex.real_smul]
          push_cast
          field_simp
          ring
        have h8 : w ζ - (ζ • ((1, 0) : Along) + (((z.re / ρ : ℝ) : ℂ), 0)) =
            ρ⁻¹ • (v (s ζ) - (s ζ, 0)) := by
          rw [h7, smul_sub, ← h5]
        rw [h8, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, div_eq_inv_mul]
        gcongr
        exact hvε _ h4
    · have h3 := hJ.norm_sub_le' _ (hFs hζ h1).2.2 _ (hFs hζ' h2).2.2 x
      have h4 : ‖w ζ - w ζ'‖ = ρ⁻¹ * ‖F (s ζ) - F (s ζ')‖ := by
        rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le]
      have h5 : ‖F (s ζ) - F (s ζ')‖ ≤ ‖w ζ - w ζ'‖ := by
        rw [h4]
        exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_inv₀ hρ).2 hρ1)
      exact h3.trans (by gcongr)
    · have h2 := hFs ((hH.isClosed.frontier_subset) hζ) h1
      have h3 := hv.star_eq _ ⟨(hsH ζ).2.2 hζ, h2.1.2⟩
      simp only [w]
      rw [star_smul, star_trivial, h2.2.1, h3]
  intro z hz
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hvε z ⟨hz.1, hS z hz.2 (mem_ball_self hr)⟩)
  have hCρ : C * (ε / ρ) ≤ (8 * C / ρ ^ 2 + 2) * ε := by
    have h1 : C * (ε / ρ) ≤ 8 * C / ρ ^ 2 * ε := by
      rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff₀ hρ (by positivity)]
      have h2 : C * ε * ρ * ρ ≤ C * ε * ρ * 1 := by gcongr
      have h3 : 0 ≤ C * ε * ρ := by positivity
      linarith
    linarith
  refine ⟨(key z hz).1.trans hCρ, fun y hy => ?_⟩
  rcases eq_or_ne y z with rfl | hne
  · simp
  have hρs : ρ ≤ √ρ := Real.le_sqrt_of_sq_le (by nlinarith)
  rcases lt_or_ge ‖y - z‖ (ρ / 16) with hd | hd
  · refine ((key z hz).2 y hy.1 hd hne).trans ?_
    have h1 : √(‖y - z‖ / ρ) ≤ √‖y - z‖ / ρ := by
      rw [Real.sqrt_div (norm_nonneg _)]
      gcongr
    calc 5 * (C * (ε / ρ)) * √(‖y - z‖ / ρ) ≤ 5 * (C * (ε / ρ)) * (√‖y - z‖ / ρ) := by gcongr
      _ = 5 * C / ρ ^ 2 * (ε * √‖y - z‖) := by field_simp
      _ ≤ (8 * C / ρ ^ 2 + 2) * (ε * √‖y - z‖) := by
          gcongr
          have : 5 * C / ρ ^ 2 ≤ 8 * C / ρ ^ 2 := by gcongr; norm_num
          linarith
      _ = (8 * C / ρ ^ 2 + 2) * ε * √‖y - z‖ := by ring
  · have h1 := norm_sub_le_norm_sub_add_norm_sub (fderivWithin ℝ v H y 1) (1, 0)
      (fderivWithin ℝ v H z 1)
    rw [norm_sub_rev (1, 0)] at h1
    have h2 : 1 ≤ 4 * √‖y - z‖ / ρ := by
      rw [le_div_iff₀ hρ, one_mul]
      have h3 : ρ / 4 ≤ √‖y - z‖ := Real.le_sqrt_of_sq_le (by nlinarith)
      linarith
    calc ‖fderivWithin ℝ v H y 1 - fderivWithin ℝ v H z 1‖ ≤ 2 * (C * (ε / ρ)) := by
          linarith [(key y hy).1, (key z hz).1]
      _ ≤ 2 * (C * (ε / ρ)) * (4 * √‖y - z‖ / ρ) := le_mul_of_one_le_right (by positivity) h2
      _ = 8 * C / ρ ^ 2 * (ε * √‖y - z‖) := by field_simp; ring
      _ ≤ (8 * C / ρ ^ 2 + 2) * (ε * √‖y - z‖) := by gcongr; linarith
      _ = (8 * C / ρ ^ 2 + 2) * ε * √‖y - z‖ := by ring

/-- The derivative of a map in two directions. -/
theorem fderivWithin_apply_eq {v : ℂ → Along} {H : Set ℂ} (z w : ℂ) : fderivWithin ℝ v H z w =
    w.re • fderivWithin ℝ v H z 1 + w.im • fderivWithin ℝ v H z I := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  rw [Complex.real_smul, Complex.real_smul, mul_one, re_add_im]

/-- The derivative of a curve in all directions. -/
theorem norm_fderivWithin_sub_inl_le {H Q : Set ℂ} {J : Along → Along →L[ℝ] Along} {ε δ : ℝ}
    (hJ : IsNearStandard J ε) {v : ℂ → Along} (hv : IsCurveIn J H Q v) {z : ℂ} (hz : z ∈ H ∩ Q)
    (hvz : v z ∈ ball 0 2) (hε : ε ≤ 1) (hδ : ‖fderivWithin ℝ v H z 1 - (1, 0)‖ ≤ δ) :
    ‖fderivWithin ℝ v H z - ContinuousLinearMap.inl ℝ ℂ (Fin 2 → ℂ)‖ ≤ 3 * δ + ε := by
  have he : ‖((1, 0) : Along)‖ = 1 := by simp [Prod.norm_def]
  have hε0 : 0 ≤ ε := by
    have h1 := (norm_nonneg _).trans (hJ.norm_sub_le _ hvz (1, 0))
    rwa [he, mul_one] at h1
  have hδ0 := (norm_nonneg _).trans hδ
  have h1 : ‖fderivWithin ℝ v H z I - I • ((1, 0) : Along)‖ ≤ 2 * δ + ε := by
    set x := fderivWithin ℝ v H z 1 with hx
    have h2 : fderivWithin ℝ v H z I - I • ((1, 0) : Along) = (J (v z) (x - (1, 0)) -
        I • (x - (1, 0))) + I • (x - (1, 0)) + (J (v z) (1, 0) - I • (1, 0)) := by
      rw [hv.fderivWithin_I z hz, map_sub]
      abel
    have h3 := hJ.norm_sub_le _ hvz (x - (1, 0))
    have h4 := hJ.norm_sub_le _ hvz (1, 0)
    have h5 : ε * ‖x - (1, 0)‖ ≤ 1 * δ := mul_le_mul hε hδ (norm_nonneg _) zero_le_one
    rw [he, mul_one] at h4
    rw [h2]
    refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
    rw [norm_smul, norm_I, one_mul]
    linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  have h2 : (fderivWithin ℝ v H z - ContinuousLinearMap.inl ℝ ℂ (Fin 2 → ℂ)) w =
      w.re • (fderivWithin ℝ v H z 1 - (1, 0)) +
        w.im • (fderivWithin ℝ v H z I - I • ((1, 0) : Along)) := by
    have h3 : ContinuousLinearMap.inl ℝ ℂ (Fin 2 → ℂ) w =
        w.re • ((1, 0) : Along) + w.im • I • ((1, 0) : Along) := by
      refine Prod.ext ?_ (by simp)
      simp
    rw [sub_apply, fderivWithin_apply_eq, h3]
    module
  rw [h2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h3 := mul_le_mul (abs_re_le_norm w) hδ (norm_nonneg _) (norm_nonneg _)
  have h4 := mul_le_mul (abs_im_le_norm w) h1 (norm_nonneg _) (norm_nonneg _)
  linarith

/-- **A curve near a line has nearly its derivative.** -/
theorem exists_norm_fderivWithin_sub_le : ∃ C : ℝ, 0 < C ∧ ∀ {H : Set ℂ}, IsHalf H →
    ∀ {J : Along → Along →L[ℝ] Along} {ε : ℝ}, ε ≤ C⁻¹ → IsNearStandard J ε → ∀ {v : ℂ → Along},
    IsCurveIn J H (ball 0 1) v → (∀ z ∈ H ∩ ball 0 1, ‖v z - (z, 0)‖ ≤ ε) →
    ∀ z ∈ H ∩ ball 0 (1 / 2),
      ‖fderivWithin ℝ v H z - ContinuousLinearMap.inl ℝ ℂ (Fin 2 → ℂ)‖ ≤ C * ε := by
  obtain ⟨C, hC, h⟩ := exists_norm_deriv_sub_le (r := 1 / 2) (by norm_num)
  refine ⟨3 * C + 2, by positivity, ?_⟩
  intro H hH J ε hε hJ v hv hvε z hz
  have hz1 : z ∈ H ∩ ball 0 1 := ⟨hz.1, ball_subset_ball (by norm_num) hz.2⟩
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hvε z hz1)
  have hε1 : ε ≤ 1 / 2 := hε.trans (by
    rw [← one_div]
    exact one_div_le_one_div_of_le two_pos (by linarith))
  have hεC : ε ≤ C⁻¹ := hε.trans (inv_anti₀ hC (by linarith))
  have h1 := (h hH hεC hJ isOpen_ball subset_rfl hv hvε (S := ball 0 (1 / 2))
    (fun z hz => ball_subset_ball' (by rw [mem_ball] at hz; linarith)) z hz).1
  have hvz : v z ∈ ball 0 2 := by
    have h2 : ‖((z, 0) : Along)‖ = ‖z‖ := by simp [Prod.norm_def]
    have h3 := mem_ball_zero_iff.1 hz.2
    rw [mem_ball_zero_iff]
    linarith [norm_le_norm_sub_add (v z) (z, 0), hvε z hz1]
  refine (norm_fderivWithin_sub_inl_le hJ hv hz1 hvz (by linarith) h1).trans ?_
  linarith

end BareCurves
