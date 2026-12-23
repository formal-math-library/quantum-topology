/-
Curves over a ring continue to maps near a line.
-/
import Canon.Lemmas.Analysis.SmallMaps
import Canon.Lemmas.BareCurves.NearLine

/-!
# Curves over a ring

A curve over a ring that is near the first axis continues to a map of the plane near the first axis,
with small and Hölder continuous derivatives.

## Main results

* `BareCurves.exists_ring_extension`
-/

open Complex HolderDbar Metric Set Topology
open scoped ComplexConjugate ContDiff

noncomputable section

theorem HolderDbar.IsHalf.ofReal_mem {H : Set ℂ} (hH : IsHalf H) (x : ℝ) : (x : ℂ) ∈ H := by
  rcases hH with rfl | rfl
  · exact mem_univ _
  · exact (ofReal_im x).ge

namespace BareCurves

/-- The modulus of continuity of the maps with exponent one half. -/
def rootDist (y z : ℂ) : ℝ :=
  √‖y - z‖

theorem rootDist_nonneg (y z : ℂ) : 0 ≤ rootDist y z :=
  Real.sqrt_nonneg _

theorem le_rootDist {y z : ℂ} (h : ‖y - z‖ ≤ 1) : ‖y - z‖ ≤ rootDist y z :=
  Real.le_sqrt_of_sq_le (by nlinarith [norm_nonneg (y - z)])

/-- **The derivative of a curve near a line** is near that of the line, and Hölder continuous. -/
theorem exists_isSmallOn_fderivWithin : ∃ C : ℝ, 0 < C ∧ ∀ {H : Set ℂ}, IsHalf H →
    ∀ {J : Along → Along →L[ℝ] Along} {ε : ℝ}, ε ≤ C⁻¹ → IsNearStandard J ε →
    ∀ {Q : Set ℂ} {v : ℂ → Along}, IsOpen Q → Q ⊆ ball 0 1 → IsCurveIn J H Q v →
    (∀ z ∈ H ∩ Q, ‖v z - (z, 0)‖ ≤ ε) → ∀ {c : ℂ}, ball c (3 / 64) ⊆ Q →
      IsSmallOn (H ∩ ball c (1 / 64)) rootDist (C * ε)
        (fun z => fderivWithin ℝ v H z - ContinuousLinearMap.inl ℝ ℂ (Fin 2 → ℂ)) ∧
      IsSmallOn (H ∩ ball c (1 / 64)) rootDist (C * ε) fun z => v z - (z, 0) := by
  obtain ⟨C, hC, h⟩ := exists_norm_deriv_sub_le (r := 1 / 32) (by norm_num)
  refine ⟨4 * C + 5, by positivity, ?_⟩
  intro H hH J ε hε hJ Q v hQ hQ1 hv hvε c hc
  have hεC : ε ≤ C⁻¹ := hε.trans (inv_anti₀ hC (by linarith))
  have hcQ : ball c (1 / 64) ⊆ Q := (ball_subset_ball (by norm_num)).trans hc
  have h1 := h hH hεC hJ hQ hQ1 hv hvε (S := ball c (1 / 64)) fun z hz =>
    (ball_subset_ball' (by rw [mem_ball] at hz; linarith)).trans hc
  have hB {y z : ℂ} (hy : y ∈ H ∩ ball c (1 / 64)) (hz : z ∈ H ∩ ball c (1 / 64)) :
      ‖y - z‖ ≤ 1 := by
    rw [← dist_eq_norm]
    linarith [dist_triangle_right y z c, mem_ball.1 hy.2, mem_ball.1 hz.2]
  have hBQ {z : ℂ} (hz : z ∈ H ∩ ball c (1 / 64)) : z ∈ H ∩ Q := ⟨hz.1, hcQ hz.2⟩
  have hε0 {z : ℂ} (hz : z ∈ H ∩ ball c (1 / 64)) : 0 ≤ ε :=
    (norm_nonneg _).trans (hvε z (hBQ hz))
  have hε1 : (4 * C + 5) * ε ≤ 1 := by
    rwa [← one_div, le_div_iff₀' (by linarith)] at hε
  have hv2 {z : ℂ} (hz : z ∈ H ∩ ball c (1 / 64)) : v z ∈ ball 0 2 := by
    have h2 : ‖((z, 0) : Along)‖ = ‖z‖ := by simp [Prod.norm_def]
    have h3 := mem_ball_zero_iff.1 (hQ1 (hBQ hz).2)
    have h4 := mul_nonneg hC.le (hε0 hz)
    rw [mem_ball_zero_iff]
    linarith [norm_le_norm_sub_add (v z) (z, 0), hvε z (hBQ hz), hε0 hz]
  have hn {z : ℂ} (hz : z ∈ H ∩ ball c (1 / 64)) :
      ‖fderivWithin ℝ v H z - ContinuousLinearMap.inl ℝ ℂ (Fin 2 → ℂ)‖ ≤ (3 * C + 1) * ε := by
    have h4 := mul_nonneg hC.le (hε0 hz)
    refine (norm_fderivWithin_sub_inl_le hJ hv (hBQ hz) (hv2 hz) (by linarith [hε0 hz])
      (h1 z hz).1).trans ?_
    linarith
  have hu {z : ℂ} (hz : z ∈ H ∩ ball c (1 / 64)) : HasFDerivWithinAt (fun z => v z - (z, 0))
      (fderivWithin ℝ v H z - ContinuousLinearMap.inl ℝ ℂ (Fin 2 → ℂ)) (H ∩ ball c (1 / 64)) z := by
    have h2 : DifferentiableWithinAt ℝ v H z :=
      ((hv.contDiffOn z (hBQ hz)).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
        (inter_mem_nhdsWithin H (hQ.mem_nhds (hBQ hz).2))
    exact (h2.hasFDerivWithinAt.mono inter_subset_left).sub
      (ContinuousLinearMap.inl ℝ ℂ (Fin 2 → ℂ)).hasFDerivWithinAt
  have hul {y z : ℂ} (hy : y ∈ H ∩ ball c (1 / 64)) (hz : z ∈ H ∩ ball c (1 / 64)) :
      ‖v y - (y, 0) - (v z - (z, 0))‖ ≤ (3 * C + 1) * ε * ‖y - z‖ :=
    (hH.convex.inter (convex_ball _ _)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => hu hz) (fun z hz => hn hz) hz hy
  refine ⟨fun y hy => ⟨(hn hy).trans ?_, fun z hz => ?_⟩, fun y hy => ⟨(hvε y (hBQ hy)).trans ?_,
    fun z hz => (hul hy hz).trans ?_⟩⟩
  · nlinarith [hε0 hy]
  · have h4 := mul_nonneg hC.le (hε0 hy)
    have h5 : ‖v y - v z‖ ≤ 2 * ‖y - z‖ := by
      have h6 : v y - v z = v y - (y, 0) - (v z - (z, 0)) + (y - z, 0) := by
        refine Prod.ext ?_ (by simp)
        simp
        ring
      have h7 : ‖((y - z, 0) : Along)‖ = ‖y - z‖ := by simp [Prod.norm_def]
      rw [h6]
      refine (norm_add_le _ _).trans ((add_le_add_left (hul hy hz) _).trans ?_)
      rw [h7]
      nlinarith [norm_nonneg (y - z), hε0 hy]
    have hJn (b : Along) : ‖J (v z) b‖ ≤ 2 * ‖b‖ := by
      have h6 := hJ.norm_sub_le _ (hv2 hz) b
      have h7 := norm_le_norm_sub_add (J (v z) b) (I • b)
      rw [norm_smul, norm_I, one_mul] at h7
      nlinarith [norm_nonneg b, hε0 hy]
    set p := fderivWithin ℝ v H y 1
    set q := fderivWithin ℝ v H z 1
    have hpq : ‖p - q‖ ≤ C * ε * √‖y - z‖ := (h1 z hz).2 y hy
    have hp : ‖p‖ ≤ 2 := by
      have h6 : ‖((1, 0) : Along)‖ = 1 := by simp [Prod.norm_def]
      have h7 := norm_le_norm_sub_add p (1, 0)
      linarith [(h1 y hy).1, hε0 hy]
    have h6 : ‖fderivWithin ℝ v H y I - fderivWithin ℝ v H z I‖ ≤
        (2 * C + 4) * ε * √‖y - z‖ := by
      have h7 : J (v y) p - J (v z) q = J (v y) p - J (v z) p + J (v z) (p - q) := by
        rw [map_sub]
        abel
      rw [hv.fderivWithin_I y (hBQ hy), hv.fderivWithin_I z (hBQ hz), h7]
      refine (norm_add_le _ _).trans ((add_le_add (hJ.norm_sub_le' _ (hv2 hy) _ (hv2 hz) p)
        (hJn _)).trans ?_)
      have h8 : ε * ‖v y - v z‖ * ‖p‖ ≤ ε * (2 * √‖y - z‖) * 2 := by
        have := hε0 hy
        have := h5.trans (mul_le_mul_of_nonneg_left (le_rootDist (hB hy hz)) zero_le_two)
        unfold rootDist at this
        gcongr
      linarith
    have h7 : ∀ w : ℂ, ‖(fderivWithin ℝ v H y - fderivWithin ℝ v H z) w‖ ≤
        (4 * C + 5) * ε * √‖y - z‖ * ‖w‖ := fun w => by
      have h8 : (fderivWithin ℝ v H y - fderivWithin ℝ v H z) w =
          w.re • (p - q) + w.im • (fderivWithin ℝ v H y I - fderivWithin ℝ v H z I) := by
        rw [sub_apply, fderivWithin_apply_eq, fderivWithin_apply_eq z]
        module
      rw [h8]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h9 := mul_le_mul (abs_re_le_norm w) hpq (norm_nonneg _) (norm_nonneg _)
      have h10 := mul_le_mul (abs_im_le_norm w) h6 (norm_nonneg _) (norm_nonneg _)
      have h11 : 0 ≤ ‖w‖ * ((C + 1) * ε * √‖y - z‖) := by
        have := hε0 hy
        positivity
      linarith
    rw [sub_sub_sub_cancel_right]
    exact ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg (by linarith) (hε0 hy)) (Real.sqrt_nonneg _)) h7
  · nlinarith [hε0 hy]
  · have := hε0 hy
    refine (mul_le_mul_of_nonneg_left (le_rootDist (hB hy hz)) (by positivity)).trans ?_
    have := rootDist_nonneg y z
    gcongr <;> linarith

/-- Smooth maps with compact support are small maps. -/
theorem exists_isSmallOn_of_hasCompactSupport {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {β : ℂ → F} (hβ : ContDiff ℝ 1 β) (hc : HasCompactSupport β) : ∃ K : ℝ, 0 < K ∧
    ∀ {B : Set ℂ}, (∀ y ∈ B, ∀ z ∈ B, ‖y - z‖ ≤ 1) → IsSmallOn B rootDist K β := by
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hβ.continuous
  obtain ⟨L, hL⟩ := hβ.lipschitzWith_of_hasCompactSupport hc (by simp)
  refine ⟨max M 0 + L + 1, by positivity, fun {B} hB y hy => ⟨(hM y).trans ?_, fun z hz => ?_⟩⟩
  · linarith [le_max_left M 0, L.coe_nonneg]
  · refine (hL.norm_sub_le y z).trans ?_
    have h1 := le_rootDist (hB y hy z hz)
    have h2 := rootDist_nonneg y z
    gcongr
    linarith [le_max_right M 0]

/-- A map that is small near each point is small. -/
theorem isSmallOn_of_local {F : Type*} [NormedAddCommGroup F] {S : Set ℂ} {a : ℂ → F} {κ : ℝ}
    (h : ∀ z ∈ S, ‖a z‖ ≤ κ)
    (h' : ∀ z ∈ S, ∀ y ∈ S, ‖z - y‖ < 1 / 64 → ‖a z - a y‖ ≤ κ * rootDist z y) :
    IsSmallOn S rootDist (16 * κ) a := fun z hz => by
  have hκ := (norm_nonneg _).trans (h z hz)
  refine ⟨(h z hz).trans (by linarith), fun y hy => ?_⟩
  rcases lt_or_ge ‖z - y‖ (1 / 64) with h1 | h1
  · refine (h' z hz y hy h1).trans ?_
    have := rootDist_nonneg z y
    gcongr
    linarith
  · have h2 : 1 / 8 ≤ rootDist z y := Real.le_sqrt_of_sq_le (by linarith)
    refine (norm_sub_le _ _).trans ((add_le_add (h z hz) (h y hy)).trans ?_)
    nlinarith

theorem nonneg_of_ring {H : Set ℂ} (hH : IsHalf H) {v : ℂ → Along} {ε : ℝ}
    (h : ∀ z ∈ H ∩ {z | 1 / 4 < ‖z‖ ∧ ‖z‖ < 1}, ‖v z - (z, 0)‖ ≤ ε) : 0 ≤ ε := by
  refine (norm_nonneg _).trans (h (1 / 2 : ℝ) ⟨hH.ofReal_mem _, ?_, ?_⟩)
  all_goals norm_num

/-- **A curve over a ring continues** to a map of the plane near the first axis. -/
theorem exists_ring_extension : ∃ C : ℝ, 0 < C ∧ ∀ {H : Set ℂ}, IsHalf H →
    ∀ {J : Along → Along →L[ℝ] Along} {ε : ℝ}, ε ≤ C⁻¹ → IsNearStandard J ε → ∀ {v : ℂ → Along},
    IsCurveIn J H {z | 1 / 4 < ‖z‖ ∧ ‖z‖ < 1} v →
    (∀ z ∈ H ∩ {z | 1 / 4 < ‖z‖ ∧ ‖z‖ < 1}, ‖v z - (z, 0)‖ ≤ ε) →
    ∃ w : ℂ → Along, ContDiff ℝ ∞ w ∧ (∀ z ∈ H, 5 / 16 ≤ ‖z‖ → ‖z‖ ≤ 7 / 8 → w z = v z) ∧
      (∀ z ∈ H, ‖w z - (z, 0)‖ ≤ C * ε) ∧ IsSmallOn H rootDist (C * ε)
        (fun z => fderiv ℝ w z - ContinuousLinearMap.inl ℝ ℂ (Fin 2 → ℂ)) ∧
      ∀ z ∈ frontier H, star (w z) = w z := by
  let b₁ : ContDiffBump (0 : ℂ) := ⟨7 / 8, 29 / 32, by norm_num, by norm_num⟩
  let b₂ : ContDiffBump (0 : ℂ) := ⟨19 / 64, 5 / 16, by norm_num, by norm_num⟩
  let β : ℂ → ℝ := fun z => b₁ z - b₂ z
  have hβ : ContDiff ℝ ∞ β := b₁.contDiff.sub b₂.contDiff
  have hβc : HasCompactSupport β := b₁.hasCompactSupport.sub b₂.hasCompactSupport
  have hβ1 {z : ℂ} (h1 : 5 / 16 ≤ ‖z‖) (h2 : ‖z‖ ≤ 7 / 8) : β z = 1 := by
    simp only [β]
    rw [b₁.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h2),
      b₂.zero_of_le_dist (by rwa [dist_zero_right]), sub_zero]
  have hβ0 {z : ℂ} (h1 : ¬ (19 / 64 ≤ ‖z‖ ∧ ‖z‖ ≤ 29 / 32)) : β z = 0 := by
    simp only [β]
    rcases not_and_or.1 h1 with h1 | h1
    · have h2 := (not_le.1 h1).le
      rw [b₁.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (h2.trans (by norm_num))),
        b₂.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h2), sub_self]
    · have h2 := (not_le.1 h1).le
      rw [b₁.zero_of_le_dist (by rwa [dist_zero_right]),
        b₂.zero_of_le_dist (by rw [dist_zero_right]; exact le_trans (by norm_num) h2), sub_zero]
  obtain ⟨C, hC, h⟩ := exists_isSmallOn_fderivWithin
  obtain ⟨K, hK, hβK⟩ := exists_isSmallOn_of_hasCompactSupport (hβ.of_le (m := 1) (by simp)) hβc
  obtain ⟨K', hK', hβK'⟩ := exists_isSmallOn_of_hasCompactSupport
    (hβ.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)) (hβc.fderiv (𝕜 := ℝ))
  refine ⟨16 * (2 * K * C + 2 * K' * C) + C + K, by positivity, ?_⟩
  intro H hH J ε hε hJ v hv hvε
  set R : Set ℂ := {z | 1 / 4 < ‖z‖ ∧ ‖z‖ < 1} with hR
  have hRo : IsOpen R := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hεC : ε ≤ C⁻¹ := hε.trans (inv_anti₀ hC (by
    have : 0 ≤ 16 * (2 * K * C + 2 * K' * C) := by positivity
    linarith))
  have hε0 := nonneg_of_ring hH hvε
  set S : Set ℂ := {z | 9 / 32 ≤ ‖z‖ ∧ ‖z‖ ≤ 15 / 16} with hS
  obtain ⟨u, hu, huv⟩ := hH.exists_contDiff_eqOn hRo (C := S)
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    (fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩) hv.contDiffOn
  let f : ℂ → Along := fun z => u z - (z, 0)
  have hf : ContDiff ℝ ∞ f := hu.sub (ContinuousLinearMap.inl ℝ ℂ (Fin 2 → ℂ)).contDiff
  have hfd (z : ℂ) : fderiv ℝ (fun z => (z, 0) + β z • f z) z =
      ContinuousLinearMap.inl ℝ ℂ (Fin 2 → ℂ) +
        (β z • fderiv ℝ f z + (fderiv ℝ β z).smulRight (f z)) :=
    ((ContinuousLinearMap.inl ℝ ℂ (Fin 2 → ℂ)).hasFDerivAt.add
      ((hβ.differentiable (by simp) z).hasFDerivAt.smul
        (hf.differentiable (by simp) z).hasFDerivAt)).fderiv
  refine ⟨fun z => (z, 0) + β z • f z, (ContinuousLinearMap.inl ℝ ℂ (Fin 2 → ℂ)).contDiff.add
    (hβ.smul hf), fun z hz h1 h2 => ?_, fun z hz => ?_, ?_, fun z hz => ?_⟩
  · simp only [f]
    rw [hβ1 h1 h2, one_smul, huv ⟨hz, by linarith, by linarith⟩, add_sub_cancel]
  · rw [add_sub_cancel_left, norm_smul]
    by_cases h1 : 19 / 64 ≤ ‖z‖ ∧ ‖z‖ ≤ 29 / 32
    · have h2 : ‖β z‖ ≤ K := (hβK (B := {z}) (by simp) z rfl).1
      have h3 : ‖f z‖ ≤ ε := by
        simp only [f]
        rw [huv ⟨hz, by linarith, by linarith⟩]
        exact hvε z ⟨hz, by linarith, by linarith⟩
      refine (mul_le_mul h2 h3 (norm_nonneg _) hK.le).trans ?_
      gcongr
      have : 0 ≤ 16 * (2 * K * C + 2 * K' * C) + C := by positivity
      linarith
    · rw [hβ0 h1, norm_zero, zero_mul]
      positivity
  · have h1 {c : ℂ} (hc : 19 / 64 ≤ ‖c‖ ∧ ‖c‖ ≤ 29 / 32) :
        IsSmallOn (H ∩ ball c (1 / 64)) rootDist (2 * K * (C * ε) + 2 * K' * (C * ε))
          fun z => β z • fderiv ℝ f z + (fderiv ℝ β z).smulRight (f z) := by
      have h2 {z : ℂ} {r : ℝ} (hz : z ∈ ball c r) : ‖c‖ - r < ‖z‖ ∧ ‖z‖ < ‖c‖ + r := by
        rw [mem_ball, dist_eq_norm] at hz
        exact ⟨by linarith [norm_sub_norm_le c z, norm_sub_rev c z],
          by linarith [norm_le_norm_sub_add z c]⟩
      have hB : ∀ y ∈ H ∩ ball c (1 / 64), ∀ z ∈ H ∩ ball c (1 / 64), ‖y - z‖ ≤ 1 :=
        fun y hy z hz => by
          rw [← dist_eq_norm]
          linarith [dist_triangle_right y z c, mem_ball.1 hy.2, mem_ball.1 hz.2]
      obtain ⟨h3, h4⟩ := h hH hεC hJ hRo (fun z hz => mem_ball_zero_iff.2 hz.2) hv hvε (c := c)
        fun z hz => ⟨by linarith [h2 hz], by linarith [h2 hz]⟩
      have h5 {z : ℂ} (hz : z ∈ ball c (1 / 64)) : z ∈ S :=
        ⟨by linarith [h2 hz], by linarith [h2 hz]⟩
      refine ((hβK hB).bilin (h3.congr (b := fderiv ℝ f) fun z hz => ?_)
        (L := ContinuousLinearMap.lsmul ℝ ℝ) ContinuousLinearMap.opNorm_lsmul_le
        rootDist_nonneg).add ((hβK' hB).bilin (h4.congr (b := f) fun z hz => ?_)
        (L := ContinuousLinearMap.smulRightL ℝ ℂ Along) ContinuousLinearMap.norm_smulRightL_le
        rootDist_nonneg)
      · have h6 : v =ᶠ[𝓝[H] z] u := by
          filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
            (isOpen_ball.mem_nhds hz.2)] with y hy hy1 using (huv ⟨hy, h5 hy1⟩).symm
        rw [h6.fderivWithin_eq (huv ⟨hz.1, h5 hz.2⟩).symm,
          fderivWithin_eq_fderiv (hH.uniqueDiffOn z hz.1) (hu.differentiable (by simp) z)]
        exact ((hu.differentiable (by simp) z).hasFDerivAt.sub
          (ContinuousLinearMap.inl ℝ ℂ (Fin 2 → ℂ)).hasFDerivAt).fderiv
      · simp only [f]
        rw [huv ⟨hz.1, h5 hz.2⟩]
    have h2 {z : ℂ} (hz : ¬ (19 / 64 ≤ ‖z‖ ∧ ‖z‖ ≤ 29 / 32)) :
        β z • fderiv ℝ f z + (fderiv ℝ β z).smulRight (f z) = 0 := by
      have h3 : IsClosed {z : ℂ | 19 / 64 ≤ ‖z‖ ∧ ‖z‖ ≤ 29 / 32} :=
        (isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)
      have h4 : β =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [h3.isOpen_compl.mem_nhds hz] with y hy using hβ0 hy
      refine ContinuousLinearMap.ext fun w => ?_
      rw [h4.fderiv_eq, fderiv_const_apply, hβ0 hz]
      show (0 : ℝ) • fderiv ℝ f z w + (0 : ℝ) • f z = 0
      rw [zero_smul, zero_smul, add_zero]
    have h3 : 0 ≤ 2 * K * (C * ε) + 2 * K' * (C * ε) := by positivity
    refine ((isSmallOn_of_local (fun z hz => ?_) fun z hz y hy hzy => ?_).congr fun z hz => by
      rw [hfd, add_sub_cancel_left]).mono rootDist_nonneg (κ := 16 *
        (2 * K * (C * ε) + 2 * K' * (C * ε))) ?_
    · by_cases h4 : 19 / 64 ≤ ‖z‖ ∧ ‖z‖ ≤ 29 / 32
      · exact (h1 h4 z ⟨hz, mem_ball_self (by norm_num)⟩).1
      · rw [h2 h4, norm_zero]
        exact h3
    · by_cases h4 : 19 / 64 ≤ ‖z‖ ∧ ‖z‖ ≤ 29 / 32
      · exact (h1 h4 z ⟨hz, mem_ball_self (by norm_num)⟩).2 y
          ⟨hy, by rwa [mem_ball, dist_comm, dist_eq_norm]⟩
      · by_cases h5 : 19 / 64 ≤ ‖y‖ ∧ ‖y‖ ≤ 29 / 32
        · exact (h1 h5 z ⟨hz, by rwa [mem_ball, dist_eq_norm]⟩).2 y
            ⟨hy, mem_ball_self (by norm_num)⟩
        · rw [h2 h4, h2 h5, sub_self, norm_zero]
          exact mul_nonneg h3 (rootDist_nonneg _ _)
    · have : 0 ≤ (C + K) * ε := by positivity
      linarith
  · have h1 : conj z = z := by
      rcases hH with rfl | rfl
      · simp at hz
      · rw [frontier_setOfPred_le_im] at hz
        exact conj_eq_iff_im.2 hz
    have h2 : star ((z, 0) : Along) = (z, 0) := Prod.ext h1 (star_zero _)
    show star ((z, 0) + β z • f z) = (z, 0) + β z • f z
    rw [star_add, star_smul, h2, star_trivial]
    by_cases h3 : 19 / 64 ≤ ‖z‖ ∧ ‖z‖ ≤ 29 / 32
    · simp only [f]
      rw [huv ⟨hH.isClosed.frontier_subset hz, by linarith, by linarith⟩, star_sub, h2,
        hv.star_eq z ⟨hz, by linarith, by linarith⟩]
    · rw [hβ0 h3, zero_smul, zero_smul]

end BareCurves
