/-
Motions of the plane along the horizontal lines, and a push of a graph onto the vertical axis.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Squeeze

/-!
# Pushing a graph onto the axis

A horizontal displacement with `1 + ∂ₓ d > 0` and compact support is a diffeomorphism of the
plane.  Two such motions take a short graph over the vertical axis onto that axis, so that what
is left of the graph does not cross the axis.

## Main results

* `Standardisation.Extraction.exists_diffeomorph_shear`: the motion.
* `Standardisation.Extraction.exists_push`: the push.
-/

noncomputable section

open Set Filter Function Metric Complex
open scoped Topology ContDiff Manifold

namespace Standardisation.Extraction

/-- A horizontal displacement that is nowhere folding and vanishes off a compact set. -/
theorem exists_diffeomorph_shear {d : ℂ → ℝ} (hd : ContDiff ℝ ∞ d)
    (hpos : ∀ z, 0 < 1 + fderiv ℝ d z 1) {C : Set ℂ} (hC : IsCompact C)
    (hsupp : ∀ z ∉ C, d z = 0) :
    ∃ h : ℂ ≃ₘ[ℝ] ℂ, ∀ z, h z = z + (d z : ℂ) := by
  set f : ℂ → ℂ := fun z => z + (d z : ℂ) with hf
  have hfc : ContDiff ℝ ∞ f := contDiff_id.add (ofRealCLM.contDiff.comp hd)
  have hinj : ∀ z, Injective (fderiv ℝ f z) := by
    intro z
    have hed : HasFDerivAt f (ContinuousLinearMap.id ℝ ℂ + ofRealCLM.comp (fderiv ℝ d z)) z :=
      (hasFDerivAt_id z).add
        (ofRealCLM.hasFDerivAt.comp z ((hd.differentiable (by simp)) z).hasFDerivAt)
    rw [hed.fderiv, injective_iff_map_eq_zero]
    intro v hv
    have hre := congrArg Complex.re hv
    have him := congrArg Complex.im hv
    simp at hre him
    have hv' : v = (v.re : ℝ) • (1 : ℂ) := by
      apply Complex.ext <;> simp [him]
    rw [hv', map_smul, smul_eq_mul] at hre
    simp at hre
    have hm : v.re * (1 + fderiv ℝ d z 1) = 0 := by linarith
    exact Complex.ext ((mul_eq_zero.1 hm).resolve_right (hpos z).ne') him
  obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall 0
  have hbij : Bijective f := Canon.bijective_of_eq_id_outside hfc hinj (R := R) fun z hz => by
    simp [hf, hsupp z fun h => (not_le.2 hz) (mem_closedBall_zero_iff.1 (hR h))]
  obtain ⟨Φ, hΦ⟩ := Canon.exists_diffeomorph_of_bijective hfc hbij hinj
  exact ⟨Φ, fun z => by simp [hΦ, hf]⟩

/-- The derivative of a product of functions of the two coordinates along the first axis. -/
theorem fderiv_mul_re_im {p q : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (z : ℂ) :
    fderiv ℝ (fun z : ℂ => p z.re * q z.im) z 1 = deriv p z.re * q z.im := by
  have h1 : HasFDerivAt (fun z : ℂ => p z.re) (deriv p z.re • reCLM) z :=
    ((hp.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt z reCLM.hasFDerivAt)
  have h2 : HasFDerivAt (fun z : ℂ => q z.im) (deriv q z.im • imCLM) z :=
    ((hq.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt z imCLM.hasFDerivAt)
  rw [show (fun z : ℂ => p z.re * q z.im) = (fun z : ℂ => p z.re) * fun z : ℂ => q z.im from rfl,
    (h1.mul h2).fderiv]
  simp
  ring

/-- **The push.**  A graph `re z = φ (im z)` near `τ < 0` is moved, with compact support in a
box, onto the vertical axis near `0`; what lies left of it stays left of the axis. -/
theorem exists_push {δ r τ : ℝ} {φ : ℝ → ℝ} (hr : 0 < r) (hτ : τ ∈ Ioo (-δ) 0)
    (hφ : ContDiffOn ℝ ∞ φ (Ioo (-r) r)) (hφ0 : φ 0 = τ) :
    ∃ (h : ℂ ≃ₘ[ℝ] ℂ) (η : ℝ), 0 < η ∧ η ≤ r ∧ IsSupported h (Ioo (-δ) δ ×ℂ Ioo (-r) r) ∧
      (∀ y, |y| ≤ η → h ⟨φ y, y⟩ = ⟨0, y⟩) ∧
      ∀ z, z.re ≤ 0 → (|z.im| < r → z.re ≤ φ z.im) → (h z).re ≤ 0 := by
  obtain ⟨hτl, hτ0⟩ := hτ
  -- a cut-off of the distance to the line through `τ`
  obtain ⟨μ, hμd⟩ : ∃ μ, μ = min (-τ) (τ + δ) / 3 := ⟨_, rfl⟩
  have hm0 : 0 < min (-τ) (τ + δ) := lt_min (by linarith) (by linarith)
  have hμ : 0 < μ := by linarith
  have hμ1 : 3 * μ ≤ -τ := by linarith [min_le_left (-τ) (τ + δ)]
  have hμ2 : 3 * μ ≤ τ + δ := by linarith [min_le_right (-τ) (τ + δ)]
  let ψ : ContDiffBump τ := ⟨μ, 2 * μ, hμ, by linarith⟩
  have hψs : ContDiff ℝ ∞ (ψ : ℝ → ℝ) := ψ.contDiff
  obtain ⟨M, hM⟩ : ∃ M, ∀ x, ‖deriv (ψ : ℝ → ℝ) x‖ ≤ M :=
    (ψ.hasCompactSupport.deriv).exists_bound_of_continuous (hψs.continuous_deriv (by simp))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  -- a short interval on which the graph is close to the line
  have hnear : ∀ᶠ y in 𝓝 (0 : ℝ), |φ y - τ| < min μ (1 / (M + 1)) := by
    have hc : ContinuousAt (fun y => |φ y - τ|) 0 :=
      (((hφ.continuousOn.continuousAt (Ioo_mem_nhds (by linarith) hr)).sub
        continuousAt_const)).abs
    exact hc.eventually (Iio_mem_nhds (by simpa [hφ0] using lt_min hμ (by positivity)))
  obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  obtain ⟨s, hsd⟩ : ∃ s, s = min r r₁ / 2 := ⟨_, rfl⟩
  have hs : 0 < s := by linarith [lt_min hr hr₁]
  have hsr : s < r ∧ s < r₁ :=
    ⟨by linarith [min_le_left r r₁], by linarith [min_le_right r r₁]⟩
  let χ : ContDiffBump (0 : ℝ) := ⟨s / 2, s, by linarith, by linarith⟩
  let χ' : ContDiffBump (0 : ℝ) := ⟨s / 4, s / 2, by linarith, by linarith⟩
  set w : ℝ → ℝ := fun y => χ y * (τ - φ y)
  have hχ0 : ∀ y, s ≤ |y| → χ y = 0 := fun y hy => χ.zero_of_le_dist (by simpa using hy)
  have hw : ContDiff ℝ ∞ w := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : |y| < r
    · exact χ.contDiff.contDiffAt.mul
        (contDiffAt_const.sub (hφ.contDiffAt (Ioo_mem_nhds (abs_lt.1 hy).1 (abs_lt.1 hy).2)))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds
        (show s < |y| by linarith)] with x hx
      simp [w, hχ0 x (le_of_lt hx)]
  have hwb : ∀ y, |w y| ≤ μ ∧ |w y| * M < 1 := fun y => by
    rcases lt_or_ge |y| s with hy | hy
    · have h1 : |φ y - τ| < min μ (1 / (M + 1)) := hball (by simpa using hy.trans hsr.2)
      have h2 : |w y| ≤ |φ y - τ| := by
        rw [abs_mul, abs_sub_comm τ, abs_of_nonneg χ.nonneg]
        exact mul_le_of_le_one_left (abs_nonneg _) χ.le_one
      refine ⟨(h2.trans h1.le).trans (min_le_left _ _), ?_⟩
      have h3 : |w y| < 1 / (M + 1) := h2.trans_lt (h1.trans_le (min_le_right _ _))
      rw [lt_div_iff₀ (by linarith)] at h3
      nlinarith [abs_nonneg (w y)]
    · simp [w, hχ0 y hy, hμ.le]
  -- straightening the graph
  obtain ⟨L, hL⟩ := exists_diffeomorph_shear (d := fun z => ψ z.re * w z.im)
    ((hψs.comp reCLM.contDiff).mul (hw.comp imCLM.contDiff)) (fun z => by
      rw [fderiv_mul_re_im hψs hw]
      have h1 : |deriv (ψ : ℝ → ℝ) z.re * w z.im| < 1 := by
        rw [abs_mul, mul_comm]
        exact (mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)).trans_lt (hwb _).2
      linarith [(abs_lt.1 h1).1])
    ((isCompact_Icc (a := τ - 2 * μ) (b := τ + 2 * μ)).reProdIm (isCompact_Icc (a := -s) (b := s)))
    fun z hz => by
      rw [mem_reProdIm, not_and_or] at hz
      rcases hz with hz | hz
      · rw [ψ.zero_of_le_dist, zero_mul]
        show 2 * μ ≤ dist z.re τ
        rw [Real.dist_eq]
        by_contra h
        exact hz ⟨by linarith [(abs_lt.1 (not_le.1 h)).1], by linarith [(abs_lt.1 (not_le.1 h)).2]⟩
      · simp [w, hχ0 z.im (le_of_not_gt fun h => hz ⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩)]
  -- sliding the straight part
  obtain ⟨g, hg, hg', hgid, hgv⟩ := Skein.LevelSlide.exists_contDiff_deriv_pos_eq_id
    (a := τ) (c := 0) (r := δ - μ) (by rw [abs_lt]; constructor <;> linarith)
    (by rw [abs_zero]; linarith)
  have hgd : ∀ x, deriv (fun t => g t - t) x = deriv g x - 1 := fun x =>
    ((hg.differentiable (by simp) x).hasDerivAt.sub (hasDerivAt_id x)).deriv
  obtain ⟨P, hP⟩ := exists_diffeomorph_shear (d := fun z => (g z.re - z.re) * χ' z.im)
    (((hg.comp reCLM.contDiff).sub reCLM.contDiff).mul (χ'.contDiff.comp imCLM.contDiff))
    (fun z => by
      rw [fderiv_mul_re_im (p := fun t => g t - t) (hg.sub contDiff_id) χ'.contDiff, hgd]
      have h0 : 0 ≤ χ' z.im := χ'.nonneg
      have h1 : χ' z.im ≤ 1 := χ'.le_one
      rcases h0.eq_or_lt with h | h
      · rw [← h]
        norm_num
      · nlinarith [mul_pos h (hg' z.re)])
    ((isCompact_Icc (a := -(δ - μ)) (b := δ - μ)).reProdIm (isCompact_Icc (a := -s) (b := s)))
    fun z hz => by
      rw [mem_reProdIm, not_and_or] at hz
      rcases hz with hz | hz
      · rw [hgid _ (le_of_not_gt fun h => hz ⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩), sub_self,
          zero_mul]
      · rw [χ'.zero_of_le_dist, mul_zero]
        show s / 2 ≤ dist z.im 0
        rw [dist_zero_right, Real.norm_eq_abs]
        by_contra h
        exact hz ⟨by linarith [(abs_lt.1 (not_le.1 h)).1], by linarith [(abs_lt.1 (not_le.1 h)).2]⟩
  refine ⟨L.trans P, s / 4, by linarith, by linarith [hsr.1],
    ⟨Icc (-(δ - μ)) (δ - μ) ×ℂ Icc (-s) s, isCompact_Icc.reProdIm isCompact_Icc,
      fun z hz => ?_, fun z hz => ?_⟩, fun y hy => ?_, fun z hz0 hz => ?_⟩
  · rw [mem_reProdIm] at hz ⊢
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
      ⟨by linarith [hz.2.1, hsr.1], by linarith [hz.2.2, hsr.1]⟩⟩
  · rw [mem_reProdIm, not_and_or] at hz
    have h1 : L z = z := by
      rw [hL]
      rcases hz with hz | hz
      · rw [ψ.zero_of_le_dist, zero_mul, ofReal_zero, add_zero]
        show 2 * μ ≤ dist z.re τ
        rw [Real.dist_eq]
        by_contra h
        exact hz ⟨by linarith [(abs_lt.1 (not_le.1 h)).1], by linarith [(abs_lt.1 (not_le.1 h)).2]⟩
      · simp [w, hχ0 z.im (le_of_not_gt fun h => hz ⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩)]
    show P (L z) = z
    rw [h1, hP]
    rcases hz with hz | hz
    · rw [hgid _ (le_of_not_gt fun h => hz ⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩), sub_self,
        zero_mul, ofReal_zero, add_zero]
    · rw [χ'.zero_of_le_dist, mul_zero, ofReal_zero, add_zero]
      show s / 2 ≤ dist z.im 0
      rw [dist_zero_right, Real.norm_eq_abs]
      by_contra h
      exact hz ⟨by linarith [(abs_lt.1 (not_le.1 h)).1], by linarith [(abs_lt.1 (not_le.1 h)).2]⟩
  · have hys : |y| < r₁ := lt_of_le_of_lt hy (by linarith [hsr.2])
    have h1 : |φ y - τ| < μ := (hball (by simpa using hys)).trans_le (min_le_left _ _)
    have h2 : L ⟨φ y, y⟩ = ⟨τ, y⟩ := by
      rw [hL]
      have hone : ψ (φ y) = 1 := ψ.one_of_mem_closedBall (by simpa [Real.dist_eq] using h1.le)
      have hone' : χ y = 1 := χ.one_of_mem_closedBall (by
        show y ∈ closedBall (0 : ℝ) (s / 2)
        simp only [mem_closedBall_zero_iff, Real.norm_eq_abs]
        linarith)
      refine Complex.ext ?_ ?_ <;> simp [w, hone, hone']
    show P (L _) = _
    rw [h2, hP]
    have hone : χ' y = 1 := χ'.one_of_mem_closedBall (by
      show y ∈ closedBall (0 : ℝ) (s / 4)
      simp only [mem_closedBall_zero_iff, Real.norm_eq_abs]
      linarith)
    refine Complex.ext ?_ ?_ <;> simp [hone, hgv]
  · show (P (L z)).re ≤ 0
    have hLim : (L z).im = z.im := by simp [hL]
    have hLre : (L z).re = z.re + ψ z.re * w z.im := by simp [hL]
    have hPre : (P (L z)).re = (L z).re + (g (L z).re - (L z).re) * χ' z.im := by
      simp [hP, hLim]
    rw [hPre]
    have hmono : Monotone g := (strictMono_of_deriv_pos hg').monotone
    rcases lt_or_ge |z.im| (s / 2) with hy | hy
    · -- here the straightened graph is the line through `τ`
      have hyr : |z.im| < r := by linarith [hsr.1]
      have h1 : |φ z.im - τ| < μ :=
        (hball (by simpa using (show |z.im| < r₁ by linarith [hsr.2]))).trans_le (min_le_left _ _)
      have hone : χ z.im = 1 := χ.one_of_mem_closedBall (by
        show z.im ∈ closedBall (0 : ℝ) (s / 2)
        simp only [mem_closedBall_zero_iff, Real.norm_eq_abs]
        linarith)
      have hw1 : w z.im = τ - φ z.im := by simp [w, hone]
      obtain ⟨h1l, h1r⟩ := abs_lt.1 h1
      have hle : (L z).re ≤ τ := by
        rw [hLre, hw1]
        have h3 := hz hyr
        have h0 : 0 ≤ ψ z.re := ψ.nonneg
        have h1' : ψ z.re ≤ 1 := ψ.le_one
        rcases le_or_gt (τ - μ) z.re with h4 | h4
        · rw [ψ.one_of_mem_closedBall]
          · linarith
          · show z.re ∈ closedBall τ μ
            rw [mem_closedBall, Real.dist_eq, abs_le]
            constructor <;> linarith
        · nlinarith
      have hgle : g (L z).re ≤ 0 := hgv ▸ hmono hle
      have h0 : 0 ≤ χ' z.im := χ'.nonneg
      have h1' : χ' z.im ≤ 1 := χ'.le_one
      nlinarith
    · rw [χ'.zero_of_le_dist (by simpa [dist_zero_right] using hy), mul_zero, add_zero, hLre]
      obtain ⟨hw1, -⟩ := hwb z.im
      have h0 : 0 ≤ ψ z.re := ψ.nonneg
      have h1' : ψ z.re ≤ 1 := ψ.le_one
      rcases le_or_gt (τ + 2 * μ) z.re with h4 | h4
      · rw [ψ.zero_of_le_dist]
        · linarith
        · show 2 * μ ≤ dist z.re τ
          rw [Real.dist_eq]
          exact (le_abs.2 (Or.inl (by linarith)))
      · nlinarith [(abs_le.1 hw1).2]

end Standardisation.Extraction
