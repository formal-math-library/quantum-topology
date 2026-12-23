/-
Compressing the margins of a tube into a neighbourhood of its closed unit discs.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Compressions of tubes

Scaling each ray of each disc by an increasing function which fixes the unit circle carries
`[0, 1]` times the disc of radius `2` into a given neighbourhood of the unit discs, while fixing
the end discs.

## Main results

* `FiniteTypeFoundations.exists_compression`.
-/

open Set Metric Filter Topology
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations

/-- A smooth reparametrisation of the discs, the identity at the ends and on the unit circles,
carries `[0, 1]` times the disc of radius `2` into an open set around the end discs and the unit
discs; it is the identity near the ends. -/
theorem exists_compression {O : Set (ℝ × ℂ)} (hO : IsOpen O)
    (hdisc : Icc (0 : ℝ) 1 ×ˢ closedBall 0 1 ⊆ O)
    (hends : ∀ w ∈ closedBall (0 : ℂ) 2, ((0 : ℝ), w) ∈ O ∧ ((1 : ℝ), w) ∈ O) :
    ∃ ρ : ℝ × ℂ → ℂ, ContDiff ℝ ∞ ρ ∧
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ closedBall 0 2, (p.1, ρ p) ∈ O ∧ ‖ρ p‖ ≤ 2) ∧
      InjOn (fun p => (p.1, ρ p)) (Icc (0 : ℝ) 1 ×ˢ closedBall 0 2) ∧
      (∀ w, ρ (0, w) = w ∧ ρ (1, w) = w) ∧ (∀ t, ρ (t, 0) = 0) ∧
      (∀ t w, ‖w‖ = 1 → ρ (t, w) = w) ∧
      (∀ t, (fun w => ρ (t, w)) '' ball 0 1 = ball 0 1) ∧
      (∀ t, Function.Bijective (fderiv ℝ (fun p => (p.1, ρ p)) (t, 0))) ∧
      ∃ δ > 0, ∀ t w, |t| < δ → ρ (t, w) = w ∧ ρ (1 + t, w) = w := by
  -- near the ends nothing is compressed
  obtain ⟨t₀, ht₀, hnear⟩ : ∃ t₀ > 0, ∀ t : ℝ, |t| ≤ t₀ → ∀ w ∈ closedBall (0 : ℂ) 2,
      (t, w) ∈ O ∧ (1 + t, w) ∈ O := by
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ w ∈ closedBall (0 : ℂ) 2, (t, w) ∈ O ∧ (1 + t, w) ∈ O :=
      (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun w hw =>
        ((hO.preimage continuous_id).inter (hO.preimage (f := fun z : ℝ × ℂ => (1 + z.1, z.2))
          (by fun_prop))).mem_nhds ⟨(hends w hw).1, by simpa using (hends w hw).2⟩
    obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff.1 hev
    exact ⟨d / 2, by positivity, fun t ht =>
      hball (by rw [dist_zero_right, Real.norm_eq_abs]; linarith)⟩
  obtain ⟨m, hm, hmle⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_closedBall (0 : ℂ) 2)).diff hO |>.exists_forall_le' (f := fun p => ‖p.2‖ ^ 2)
      (a := 1) (by fun_prop) fun p hp => by
        by_contra! h
        exact hp.2 (hdisc ⟨hp.1.1, mem_closedBall_zero_iff.2
          ((sq_le_one_iff₀ (norm_nonneg _)).1 h)⟩)
  set c := 1 / (m - 1) with hcd
  have hc : 0 < c := div_pos one_pos (by linarith)
  let θ := Real.smoothTransition
  set l : ℝ → ℝ := fun t => c * (θ (2 * t / t₀ - 1) * θ (2 * (1 - t) / t₀ - 1)) with hld
  have hl : ∀ t, 0 ≤ l t ∧ l t ≤ c := fun t => by
    refine ⟨mul_nonneg hc.le (mul_nonneg (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.nonneg _)), mul_le_of_le_one_right hc.le (mul_le_one₀
        (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _))⟩
  have hlnear : ∀ t, |t| < t₀ / 2 → l t = 0 ∧ l (1 + t) = 0 := fun t ht => by
    have h0 : 2 * t / t₀ - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one ht₀]
      linarith [(abs_lt.1 ht).2]
    have h1 : 2 * (1 - (1 + t)) / t₀ - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one ht₀]
      linarith [(abs_lt.1 ht).1]
    simp only [hld, θ]
    rw [Real.smoothTransition.zero_of_nonpos h0, Real.smoothTransition.zero_of_nonpos h1]
    simp
  have hl0 : l 0 = 0 ∧ l 1 = 0 := by
    simpa using hlnear 0 (by rw [abs_zero]; positivity)
  have hls : ContDiff ℝ ∞ l := contDiff_const.mul ((Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).div_const _).sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp
        (((contDiff_const.mul (contDiff_const.sub contDiff_id)).div_const _).sub contDiff_const)))
  set k : ℝ × ℂ → ℝ := fun p => √((1 + l p.1) / (1 + l p.1 * ‖p.2‖ ^ 2)) with hkd
  have hden : ∀ t (r : ℝ), 0 < 1 + l t * r ^ 2 := fun t r => by
    nlinarith [(hl t).1, sq_nonneg r]
  have hkpos : ∀ p, 0 < k p := fun p =>
    Real.sqrt_pos.2 (div_pos (by linarith [(hl p.1).1]) (hden _ _))
  have hks : ContDiff ℝ ∞ k := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => (1 + l p.1) / (1 + l p.1 * ‖p.2‖ ^ 2) :=
      (contDiff_const.add (hls.comp contDiff_fst)).div (contDiff_const.add
        ((hls.comp contDiff_fst).mul ((contDiff_norm_sq ℝ).comp contDiff_snd)))
        fun p => (hden _ _).ne'
    exact h1.sqrt fun p => (div_pos (by linarith [(hl p.1).1]) (hden _ _)).ne'
  have hρn : ∀ p, ‖k p • p.2‖ ^ 2 = ‖p.2‖ ^ 2 * (1 + l p.1) / (1 + l p.1 * ‖p.2‖ ^ 2) :=
    fun p => by
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (hkpos p).le, hkd]
    simp only
    rw [Real.sq_sqrt (div_pos (by linarith [(hl p.1).1]) (hden _ _)).le]
    ring
  have hle : ∀ p : ℝ × ℂ, ∀ r : ℝ, ‖p.2‖ ≤ r →
      ‖k p • p.2‖ ^ 2 ≤ r ^ 2 * (1 + l p.1) / (1 + l p.1 * r ^ 2) := fun p r hr => by
    rw [hρn, div_le_div_iff₀ (hden _ _) (hden _ _)]
    nlinarith [pow_le_pow_left₀ (norm_nonneg p.2) hr 2, (hl p.1).1]
  refine ⟨fun p => k p • p.2, hks.smul contDiff_snd, ?_, ?_, fun w => ?_, fun t => smul_zero _,
    fun t w hw => ?_, fun t => ?_, fun t => ?_, t₀ / 2, half_pos ht₀, fun t w ht => ?_⟩
  · rintro ⟨t, w⟩ ⟨ht, hw⟩
    rw [mem_closedBall_zero_iff] at hw
    have h2 := hle (t, w) 2 hw
    have h2' : ‖k (t, w) • w‖ ≤ 2 := by
      have : (2 : ℝ) ^ 2 * (1 + l t) / (1 + l t * 2 ^ 2) ≤ 2 ^ 2 := by
        rw [div_le_iff₀ (hden _ _)]
        nlinarith [(hl t).1]
      exact le_of_pow_le_pow_left₀ two_ne_zero zero_le_two (h2.trans this)
    refine ⟨?_, h2'⟩
    by_cases h₁ : t ≤ t₀
    · exact (hnear t (by rwa [abs_of_nonneg ht.1]) _ (mem_closedBall_zero_iff.2 h2')).1
    by_cases h₃ : 1 - t₀ ≤ t
    · simpa using (hnear (t - 1) (abs_le.2 ⟨by linarith, by linarith [ht.2]⟩) _
        (mem_closedBall_zero_iff.2 h2')).2
    have hlt : l t = c := by
      simp only [hld, θ]
      rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, one_mul,
        mul_one] <;>
      · rw [le_sub_iff_add_le, le_div_iff₀ ht₀]
        linarith
    by_contra hn
    have h3 := hmle (t, k (t, w) • w) ⟨⟨ht, mem_closedBall_zero_iff.2 h2'⟩, hn⟩
    simp only at h3
    rw [hlt] at h2
    have h4 : c * (m - 1) = 1 := div_mul_cancel₀ _ (by linarith)
    rw [le_div_iff₀ (by positivity)] at h2
    nlinarith [mul_le_mul_of_nonneg_right h3 (show 0 ≤ 1 + c * 2 ^ 2 by positivity)]
  · rintro ⟨t, w⟩ - ⟨t', w'⟩ - e
    obtain ⟨rfl, e'⟩ := Prod.mk.inj e
    simp only at e'
    have hn := congrArg (fun z : ℂ => ‖z‖ ^ 2) e'
    simp only [hρn] at hn
    rw [div_eq_div_iff (hden _ _).ne' (hden _ _).ne'] at hn
    have hww : ‖w‖ ^ 2 = ‖w'‖ ^ 2 := by
      have h0 : (‖w‖ ^ 2 - ‖w'‖ ^ 2) * (1 + l t) = 0 := by linear_combination hn
      exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right (by linarith [(hl t).1]))
    have hk' : k (t, w') = k (t, w) := by simp only [hkd, hww]
    rw [hk'] at e'
    exact Prod.ext rfl (smul_right_injective ℂ (hkpos (t, w)).ne' e')
  · simp [hkd, hl0.1, hl0.2]
  · show √((1 + l t) / (1 + l t * ‖w‖ ^ 2)) • w = w
    rw [hw, one_pow, mul_one, div_self (by linarith [(hl t).1]), Real.sqrt_one, one_smul]
  · have hlt := (hl t).1
    refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨w, hw, rfl⟩
      rw [mem_ball_zero_iff] at hw ⊢
      refine (sq_lt_one_iff₀ (norm_nonneg _)).1 ?_
      rw [hρn, div_lt_one (hden _ _)]
      nlinarith [(sq_lt_one_iff₀ (norm_nonneg w)).2 hw]
    · rw [mem_ball_zero_iff] at hz
      have hs : ‖z‖ ^ 2 < 1 := (sq_lt_one_iff₀ (norm_nonneg _)).2 hz
      have hd : 0 < 1 + l t - l t * ‖z‖ ^ 2 := by nlinarith
      set w := (√(1 + l t - l t * ‖z‖ ^ 2))⁻¹ • z with hwd
      have hwn : ‖w‖ ^ 2 = ‖z‖ ^ 2 / (1 + l t - l t * ‖z‖ ^ 2) := by
        rw [hwd, norm_smul, norm_inv, mul_pow, inv_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt hd.le, div_eq_inv_mul]
      refine ⟨w, ?_, ?_⟩
      · rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), hwn, div_lt_one hd]
        nlinarith
      · show √((1 + l t) / (1 + l t * ‖w‖ ^ 2)) • w = z
        have e : (1 + l t) / (1 + l t * ‖w‖ ^ 2) = 1 + l t - l t * ‖z‖ ^ 2 := by
          rw [hwn]
          field_simp
          ring
        rw [e, hwd, smul_inv_smul₀ (Real.sqrt_pos.2 hd).ne']
  · have hd : HasFDerivAt (fun p : ℝ × ℂ => (p.1, k p • p.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod (k (t, 0) • ContinuousLinearMap.snd ℝ ℝ ℂ +
          (fderiv ℝ k (t, 0)).smulRight (0 : ℂ))) (t, 0) :=
      hasFDerivAt_fst.prodMk ((hks.differentiable (by simp) (t, 0)).hasFDerivAt.smul
        hasFDerivAt_snd)
    rw [hd.fderiv]
    refine ⟨fun x y e => ?_, fun y => ⟨(y.1, (k (t, 0))⁻¹ • y.2), ?_⟩⟩
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      simp at e1 e2
      exact Prod.ext e1 (e2.resolve_right (hkpos _).ne')
    · refine Prod.ext rfl ?_
      simp [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 (hkpos (t, 0)).ne')]
  · simp [hkd, (hlnear t ht).1, (hlnear t ht).2]

end FiniteTypeFoundations

end
