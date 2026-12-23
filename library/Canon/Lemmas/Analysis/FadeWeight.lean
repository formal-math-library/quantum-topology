/-
Gentle cut-offs of variable width.
-/
import Canon.Lemmas.Analysis.LineGerm.Thin
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.Analysis.Staircase
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Gentle cut-offs of variable width

For `σ > 0` the function `s ↦ 1 - θ (1 + σ log (s² / σ²))`, continued by `1` at `0`, is `1` near
`0` and `0` for `|s| ≥ σ`.  Its derivatives are small after multiplication with `s`: that in `s`
lies in `[-4σ, 0]` and that in the width `σ` is at most `8σ`.  So the width and the gentleness may
vary with a parameter.

## Main definitions and results

* `fadeWeight s σ`: the cut-off.
* `hasFDerivAt_fadeWeight`: the bounds.
* `exists_fadeWidth`: widths on the open unit disc, small with small differential towards the rim.
-/

open Filter Function Set Metric
open scoped ContDiff Topology

noncomputable section

/-- The cut-off of width `σ`: `1` near `0` and `0` from `|s| = σ` on. -/
def fadeWeight (s σ : ℝ) : ℝ :=
  if s = 0 then 1 else 1 - Real.smoothTransition (1 + σ * (Real.log (s ^ 2) - 2 * Real.log σ))

theorem fadeWeight_nonneg (s σ : ℝ) : 0 ≤ fadeWeight s σ := by
  unfold fadeWeight
  split_ifs
  · exact zero_le_one
  · linarith [Real.smoothTransition.le_one (1 + σ * (Real.log (s ^ 2) - 2 * Real.log σ))]

theorem fadeWeight_le_one (s σ : ℝ) : fadeWeight s σ ≤ 1 := by
  unfold fadeWeight
  split_ifs
  · exact le_rfl
  · linarith [Real.smoothTransition.nonneg (1 + σ * (Real.log (s ^ 2) - 2 * Real.log σ))]

theorem fadeWeight_eq_zero {s σ : ℝ} (hσ : 0 < σ) (h : σ ≤ |s|) : fadeWeight s σ = 0 := by
  have hs : s ≠ 0 := fun h0 => by rw [h0, abs_zero] at h; linarith
  rw [fadeWeight, if_neg hs, Real.smoothTransition.one_of_one_le, sub_self]
  have : 2 * Real.log σ ≤ Real.log (s ^ 2) := by
    rw [Real.log_pow, Nat.cast_ofNat, ← Real.log_abs s]
    linarith [Real.log_le_log hσ h]
  nlinarith

theorem fadeWeight_eventuallyEq_one {σ : ℝ} (hσ : 0 < σ) :
    (fun p : ℝ × ℝ => fadeWeight p.1 p.2) =ᶠ[𝓝 (0, σ)] fun _ => 1 := by
  have hc : ContinuousAt (fun p : ℝ × ℝ => Real.exp (2 * Real.log p.2 - 1 / p.2) - p.1 ^ 2)
      ((0 : ℝ), σ) := by
    fun_prop (disch := exact hσ.ne')
  filter_upwards [continuousAt_const.eventually_lt hc
      (show (0 : ℝ) < Real.exp (2 * Real.log σ - 1 / σ) - 0 ^ 2 by
        simpa using Real.exp_pos (2 * Real.log σ - 1 / σ)),
    continuousAt_const.eventually_lt continuousAt_snd hσ] with p hp hp2
  unfold fadeWeight
  split_ifs with h
  · rfl
  · rw [Real.smoothTransition.zero_of_nonpos, sub_zero]
    have h1 : Real.log (p.1 ^ 2) ≤ 2 * Real.log p.2 - 1 / p.2 :=
      (Real.log_le_iff_le_exp (by positivity)).2 (sub_nonneg.1 hp.le)
    have h2 : p.2 * (1 / p.2) = 1 := by field_simp
    nlinarith

theorem fadeWeight_eventuallyEq {s : ℝ} (hs : s ≠ 0) (σ : ℝ) :
    (fun p : ℝ × ℝ => fadeWeight p.1 p.2) =ᶠ[𝓝 (s, σ)] fun p =>
      1 - Real.smoothTransition (1 + p.2 * (Real.log (p.1 ^ 2) - 2 * Real.log p.2)) := by
  filter_upwards [continuousAt_fst.eventually_ne hs] with p hp
  exact if_neg hp

theorem contDiffAt_fadeWeight {s σ : ℝ} (hσ : 0 < σ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => fadeWeight p.1 p.2) (s, σ) := by
  rcases eq_or_ne s 0 with rfl | hs
  · exact contDiffAt_const.congr_of_eventuallyEq (fadeWeight_eventuallyEq_one hσ)
  · refine ContDiffAt.congr_of_eventuallyEq ?_ (fadeWeight_eventuallyEq hs σ)
    refine contDiffAt_const.sub (Real.smoothTransition.contDiffAt.comp _ ?_)
    exact contDiffAt_const.add (contDiffAt_snd.mul
      (((contDiffAt_fst.pow 2).log (pow_ne_zero 2 hs)).sub
        (contDiffAt_const.mul (contDiffAt_snd.log hσ.ne'))))

/-- The differential of the cut-off and its bounds. -/
theorem hasFDerivAt_fadeWeight (s : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ a p : ℝ, HasFDerivAt (fun q : ℝ × ℝ => fadeWeight q.1 q.2)
        (a • ContinuousLinearMap.fst ℝ ℝ ℝ + p • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, σ) ∧
      -(4 * σ) ≤ s * a ∧ s * a ≤ 0 ∧ |s * p| ≤ 8 * σ := by
  rcases eq_or_ne s 0 with rfl | hs
  · refine ⟨0, 0, ?_, by linarith, by simp, by simp [hσ.le]⟩
    simpa using (hasFDerivAt_const (1 : ℝ) ((0 : ℝ), σ)).congr_of_eventuallyEq
      (fadeWeight_eventuallyEq_one hσ)
  set l := Real.log (s ^ 2) - 2 * Real.log σ with hl
  set A := deriv Real.smoothTransition (1 + σ * l) with hA
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => Real.log (q.1 ^ 2) - 2 * Real.log q.2)
      ((2 / s) • ContinuousLinearMap.fst ℝ ℝ ℝ - (2 / σ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (s, σ) := by
    have ha := ((hasDerivAt_pow 2 s).log (by positivity)).comp_hasFDerivAt (s, σ)
      (f := Prod.fst) (hasFDerivAt_fst (𝕜 := ℝ) (p := (s, σ)))
    have hb := ((Real.hasDerivAt_log hσ.ne').const_mul 2).comp_hasFDerivAt (s, σ)
      (f := Prod.snd) (hasFDerivAt_snd (𝕜 := ℝ) (p := (s, σ)))
    refine (ha.sub hb).congr_fderiv ?_
    rw [show ((2 : ℕ) : ℝ) * s ^ (2 - 1) / s ^ 2 = 2 / s by field_simp; push_cast; ring,
      ← div_eq_mul_inv]
  have h2 : HasFDerivAt (fun q : ℝ × ℝ =>
      1 + q.2 * (Real.log (q.1 ^ 2) - 2 * Real.log q.2))
      ((σ * (2 / s)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (l - 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (s, σ) := by
    have := (hasFDerivAt_snd.fun_mul h1).const_add 1
    refine this.congr_fderiv ?_
    ext <;> simp [field]; ring
  have h3 := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    (1 + σ * l)).hasDerivAt.comp_hasFDerivAt (s, σ) h2
  refine ⟨-(A * (σ * (2 / s))), -(A * (l - 2)), ?_, ?_, ?_, ?_⟩
  · refine ((h3.const_sub 1).congr_of_eventuallyEq (fadeWeight_eventuallyEq hs σ)).congr_fderiv ?_
    ext <;> simp [A]
  · have hA2 := Real.deriv_smoothTransition_le_two (1 + σ * l)
    have : s * -(A * (σ * (2 / s))) = -(2 * σ * A) := by field_simp
    rw [this]
    nlinarith
  · have hA0 : 0 ≤ A := Real.smoothTransition.monotone.deriv_nonneg
    have : s * -(A * (σ * (2 / s))) = -(2 * σ * A) := by field_simp
    rw [this]
    nlinarith
  · by_cases hA0 : A = 0
    · simp [hA0, hσ.le]
    have hl0 : l ≤ 0 := by
      by_contra hlt
      refine hA0 ?_
      have : 1 < 1 + σ * l := by nlinarith [not_le.1 hlt]
      refine (Filter.EventuallyEq.deriv_eq ?_).trans (deriv_const _ 1)
      filter_upwards [Ioi_mem_nhds this] with y hy
        using Real.smoothTransition.one_of_one_le hy.le
    have habs : 0 < |s| := abs_pos.2 hs
    have hls : l = -(2 * Real.log (σ / |s|)) := by
      rw [hl, Real.log_pow, Real.log_div hσ.ne' habs.ne', Real.log_abs]
      push_cast
      ring
    have hsσ : |s| ≤ σ := by
      have : 0 ≤ Real.log (σ / |s|) := by linarith
      rw [← one_le_div habs]
      exact (Real.log_nonneg_iff (by positivity)).1 this
    have hkey : |s| * (2 * Real.log (σ / |s|)) ≤ 2 * σ := by
      have := mul_le_mul_of_nonneg_left (Real.log_le_self (show 0 ≤ σ / |s| by positivity))
        (show 0 ≤ 2 * |s| by positivity)
      have h' : 2 * |s| * (σ / |s|) = 2 * σ := by field_simp
      linarith
    have hA1 : |A| ≤ 2 := by
      rw [abs_of_nonneg Real.smoothTransition.monotone.deriv_nonneg]
      exact Real.deriv_smoothTransition_le_two _
    calc |s * -(A * (l - 2))| = |A| * (|s| * (2 - l)) := by
          rw [abs_mul, abs_neg, abs_mul, abs_of_nonpos (by linarith : l - 2 ≤ 0)]; ring
      _ ≤ 2 * (2 * σ + 2 * σ) := by
          have hl2 : |s| * (2 - l) ≤ 2 * σ + 2 * σ := by rw [hls]; nlinarith
          exact mul_le_mul hA1 hl2 (mul_nonneg habs.le (by linarith)) zero_le_two
      _ = 8 * σ := by ring

/-- Below positive bounds `b n` on the collars `1 - ‖u‖ ≤ 2 / 2 ^ n` of the open disc there is a
smooth positive width whose differential is below them as well. -/
theorem exists_fadeWidth {b : ℕ → ℝ} (hb : ∀ n, 0 < b n) :
    ∃ σ : ℂ → ℝ, ContDiffOn ℝ ∞ σ (ball 0 1) ∧ (∀ u ∈ ball (0 : ℂ) 1, 0 < σ u) ∧
      ∀ (n : ℕ), ∀ u ∈ ball (0 : ℂ) 1, 1 - ‖u‖ ≤ 2 / 2 ^ n →
        σ u ≤ b n ∧ ‖fderiv ℝ σ u‖ ≤ b n := by
  -- a continuous bound in `t = -log (1 - ‖u‖²)`
  set a : ℤ → ℝ := fun q =>
    (Finset.range (4 * q.natAbs + 9)).inf' (Finset.nonempty_range_iff.2 (by omega)) b with ha
  have ha0 : ∀ q, 0 < a q := fun q => by
    simp only [ha, Finset.lt_inf'_iff]
    exact fun n _ => hb n
  have hab : ∀ (q : ℤ) (n : ℕ), n < 4 * q.natAbs + 9 → a q ≤ b n := fun q n hn =>
    Finset.inf'_le _ (Finset.mem_range.2 hn)
  have hq : ∀ τ : ℝ, ∃ q : ℤ, 2 * (q : ℝ) < τ ∧ τ ≤ 2 * q + 2 := fun τ => by
    refine ⟨⌈τ / 2⌉ - 1, ?_, ?_⟩
    · have := Int.ceil_lt_add_one (τ / 2)
      push_cast
      linarith
    · have := Int.le_ceil (τ / 2)
      push_cast
      linarith
  have hstair : ∀ τ : ℝ, ∀ q : ℤ, 2 * (q : ℝ) < τ → τ ≤ 2 * q + 2 →
      min (a q) (a (q + 1)) ≤ Real.stair a τ ∧ Real.stair a τ ≤ max (a q) (a (q + 1)) := by
    intro τ q h1 h2
    have hval : Real.stair a τ = (1 - Real.smoothTransition (τ - 2 * q - 1)) * a q +
        Real.smoothTransition (τ - 2 * q - 1) * a (q + 1) := by
      rw [Real.stair_eq a h1.le (by linarith)]
      ring
    have h0 := Real.smoothTransition.nonneg (τ - 2 * q - 1)
    have h1' := Real.smoothTransition.le_one (τ - 2 * q - 1)
    rw [hval]
    constructor
    · nlinarith [min_le_left (a q) (a (q + 1)), min_le_right (a q) (a (q + 1))]
    · nlinarith [le_max_left (a q) (a (q + 1)), le_max_right (a q) (a (q + 1))]
  have hpos : ∀ τ : ℝ, 0 < Real.stair a τ := fun τ => by
    obtain ⟨q, h1, h2⟩ := hq τ
    exact (lt_min (ha0 _) (ha0 _)).trans_le (hstair τ q h1 h2).1
  obtain ⟨h, hh, hh0, hhm, hhd⟩ :=
    LineGerm.exists_contDiff_pos_le (m := fun τ => Real.stair a τ * Real.exp (-|τ|) / 2)
      (((Real.contDiff_stair a).continuous.mul (by fun_prop)).div_const 2)
      fun τ => by have := hpos τ; positivity
  have hsq : ∀ u ∈ ball (0 : ℂ) 1, 0 < 1 - ‖u‖ ^ 2 := fun u hu => by
    rw [mem_ball_zero_iff] at hu
    nlinarith [norm_nonneg u]
  refine ⟨fun u => h (-Real.log (1 - ‖u‖ ^ 2)), fun u hu => ?_, fun u _ => hh0 _,
    fun n u hu hn => ?_⟩
  · exact (hh.contDiffAt.comp u (((Real.contDiffAt_log.2 (hsq u hu).ne').comp u
      (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt)).neg)).contDiffWithinAt
  · set τ := -Real.log (1 - ‖u‖ ^ 2) with hτ
    have hu1 := mem_ball_zero_iff.1 hu
    have hτ0 : 0 ≤ τ := neg_nonneg.2 (Real.log_nonpos (hsq u hu).le (by nlinarith [norm_nonneg u]))
    have hexp : Real.exp (-τ) = 1 - ‖u‖ ^ 2 := by rw [hτ, neg_neg, Real.exp_log (hsq u hu)]
    obtain ⟨q, h1, h2⟩ := hq τ
    have hnq : (n : ℤ) ≤ 4 * (q + 1) + 2 := by
      have h' : (2 : ℝ) ^ n ≤ 4 * Real.exp τ := by
        have hle : 1 - ‖u‖ ^ 2 ≤ 2 * (1 - ‖u‖) := by nlinarith [norm_nonneg u]
        have hb2 : (1 - ‖u‖ ^ 2) * 2 ^ n ≤ 4 := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)).1 hn
          nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) n]
        rw [← hexp, Real.exp_neg] at hb2
        have := mul_le_mul_of_nonneg_left hb2 (Real.exp_pos τ).le
        rw [← mul_assoc, mul_inv_cancel₀ (Real.exp_pos τ).ne', one_mul] at this
        linarith
      have hlog := Real.log_le_log (by positivity) h'
      rw [Real.log_mul (by norm_num) (Real.exp_pos τ).ne', Real.log_exp, Real.log_pow,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hlog
      have hl2 := Real.log_two_gt_d9
      push_cast at hlog
      have : (n : ℝ) < 4 * (q + 1) + 3 := by
        rcases le_or_gt (n : ℝ) 2 with hn2 | hn2
        · have : (-1 : ℝ) < q + 1 := by linarith
          have h3 : (0 : ℤ) ≤ q + 1 := by
            have : ((-1 : ℤ) : ℝ) < ((q + 1 : ℤ) : ℝ) := by push_cast; linarith
            have := Int.cast_lt.1 this
            omega
          have : (0 : ℝ) ≤ ((q + 1 : ℤ) : ℝ) := by exact_mod_cast h3
          push_cast at this
          linarith
        · nlinarith [mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ Real.log 2 by linarith)
            (show (0 : ℝ) ≤ n - 2 by linarith)]
      have : ((n : ℤ) : ℝ) < ((4 * (q + 1) + 3 : ℤ) : ℝ) := by push_cast; exact this
      have := Int.cast_lt.1 this
      omega
    have hle : Real.stair a τ ≤ b n := (hstair τ q h1 h2).2.trans
      (max_le (hab q n (by omega)) (hab (q + 1) n (by omega)))
    have he1 : Real.exp (-|τ|) ≤ 1 := Real.exp_le_one_iff.2 (by simp)
    refine ⟨(hhm τ).trans (by nlinarith [hpos τ, Real.exp_pos (-|τ|)]), ?_⟩
    have hd := (hh.differentiable (by simp) τ).hasDerivAt.comp_hasFDerivAt u
      ((((hasFDerivAt_id u).norm_sq).const_sub 1).log (hsq u hu).ne').neg
    simp only [comp_def, Pi.neg_def, id] at hd
    rw [hd.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (hb n).le fun v => ?_
    have hinner : |(innerSL ℝ u) v| ≤ ‖v‖ := by
      rw [innerSL_apply_apply]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hu1.le)
    have hbound : |deriv h τ| ≤ Real.stair a τ * (1 - ‖u‖ ^ 2) / 2 := by
      have := hhd τ
      rwa [abs_of_nonneg hτ0, hexp] at this
    have hcalc : |deriv h τ| * ((1 - ‖u‖ ^ 2)⁻¹ * (2 * |(innerSL ℝ u) v|)) ≤ b n * ‖v‖ := by
      calc |deriv h τ| * ((1 - ‖u‖ ^ 2)⁻¹ * (2 * |(innerSL ℝ u) v|))
          ≤ Real.stair a τ * (1 - ‖u‖ ^ 2) / 2 * ((1 - ‖u‖ ^ 2)⁻¹ * (2 * ‖v‖)) :=
            mul_le_mul hbound (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 (hsq u hu).le))
              (mul_nonneg (inv_nonneg.2 (hsq u hu).le) (by positivity))
              ((abs_nonneg _).trans hbound)
        _ = Real.stair a τ * ‖v‖ := by field_simp [(hsq u hu).ne']
        _ ≤ b n * ‖v‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg v)
    refine le_of_eq_of_le ?_ hcalc
    simp only [smul_apply, neg_apply, smul_eq_mul, Real.norm_eq_abs,
      ContinuousLinearMap.coe_comp, comp_apply, ContinuousLinearMap.id_apply, abs_mul,
      abs_neg, abs_inv, abs_of_pos (hsq u hu), nsmul_eq_mul, Nat.cast_ofNat, abs_two]
