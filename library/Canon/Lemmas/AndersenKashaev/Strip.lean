import Canon.Lemmas.AndersenKashaev.Continuation
import Canon.Lemmas.StateIntegral.Inversion

/-!
# The quantum dilogarithm on its strip, for every parameter

For every parameter with positive real part the continuation agrees on the whole strip of width
`re (b + b⁻¹)` with the exponential of the line integral.  So the symmetry in `b`, both functional
equations and the inversion relation hold there.

## Main results

* `AndersenKashaev.faddeevPhiC_eq_exp_faddeevPhiLog`
* `AndersenKashaev.faddeevPhiC_inv_of_re_pos`
* `AndersenKashaev.exp_faddeevPhiLog_mul_neg`
-/

open MeasureTheory Filter Topology Complex
open scoped Real

noncomputable section

namespace AndersenKashaev

/-- For a real parameter the default line gives the integral of a real parameter. -/
theorem faddeevPhiLog_ofReal {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : |z.im| < (r + r⁻¹) / 2) :
    faddeevPhiLog (r : ℂ) z = StateIntegral.phiLog r z := by
  have hb' : 0 < (r : ℂ).re := by simpa using hr
  obtain ⟨d0, hd⟩ := isHeight_default hb'
  have hm : 0 < min r r⁻¹ := lt_min hr (inv_pos.2 hr)
  have hc : IsHeight (r : ℂ) (π * min r r⁻¹ / 2) := by
    refine ⟨by positivity, ?_, ?_⟩ <;>
      rw [abs_of_pos (by positivity : (0 : ℝ) < π * min r r⁻¹ / 2)] <;>
      simp only [← ofReal_inv, ofReal_re]
    · nlinarith [Real.pi_pos, min_le_left r r⁻¹]
    · nlinarith [Real.pi_pos, min_le_right r r⁻¹]
  refine (integral_kernel_height_eq hb' hd d0 hc (by positivity) ?_).trans rfl
  rwa [width, ← ofReal_inv, ofReal_re, ofReal_re]

/-- The period of the continuation has positive real part, at most half the width of the strip,
and is `b` or `b⁻¹`. -/
theorem faddeevPeriod_spec {b : ℂ} (hb : 0 < b.re) :
    0 < (faddeevPeriod b).re ∧ 2 * (faddeevPeriod b).re ≤ width b ∧
      (faddeevPeriod b).re + (faddeevPeriod b)⁻¹.re = width b ∧
      ∀ z, faddeevPhiLog (faddeevPeriod b) z = faddeevPhiLog b z := by
  rw [faddeevPeriod, width]
  split_ifs with h
  · exact ⟨hb, by linarith, rfl, fun z => rfl⟩
  · exact ⟨inv_re_pos hb, by linarith [not_le.1 h], by rw [inv_inv, add_comm],
      faddeevPhiLog_inv b⟩

/-- The functional equation iterated along the upper half of the strip. -/
theorem exp_faddeevPhiLog_upper {β : ℂ} (hβ : 0 < β.re) {z : ℂ}
    (hz : z.im < (β.re + β⁻¹.re) / 2) :
    ∀ n : ℕ, (n : ℝ) * β.re ≤ z.im →
      exp (faddeevPhiLog β (z - n * β * I)) = exp (faddeevPhiLog β z) *
        ∏ j ∈ Finset.range n, (1 + exp (2 * π * β * (z - (j + 1 / 2) * β * I))) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro hn
    rw [Nat.cast_succ] at hn
    have hn' : (n : ℝ) * β.re ≤ z.im := by nlinarith
    have hn0 : 0 ≤ (n : ℝ) * β.re := by positivity
    set w : ℂ := z - ((n : ℂ) + 1 / 2) * β * I with hw
    have him : w.im = z.im - ((n : ℝ) + 1 / 2) * β.re := by simp [hw]
    have h : |w.im| < β⁻¹.re / 2 := by
      rw [him, abs_lt]
      constructor <;> linarith [inv_re_pos hβ]
    have e := exp_faddeevPhiLog_sub_half hβ h
    rw [show w - β / 2 * I = z - ((n + 1 : ℕ) : ℂ) * β * I by rw [hw]; push_cast; ring,
      show w + β / 2 * I = z - (n : ℂ) * β * I by rw [hw]; ring] at e
    rw [Finset.prod_range_succ, e, ih hn']
    ring

/-- The functional equation iterated along the lower half of the strip. -/
theorem exp_faddeevPhiLog_lower {β : ℂ} (hβ : 0 < β.re) {z : ℂ}
    (hz : -z.im < (β.re + β⁻¹.re) / 2) :
    ∀ n : ℕ, (n : ℝ) * β.re ≤ -z.im →
      exp (faddeevPhiLog β z) = exp (faddeevPhiLog β (z + n * β * I)) *
        ∏ j ∈ Finset.range n, (1 + exp (2 * π * β * (z + (j + 1 / 2) * β * I))) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro hn
    rw [Nat.cast_succ] at hn
    have hn' : (n : ℝ) * β.re ≤ -z.im := by nlinarith
    have hn0 : 0 ≤ (n : ℝ) * β.re := by positivity
    set w : ℂ := z + ((n : ℂ) + 1 / 2) * β * I with hw
    have him : w.im = z.im + ((n : ℝ) + 1 / 2) * β.re := by simp [hw]
    have h : |w.im| < β⁻¹.re / 2 := by
      rw [him, abs_lt]
      constructor <;> linarith [inv_re_pos hβ]
    have e := exp_faddeevPhiLog_sub_half hβ h
    rw [show w + β / 2 * I = z + ((n + 1 : ℕ) : ℂ) * β * I by rw [hw]; push_cast; ring,
      show w - β / 2 * I = z + (n : ℂ) * β * I by rw [hw]; ring] at e
    rw [Finset.prod_range_succ, ih hn', e]
    ring

/-- For every parameter with positive real part the quantum dilogarithm is the exponential of the
line integral on the whole strip. -/
theorem faddeevPhiC_eq_exp_faddeevPhiLog {b z : ℂ} (hb : 0 < b.re) (hz : |z.im| < width b / 2) :
    faddeevPhiC b z = exp (faddeevPhiLog b z) := by
  obtain ⟨hp, -, hsum, hlog⟩ := faddeevPeriod_spec hb
  set β := faddeevPeriod b with hβ
  set n : ℕ := ⌊|z.im| / β.re⌋₊ with hn
  have hle : (n : ℝ) * β.re ≤ |z.im| :=
    (le_div_iff₀ hp).1 (Nat.floor_le (by positivity))
  simp only [faddeevPhiC, if_neg hb.le.not_gt, if_neg hb.not_ge, ← hβ, ← hn]
  rcases le_or_gt 0 z.im with h0 | h0
  · rw [abs_of_nonneg h0] at hz hle
    have e := exp_faddeevPhiLog_upper hp (z := z) (by linarith) n hle
    rw [hlog, hlog] at e
    rw [if_pos h0, e, mul_div_assoc, div_self, mul_one]
    intro h
    rw [h, mul_zero] at e
    exact exp_ne_zero _ e
  · rw [abs_of_neg h0] at hz hle
    have e := exp_faddeevPhiLog_lower hp (z := z) (by linarith) n hle
    rw [hlog, hlog] at e
    rw [if_neg h0.not_ge, e]

/-- Inverting a parameter with positive real part does not change the quantum dilogarithm. -/
theorem faddeevPhiC_inv_of_re_pos {b : ℂ} (hb : 0 < b.re) (z : ℂ) :
    faddeevPhiC b⁻¹ z = faddeevPhiC b z := by
  by_cases hre : b⁻¹.re = b.re
  · refine faddeevPhiC_inv_apply hb (Or.inr ?_) z
    have hne : normSq b ≠ 0 := normSq_eq_zero.not.2 (ne_zero_of_re_pos hb)
    rw [inv_re, div_eq_iff hne] at hre
    exact mul_left_cancel₀ hb.ne' (by linarith)
  · have hb' := inv_re_pos hb
    have hp : faddeevPeriod b⁻¹ = faddeevPeriod b := by
      simp only [faddeevPeriod, inv_inv]
      split_ifs with h1 h2 h2
      · exact absurd (le_antisymm h1 h2) hre
      · rfl
      · rfl
      · exact absurd (le_of_not_ge h1) h2
    simp only [faddeevPhiC, hp, faddeevPhiLog_inv, hb.not_ge, hb'.not_ge, hb.le.not_gt,
      hb'.le.not_gt, if_false]

/-- Both functional equations hold within the strip, for every parameter with positive real
part. -/
theorem faddeevPhiC_sub_half {b z : ℂ} (hb : 0 < b.re) :
    (|z.im| < b⁻¹.re / 2 → faddeevPhiC b (z - b / 2 * I) =
      (1 + exp (2 * π * b * z)) * faddeevPhiC b (z + b / 2 * I)) ∧
    (|z.im| < b.re / 2 → faddeevPhiC b (z - b⁻¹ / 2 * I) =
      (1 + exp (2 * π * b⁻¹ * z)) * faddeevPhiC b (z + b⁻¹ / 2 * I)) := by
  have key : ∀ a : ℂ, 0 < a.re → |z.im| < a⁻¹.re / 2 → faddeevPhiC a (z - a / 2 * I) =
      (1 + exp (2 * π * a * z)) * faddeevPhiC a (z + a / 2 * I) := fun a ha h => by
    obtain ⟨h1, h2⟩ := abs_lt.1 h
    rw [faddeevPhiC_eq_exp_faddeevPhiLog ha, faddeevPhiC_eq_exp_faddeevPhiLog ha,
      exp_faddeevPhiLog_sub_half ha h] <;>
      simp [width, abs_lt, -inv_re] <;> constructor <;> linarith
  refine ⟨key b hb, fun h => ?_⟩
  have e := key b⁻¹ (inv_re_pos hb) (by rwa [inv_inv])
  rwa [faddeevPhiC_inv_of_re_pos hb, faddeevPhiC_inv_of_re_pos hb] at e

/-- The inversion relation on the real line, for every parameter with positive real part. -/
theorem exp_faddeevPhiLog_mul_neg {b : ℂ} (hb : 0 < b.re) (x : ℝ) :
    exp (faddeevPhiLog b x) * exp (faddeevPhiLog b (-x : ℂ)) =
      exp (π * I * (b ^ 2 + (b ^ 2)⁻¹) / 12) * exp (π * I * (x : ℂ) ^ 2) := by
  set U : Set ℂ := {a | 0 < a.re}
  set D : ℂ → ℂ := fun a => exp (faddeevPhiLog a x) * exp (faddeevPhiLog a (-x : ℂ)) -
    exp (π * I * (a ^ 2 + (a ^ 2)⁻¹) / 12) * exp (π * I * (x : ℂ) ^ 2) with hD
  suffices D b = 0 from sub_eq_zero.1 this
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have han : AnalyticOnNhd ℂ D U := by
    refine DifferentiableOn.analyticOnNhd (fun a ha => DifferentiableAt.differentiableWithinAt ?_)
      hU
    have ha2 : a ^ 2 ≠ 0 := pow_ne_zero _ (ne_zero_of_re_pos ha)
    refine DifferentiableAt.sub (DifferentiableAt.mul
      (differentiableAt_faddeevPhiLog (ζ := fun _ => (x : ℂ)) ha (by fun_prop)
        (by simpa using width_pos ha)).cexp
      (differentiableAt_faddeevPhiLog (ζ := fun _ => (-x : ℂ)) ha (by fun_prop)
        (by simpa using width_pos ha)).cexp) ?_
    fun_prop (disch := assumption)
  refine han.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 1) (by simp [U]) ?_ hb
  refine (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩ : Tendsto (fun r : ℝ => ((1 + r : ℝ) : ℂ))
    (𝓝[>] 0) (𝓝[≠] (1 : ℂ))).frequently ?_
  · exact ((by fun_prop : Continuous fun r : ℝ => ((1 + r : ℝ) : ℂ)).tendsto' 0 1
      (by simp)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr
    simpa using (ne_of_gt (show (0 : ℝ) < r from hr))
  · refine (eventually_mem_nhdsWithin.mono fun r hr => ?_).frequently
    have hr0 : (0 : ℝ) < 1 + r := add_pos one_pos hr
    have hz : |(x : ℂ).im| < ((1 + r) + (1 + r)⁻¹) / 2 := by
      simp only [ofReal_im, abs_zero]; positivity
    have hz' : |(-x : ℂ).im| < ((1 + r) + (1 + r)⁻¹) / 2 := by simpa using hz
    simp only [hD]
    rw [faddeevPhiLog_ofReal hr0 hz, faddeevPhiLog_ofReal hr0 hz', sub_eq_zero]
    have e := StateIntegral.faddeevPhi_mul_neg hr0 hz
    rwa [StateIntegral.faddeevPhi_eq hr0 hz, StateIntegral.faddeevPhi_eq hr0 hz'] at e

/-- The inversion relation of the quantum dilogarithm on the real line. -/
theorem faddeevPhiC_mul_neg {b : ℂ} (hb : 0 < b.re) (x : ℝ) :
    faddeevPhiC b x * faddeevPhiC b (-x : ℂ) =
      exp (π * I * (b ^ 2 + (b ^ 2)⁻¹) / 12) * exp (π * I * (x : ℂ) ^ 2) := by
  have hw := width_pos hb
  rw [faddeevPhiC_eq_exp_faddeevPhiLog hb (by simpa using hw),
    faddeevPhiC_eq_exp_faddeevPhiLog hb (by simpa using hw)]
  exact exp_faddeevPhiLog_mul_neg hb x

end AndersenKashaev

end
