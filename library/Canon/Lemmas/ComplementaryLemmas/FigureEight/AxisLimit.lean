import Canon.ColoredJones.DeformedLimit
import Canon.Lemmas.ComplementaryLemmas.FigureEight.SumSign
import Canon.Lemmas.VolumeConjecture.FigureEightGrowth
import Canon.Lemmas.VolumeConjecture.FigureEightLimit
import Canon.Lemmas.VolumeConjecture.IrrationalityMeasure
import Canon.Lemmas.VolumeConjecture.LimitValue

/-!
# The growth of Habiro's sum for the figure-eight knot on the imaginary axis

For a real number `a` near `1`, equal to `1` or irrational of finite irrationality measure, the
values `S_N` of the coloured Jones polynomials of the figure-eight knot at `q = exp (2πi a / N)` are
real.  Their absolute values grow with the volume function of the knot, and their signs change
`|a - 1| N / a` times up to `N`.  So the limit of `log S_N / N`, with the logarithm followed along
`N`, has the imaginary part `π |a - 1| / a`.

## Main results

* `ComplementaryLemmas.FigureEight.isLogLimit_of_sign`: the logarithm followed along a sequence of real
  numbers.
* `ComplementaryLemmas.FigureEight.isLogLimit_figureEightSum`: the limit of `log S_N / N`.
-/

open Complex Filter Topology
open scoped Real

namespace ComplementaryLemmas.FigureEight

open ColoredJones.IsDeformedLimit (IsLogLimit logAlong)
open Hyperbolic (lobachevsky)
open VolumeConjecture

/-- The logarithm followed along a sequence of real numbers with the signs `(-1) ^ m N`, where `m`
grows by at most `1` at each step: its imaginary part is `π m N` up to a constant. -/
theorem isLogLimit_of_sign {r : ℕ → ℝ} {m : ℕ → ℕ} {x μ : ℝ}
    (hr : ∀ᶠ N in atTop, 0 < (-1) ^ m N * r N)
    (hm : ∀ N, m (N + 1) = m N ∨ m (N + 1) = m N + 1)
    (hx : Tendsto (fun N : ℕ => Real.log |r N| / N) atTop (𝓝 x))
    (hμ : Tendsto (fun N : ℕ => (m N : ℝ) / N) atTop (𝓝 μ)) :
    IsLogLimit (fun N => (r N : ℂ)) (x + μ * (π * I)) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hr
  have hne : ∀ N, N₀ ≤ N → r N ≠ 0 := fun N hN h => by simpa [h] using hN₀ N hN
  have hu : ∀ N : ℕ, (-1 : ℝ) ^ m N ≠ 0 := fun N => pow_ne_zero _ (by norm_num)
  have key : ∀ N, N₀ ≤ N → logAlong (fun N => (r N : ℂ)) N = logAlong (fun N => (r N : ℂ)) N₀ +
      (((Real.log |r N| - Real.log |r N₀| : ℝ) : ℂ) + ((m N : ℂ) - m N₀) * (π * I)) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ N hN ih =>
      have h1 : Complex.log ((r (N + 1) : ℂ) / r N) =
          ((Real.log |r (N + 1)| - Real.log |r N| : ℝ) : ℂ) +
            ((m (N + 1) : ℂ) - m N) * (π * I) := by
        rw [← ofReal_div, Complex.log, norm_real, Real.norm_eq_abs, abs_div,
          Real.log_div (abs_ne_zero.2 (hne _ (hN.trans N.le_succ))) (abs_ne_zero.2 (hne _ hN))]
        congr 1
        have h2 := div_pos (hN₀ (N + 1) (hN.trans N.le_succ)) (hN₀ N hN)
        rcases hm N with h | h
        · rw [h, mul_div_mul_left _ _ (hu N)] at h2
          rw [arg_ofReal_of_nonneg h2.le, h]
          simp
        · rw [h, pow_succ, mul_neg_one, neg_mul, neg_div, mul_div_mul_left _ _ (hu N)] at h2
          rw [arg_ofReal_of_neg (neg_pos.1 h2), h]
          push_cast
          ring
      have h3 : logAlong (fun N => (r N : ℂ)) (N + 1) = logAlong (fun N => (r N : ℂ)) N +
          Complex.log ((r (N + 1) : ℂ) / r N) := Finset.sum_range_succ _ _
      rw [h3, ih, h1]
      push_cast
      ring
  refine ⟨eventually_atTop.2 ⟨N₀, fun N hN => ofReal_ne_zero.2 (hne N hN)⟩, ?_⟩
  have h3 := ((tendsto_const_div_atTop_nhds_zero_nat (logAlong (fun N => (r N : ℂ)) N₀ -
    (Real.log |r N₀| : ℝ) - m N₀ * (π * I))).add ((continuous_ofReal.tendsto x).comp hx)).add
      (((continuous_ofReal.tendsto μ).comp hμ).mul_const (π * I))
  rw [zero_add] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop N₀] with N hN
  rw [key N hN]
  simp only [Function.comp_apply]
  push_cast
  ring

/-- **The deformed limit on the imaginary axis.**  For `|a - 1| ≤ 1/10`, with `a = 1` or `a`
irrational of finite irrationality measure, the limit of `log S_N / N` has the real part
`Vol(π|a - 1|) / (2πa)` and the imaginary part `π|a - 1| / a`. -/
theorem isLogLimit_figureEightSum {a : ℝ} (ha : |a - 1| ≤ 1 / 10)
    (h : a = 1 ∨ Real.HasFiniteIrrationalityMeasure a) :
    IsLogLimit (fun N => (figureEightSum a N : ℂ))
      ((Hyperbolic.figureEightVolume (π * |a - 1|) / (2 * π * a) : ℝ) +
        ((|a - 1| / a : ℝ) : ℂ) * (π * I)) := by
  have hπ := Real.pi_pos
  have ha0 : 0 < a := by
    have := (abs_le.1 ha).1
    linarith
  have hpa : 0 < π * a := mul_pos hπ ha0
  have hV := figureEightVolume_eq_lobachevsky_figureEightAngle ha
  set L := lobachevsky (figureEightAngle a + π * |a - 1|) +
    lobachevsky (figureEightAngle a - π * |a - 1|)
  have hpos : 0 < L := by
    have := figureEightVolume_pos_of_abs_sub_one_le ha
    linarith
  have hP := tendsto_log_abs_figureEightProd ha
    (h.imp id fun hm => ⟨hm.1, tendsto_log_abs_sub_round_div hm⟩)
  have hS := (figureEightSum_growth ha hpos hP).2
  have hc0 : 0 ≤ |a - 1| / a := by positivity
  have hc1 : |a - 1| / a < 1 := by
    rw [div_lt_one ha0]
    linarith [(abs_le.1 ha).1]
  refine isLogLimit_of_sign (m := fun N => ⌊|a - 1| / a * N⌋₊) ?_ (fun N => ?_) ?_
    ((tendsto_nat_floor_mul_div_atTop hc0).comp tendsto_natCast_atTop_atTop)
  · filter_upwards [hP.eventually_const_lt (half_lt_self hpos), eventually_ge_atTop 27,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * (π * a) / L)] with N h1 h2 h3
    have hN0 : (0 : ℝ) < N := by
      have : (27 : ℝ) ≤ N := by exact_mod_cast h2
      linarith
    have h4 := neg_one_pow_mul_figureEightSum_pos ha h2 (by
      by_contra h5
      have h6 : Real.log |figureEightProd a N
          (figureEightIndex a N)| ≤ 1 := by
        rcases (abs_nonneg (figureEightProd a N
          (figureEightIndex a N))).eq_or_lt with h0 | h0
        · rw [← h0, Real.log_zero]
          exact zero_le_one
        · have := Real.log_le_sub_one_of_pos h0
          linarith
      have h7 : π * a / N * Real.log |figureEightProd a N
          (figureEightIndex a N)| ≤ π * a / N * 1 :=
        mul_le_mul_of_nonneg_left h6 (by positivity)
      rw [div_le_iff₀ hpos] at h3
      have h8 : π * a / N * 1 ≤ L / 2 := by
        rw [mul_one, div_le_iff₀ hN0]
        linarith
      linarith)
    have e : π * |a - 1| / (π * a / N) = |a - 1| / a * N := by field_simp
    rwa [e] at h4
  · have h1 : ⌊|a - 1| / a * N⌋₊ ≤ ⌊|a - 1| / a * (N + 1 : ℕ)⌋₊ :=
      Nat.floor_le_floor (mul_le_mul_of_nonneg_left (by simp) hc0)
    have h2 : ⌊|a - 1| / a * (N + 1 : ℕ)⌋₊ ≤ ⌊|a - 1| / a * N⌋₊ + 1 := by
      rw [← Nat.floor_add_one (by positivity)]
      refine Nat.floor_le_floor ?_
      push_cast
      linarith
    omega
  · have h1 := hS.div_const (π * a)
    rw [hV, mul_assoc, mul_div_mul_left _ _ two_ne_zero]
    refine h1.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with N hN
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
    field_simp

end ComplementaryLemmas.FigureEight
