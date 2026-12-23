/-
The logarithm of a sequence of complex numbers followed along the sequence.
-/
import Canon.Lemmas.ColoredJones.DeformedRoot
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The logarithm followed along a sequence

For a sequence `z` of complex numbers, the sum of the principal logarithms of the ratios
`z (M + 1) / z M` for `M < N` is a logarithm of `z N / z 0` as long as no term is zero: the
logarithm of the sequence followed along it.  Its real part is `log |z N|` up to a constant, so
that a limit of this sum divided by `N` has the rate of growth of `|z N|` as its real part; for
positive real terms it is the real logarithm up to a constant; and when the ratios tend to
`exp L` with `|Im L| < π`, the sum divided by `N` tends to `L`.

## Main results

* `Complex.exp_sum_log_div`: the sum is a logarithm of `z N / z 0`.
* `Complex.sum_log_div_exp_mul`: along `exp (N c)` with `|Im c| < π` the sum is `N c`.
* `Complex.tendsto_log_norm_of_tendsto_sum_log_div`: the real part of a limit of the sum divided
  by `N` is the limit of `log |z N| / N`.
* `Complex.tendsto_sum_log_div_iff_of_pos`: for positive real terms `r N` the sum divided by `N`
  tends to `L` if and only if `L` is real and `log (r N) / N` tends to `L`.
* `Complex.tendsto_sum_log_div_of_tendsto_div`: if `z (N + 1) / z N` tends to `exp L` with
  `|Im L| < π`, the sum divided by `N` tends to `L`.
* `VolumeConjecture.figureEightSum_one_pos`, `VolumeConjecture.figureEightSum_neg`: the values
  of the coloured Jones polynomials of the figure-eight knot at `q = exp (2πi / N)` are
  positive, and those at `q = exp (2πi a / N)` and `q = exp (-2πi a / N)` are equal.
* `ColoredJones.tendsto_sum_log_div_figureEight_one`: the volume conjecture for the
  figure-eight knot, with the logarithm followed along `N`.
-/

open Filter Topology

namespace Complex

/-- As long as no term is zero, the sum of the principal logarithms of the ratios of consecutive
terms of a sequence `z` is a logarithm of `z N / z 0`. -/
theorem exp_sum_log_div {z : ℕ → ℂ} {N : ℕ} (h : ∀ M ≤ N, z M ≠ 0) :
    Complex.exp (∑ M ∈ Finset.range N, Complex.log (z (M + 1) / z M)) = z N / z 0 := by
  induction N with
  | zero => simp [div_self (h 0 le_rfl)]
  | succ N ih =>
    have hN : z N ≠ 0 := h N (Nat.le_succ N)
    have hN1 : z (N + 1) ≠ 0 := h (N + 1) le_rfl
    rw [Finset.sum_range_succ, Complex.exp_add, ih fun M hM => h M (hM.trans (Nat.le_succ N)),
      Complex.exp_log (div_ne_zero hN1 hN)]
    field_simp

/-- Along the sequence `exp (N c)` with `|Im c| < π`, the sum of the principal logarithms of the
ratios of consecutive terms is `N c`. -/
theorem sum_log_div_exp_mul {c : ℂ} (hc : |c.im| < Real.pi) (N : ℕ) :
    ∑ M ∈ Finset.range N,
        Complex.log (Complex.exp (((M + 1 : ℕ) : ℂ) * c) / Complex.exp ((M : ℂ) * c)) =
      N * c := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hc
  have hterm : ∀ M : ℕ, Complex.log (Complex.exp (((M + 1 : ℕ) : ℂ) * c) /
      Complex.exp ((M : ℂ) * c)) = c := fun M => by
    rw [← Complex.exp_sub]
    have e : ((M + 1 : ℕ) : ℂ) * c - (M : ℂ) * c = c := by
      push_cast
      ring
    rw [e, Complex.log_exp h1 h2.le]
  rw [Finset.sum_congr rfl fun M _ => hterm M, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]

/-- Past the last zero term of a sequence `z`, the real part of the sum of the principal
logarithms of the ratios of consecutive terms is `log |z N|` up to a constant. -/
theorem re_sum_log_div {z : ℕ → ℂ} {N₀ N : ℕ} (h : ∀ M, N₀ ≤ M → z M ≠ 0) (hN : N₀ ≤ N) :
    (∑ M ∈ Finset.range N, Complex.log (z (M + 1) / z M)).re =
      (∑ M ∈ Finset.range N₀, Complex.log (z (M + 1) / z M)).re +
        (Real.log ‖z N‖ - Real.log ‖z N₀‖) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    have h1 : ‖z N‖ ≠ 0 := norm_ne_zero_iff.2 (h N hN)
    have h2 : ‖z (N + 1)‖ ≠ 0 := norm_ne_zero_iff.2 (h (N + 1) (hN.trans (Nat.le_succ N)))
    rw [Finset.sum_range_succ, Complex.add_re, ih, Complex.log_re, norm_div, Real.log_div h2 h1]
    ring

/-- Once the terms of a sequence `z` are positive real numbers `r N`, the sum of the principal
logarithms of the ratios of consecutive terms is `log (r N)` up to a constant. -/
theorem sum_log_div_of_pos {z : ℕ → ℂ} {r : ℕ → ℝ} {N₀ N : ℕ} (hz : ∀ M, N₀ ≤ M → z M = r M)
    (hr : ∀ M, N₀ ≤ M → 0 < r M) (hN : N₀ ≤ N) :
    ∑ M ∈ Finset.range N, Complex.log (z (M + 1) / z M) =
      ∑ M ∈ Finset.range N₀, Complex.log (z (M + 1) / z M) +
        ((Real.log (r N) - Real.log (r N₀) : ℝ) : ℂ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    have h1 := hr N hN
    have h2 := hr (N + 1) (hN.trans (Nat.le_succ N))
    rw [Finset.sum_range_succ, ih, hz N hN, hz (N + 1) (hN.trans (Nat.le_succ N)),
      ← Complex.ofReal_div, ← Complex.ofReal_log (div_pos h2 h1).le, Real.log_div h2.ne' h1.ne']
    push_cast
    ring

/-- If the terms of a sequence `z` are not zero for all large `N` and the sum of the principal
logarithms of the ratios of consecutive terms, divided by `N`, tends to `L`, then
`log |z N| / N` tends to the real part of `L`. -/
theorem tendsto_log_norm_of_tendsto_sum_log_div {z : ℕ → ℂ} {L : ℂ}
    (hne : ∀ᶠ N : ℕ in atTop, z N ≠ 0)
    (h : Tendsto (fun N : ℕ => (∑ M ∈ Finset.range N, Complex.log (z (M + 1) / z M)) / N) atTop
      (𝓝 L)) :
    Tendsto (fun N : ℕ => Real.log ‖z N‖ / N) atTop (𝓝 L.re) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hne
  have h1 : Tendsto (fun N : ℕ =>
      ((∑ M ∈ Finset.range N, Complex.log (z (M + 1) / z M)) / N).re) atTop (𝓝 L.re) :=
    (Complex.continuous_re.tendsto L).comp h
  have h2 : Tendsto (fun N : ℕ =>
      ((∑ M ∈ Finset.range N₀, Complex.log (z (M + 1) / z M)).re - Real.log ‖z N₀‖) / (N : ℝ))
      atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have h3 := h1.sub h2
  rw [sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop N₀] with N hN
  rw [Complex.div_natCast_re, re_sum_log_div hN₀ hN]
  ring

/-- For a sequence `z` whose terms are positive real numbers `r N` for all large `N`, the sum of
the principal logarithms of the ratios of consecutive terms, divided by `N`, tends to `L` if and
only if `L` is real and `log (r N) / N` tends to it. -/
theorem tendsto_sum_log_div_iff_of_pos {z : ℕ → ℂ} {r : ℕ → ℝ}
    (h : ∀ᶠ N : ℕ in atTop, z N = r N ∧ 0 < r N) (L : ℂ) :
    Tendsto (fun N : ℕ => (∑ M ∈ Finset.range N, Complex.log (z (M + 1) / z M)) / N) atTop
        (𝓝 L) ↔
      L.im = 0 ∧ Tendsto (fun N : ℕ => Real.log (r N) / N) atTop (𝓝 L.re) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 h
  have hval : ∀ᶠ N : ℕ in atTop,
      (∑ M ∈ Finset.range N, Complex.log (z (M + 1) / z M)) / N =
        (∑ M ∈ Finset.range N₀, Complex.log (z (M + 1) / z M) - (Real.log (r N₀) : ℝ)) / N +
          ((Real.log (r N) / N : ℝ) : ℂ) := by
    filter_upwards [eventually_ge_atTop N₀] with N hN
    rw [sum_log_div_of_pos (fun M hM => (hN₀ M hM).1) (fun M hM => (hN₀ M hM).2) hN]
    push_cast
    ring
  have hc : Tendsto (fun N : ℕ =>
      (∑ M ∈ Finset.range N₀, Complex.log (z (M + 1) / z M) - (Real.log (r N₀) : ℝ)) / (N : ℂ))
      atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  constructor
  · intro hL
    have h1 : Tendsto (fun N : ℕ => ((Real.log (r N) / N : ℝ) : ℂ)) atTop (𝓝 L) := by
      have h2 := (hL.congr' hval).sub hc
      simpa using h2
    have hre := (Complex.continuous_re.tendsto L).comp h1
    have him := (Complex.continuous_im.tendsto L).comp h1
    simp only [Function.comp_def, Complex.ofReal_re, Complex.ofReal_im] at hre him
    exact ⟨tendsto_nhds_unique him tendsto_const_nhds, hre⟩
  · rintro ⟨him, hre⟩
    have hL : L = ((L.re : ℝ) : ℂ) := Complex.ext rfl (by simp [him])
    have h1 : Tendsto (fun N : ℕ => ((Real.log (r N) / N : ℝ) : ℂ)) atTop (𝓝 L) := by
      rw [hL]
      exact (Complex.continuous_ofReal.tendsto _).comp hre
    have h2 := hc.add h1
    rw [zero_add] at h2
    exact h2.congr' (hval.mono fun N hN => hN.symm)

/-- If the ratios `z (N + 1) / z N` of a sequence tend to `exp L` with `|Im L| < π`, then the
terms are not zero for all large `N`, and the sum of the principal logarithms of the ratios of
consecutive terms, divided by `N`, tends to `L`. -/
theorem tendsto_sum_log_div_of_tendsto_div {z : ℕ → ℂ} {L : ℂ} (hL : |L.im| < Real.pi)
    (h : Tendsto (fun N : ℕ => z (N + 1) / z N) atTop (𝓝 (Complex.exp L))) :
    (∀ᶠ N : ℕ in atTop, z N ≠ 0) ∧
      Tendsto (fun N : ℕ => (∑ M ∈ Finset.range N, Complex.log (z (M + 1) / z M)) / N) atTop
        (𝓝 L) := by
  have hne : ∀ᶠ N : ℕ in atTop, z N ≠ 0 := by
    have h0 : ∀ᶠ N : ℕ in atTop, z (N + 1) / z N ≠ 0 :=
      h.eventually_ne (Complex.exp_ne_zero L)
    filter_upwards [h0] with N hN hz
    rw [hz, div_zero] at hN
    exact hN rfl
  refine ⟨hne, ?_⟩
  obtain ⟨h1, h2⟩ := abs_lt.1 hL
  have hslit : Complex.exp L ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨?_, Complex.exp_ne_zero L⟩
    rw [← Complex.log_im, Complex.log_exp h1 h2.le]
    exact h2.ne
  have hlog : Tendsto (fun N : ℕ => Complex.log (z (N + 1) / z N)) atTop (𝓝 L) := by
    have := (continuousAt_clog hslit).tendsto.comp h
    rwa [Complex.log_exp h1 h2.le] at this
  have hces := hlog.cesaro_smul
  refine hces.congr fun N => ?_
  rw [Complex.real_smul]
  push_cast
  rw [div_eq_inv_mul]

end Complex

namespace VolumeConjecture

/-- The value `figureEightSum 1 N` of the `N`-th coloured Jones polynomial of the figure-eight
knot at `q = exp (2πi / N)` is positive: it is a sum of products of the numbers
`2 - 2 cos (2πi / N)`, with first term `1`. -/
theorem figureEightSum_one_pos {N : ℕ} (hN : N ≠ 0) : 0 < figureEightSum 1 N := by
  have hnn : ∀ k ∈ Finset.range N, 0 ≤ figureEightProd 1 N k := fun k _ =>
    Finset.prod_nonneg fun i _ => by
      rw [figureEightFactor, mul_one, Real.cos_two_pi]
      linarith [Real.cos_le_one (2 * Real.pi * (↑(i + 1) : ℝ) / N)]
  have h0 : figureEightProd 1 N 0 ≤ figureEightSum 1 N :=
    Finset.single_le_sum hnn (Finset.mem_range.2 (Nat.pos_of_ne_zero hN))
  have h1 : figureEightProd 1 N 0 = 1 := by simp [figureEightProd]
  linarith

/-- The values of the coloured Jones polynomials of the figure-eight knot at
`q = exp (2πi a / N)` and at `q = exp (-2πi a / N)` are equal: the knot is its own mirror
image. -/
theorem figureEightSum_neg (a : ℝ) (N : ℕ) : figureEightSum (-a) N = figureEightSum a N := by
  have h : ∀ i : ℕ, figureEightFactor (-a) N i = figureEightFactor a N i := fun i => by
    rw [figureEightFactor, figureEightFactor, mul_neg, Real.cos_neg, neg_mul, neg_div,
      Real.cos_neg]
  simp only [figureEightSum, figureEightProd, h]

end VolumeConjecture

namespace ColoredJones

open scoped Manifold

/-- **The volume conjecture for the figure-eight knot, with the logarithm followed along
`N`.**  Let `z N` be the value at `q = exp (2πi / N)` of the `N`-th coloured Jones polynomial of
a knot of the 3-sphere isotopic to the figure-eight knot.  These values are positive, and the
sum of the principal logarithms of the ratios `z (M + 1) / z M` for `M < N`, divided by `N`,
tends to `6 Λ(π/3) / (2π)`, where `6 Λ(π/3)` is the volume of the complement of the knot. -/
theorem tendsto_sum_log_div_figureEight_one
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB Knot.figureEight.toSphere) {z : ℕ → ℂ}
    (hz : ∀ N : ℕ, N ≠ 0 → z N = LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
      (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _))
      (ofLink K N)) :
    (∀ᶠ N : ℕ in atTop, z N ≠ 0) ∧
      Tendsto (fun N : ℕ => (∑ M ∈ Finset.range N, Complex.log (z (M + 1) / z M)) / N) atTop
        (𝓝 ((6 * Hyperbolic.lobachevsky (Real.pi / 3) / (2 * Real.pi) : ℝ) : ℂ)) := by
  have hval : ∀ N : ℕ, N ≠ 0 → z N = ((VolumeConjecture.figureEightSum 1 N : ℝ) : ℂ) :=
    fun N hN => by
      have e : (2 * Real.pi * Complex.I / N / 4 : ℂ) =
          2 * Real.pi * Complex.I / (((N : ℝ) / 1 : ℝ) : ℂ) / 4 := by
        push_cast
        rw [div_one]
      rw [hz N hN]
      simp only [e]
      exact VolumeConjecture.eval₂_ofLink_figureEight hK one_ne_zero hN
  have hpos : ∀ᶠ N : ℕ in atTop, z N = ((VolumeConjecture.figureEightSum 1 N : ℝ) : ℂ) ∧
      0 < VolumeConjecture.figureEightSum 1 N := by
    filter_upwards [eventually_ne_atTop 0] with N hN
    exact ⟨hval N hN, VolumeConjecture.figureEightSum_one_pos hN⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [hpos] with N hN
    rw [hN.1]
    exact Complex.ofReal_ne_zero.2 hN.2.ne'
  · rw [Complex.tendsto_sum_log_div_iff_of_pos hpos]
    refine ⟨Complex.ofReal_im _, ?_⟩
    rw [Complex.ofReal_re]
    refine (eventually_ne_zero_and_tendsto_ofLink_figureEight_one hK).2.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with N hN
    rw [← hz N hN, hval N hN, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (VolumeConjecture.figureEightSum_one_pos hN)]

end ColoredJones
