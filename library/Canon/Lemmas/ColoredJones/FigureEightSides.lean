/-
The deformed limit of the figure-eight knot on either side of the imaginary axis.
-/
import Canon.Lemmas.ComplementaryLemmas.FigureEight.AxisGrowth
import Canon.Lemmas.ComplementaryLemmas.FigureEight.AxisLimit
import Canon.Lemmas.ColoredJones.FigureEightHalfPlane

/-!
# The deformed limit of the figure-eight knot on either side of the imaginary axis

The values of the coloured Jones polynomials of the figure-eight knot at `q = exp ((u + 2πi) / N)`
and at the mirror image `-ū` of `u` in the imaginary axis are complex conjugate.  So the deformed
limit on the left of the axis, near the origin, is given by that on the right.  At the
numbers `iy` of the axis for which `1 + y / 2π` is irrational of finite irrationality measure it
continues the right side for `y ≥ 0` and the left side for `y < 0`.

## Main results

* `ComplementaryLemmas.FigureEight.conj_term`: the terms of Habiro's sum at `-ū` and at `u` are complex
  conjugate.
* `ComplementaryLemmas.FigureEight.isLogLimit_habiroSum_imaginary`: the deformed limit on the axis.
* `ComplementaryLemmas.FigureEight.exists_isLogLimit_habiroSum`: the deformed limit for small `u`.
* `ComplementaryLemmas.FigureEight.hasDerivWithinAt_zero_of_isLogLimit`: `u + 2πi` times the limit has at
  `0` the derivative `πi` from the right and `-πi` from the left.
-/

open Complex Filter Topology ComplexConjugate
open scoped Real

namespace ComplementaryLemmas.FigureEight

open ColoredJones.IsDeformedLimit (IsLogLimit)

/-- The terms of Habiro's sum at `-ū` and at `u` are complex conjugate. -/
theorem conj_term (u : ℂ) (N j : ℕ) : conj (term (-conj u) N j) = term u N j := by
  rw [term, term, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h : conj (angle (-conj u) * ((i + 1 : ℕ) / N)) = -(angle u * ((i + 1 : ℕ) / N)) := by
    simp only [angle, map_mul, map_add, map_neg, map_div₀, conj_conj, conj_I, conj_ofReal,
      map_natCast, map_ofNat]
    ring
  simp only [factor, map_sub, map_add, ← exp_conj, map_neg, h, conj_conj, neg_neg]
  ring

/-- For small `u` with `Re u > 0` the sums over the first `N` terms of Habiro's sum grow as
`√N exp (N L)`, where `u + 2πi` times the rate `L` is a holomorphic function of `u`. -/
theorem exists_tendsto_sum_term_of_re_pos : ∃ ε > 0, ∃ G G' : ℂ → ℂ,
    (∀ u, ‖u‖ < ε → HasDerivAt G (G' u) u) ∧
    G 0 = ((6 * Hyperbolic.lobachevsky (π / 3) : ℝ) : ℂ) * I ∧ G' 0 = π * I ∧
    (∀ u, ‖u‖ < ε → exp (G' u) + exp (-G' u) = (2 * cosh u) ^ 2 - 2 * cosh u - 4) ∧
    (∀ v : ℝ, |v| < ε → G (v * I) = growth (v * I)) ∧
    ∀ u : ℂ, ‖u‖ < ε → 0 < u.re → |(G u / angle u).im| < π ∧ ∃ γ ≠ 0,
      Tendsto (fun N : ℕ => (∑ k ∈ Finset.range N, term u N k) /
        ((√N : ℝ) * exp (N * (G u / angle u)))) atTop (𝓝 γ) := by
  obtain ⟨ε₁, hε₁, G, hG, hG0, hGu, hGv⟩ := exists_potential_mul_I
  obtain ⟨ε₂, hε₂, h2⟩ := exists_tendsto_sum_term
  have h4 : ContinuousAt (fun u => G u / angle u) 0 :=
    (hG 0 (by simpa using hε₁)).continuousAt.div (by unfold angle; fun_prop)
      (by simp [angle, Real.pi_ne_zero])
  have h5 : (G 0 / angle 0).im = 0 := by
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have h6 : G 0 / angle 0 = ((3 * Hyperbolic.lobachevsky (π / 3) / π : ℝ) : ℂ) := by
      rw [hG0, angle]
      push_cast
      field_simp
      ring
    rw [h6, ofReal_im]
  obtain ⟨ε₃, hε₃, h3⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_exp_growthSlope.and
    (((continuous_im.tendsto _).comp h4.tendsto).abs.eventually_lt_const (u := π)
      (by simpa only [h5, abs_zero] using Real.pi_pos)))
  refine ⟨min ε₁ (min ε₂ ε₃), by positivity, G, growthSlope,
    fun u hu => hG u (hu.trans_le (min_le_left _ _)), hG0, growthSlope_zero, fun u hu => ?_,
    fun v hv => hGv v (hv.trans_le (min_le_left _ _)), fun u hu hu0 => ?_⟩
  · exact (h3 u (mem_ball_zero_iff.2 (hu.trans_le ((min_le_right _ _).trans (min_le_right _ _))))).1
  simp only [lt_min_iff] at hu
  obtain ⟨γ, hγ, hlim⟩ := h2 u hu.2.1 hu0
  have hL : termRate u (saddle u) = G u / angle u := by rw [termRate_saddle hu0, hGu u hu.1 hu0]
  rw [hL] at hlim
  exact ⟨(h3 u (mem_ball_zero_iff.2 hu.2.2)).2, γ, hγ, hlim⟩

/-- The value of the `N`-th coloured Jones polynomial of the figure-eight knot at
`q = exp ((u + 2πi) / N)`: Habiro's sum over `j < N` of
`q^{jN} ∏_{k = 1}^{j} (1 - q^{-N-k}) (1 - q^{-N+k})`. -/
noncomputable def habiroSum (u : ℂ) (N : ℕ) : ℂ :=
  ∑ j ∈ Finset.range N, exp ((u + 2 * π * I) / N) ^ (j * N) *
    ∏ k ∈ Finset.Icc 1 j, (1 - exp ((u + 2 * π * I) / N) ^ (-(N : ℤ) - k)) *
      (1 - exp ((u + 2 * π * I) / N) ^ (-(N : ℤ) + k))

/-- On the imaginary axis the values of the coloured Jones polynomials are real. -/
theorem habiroSum_mul_I {a y : ℝ} (hy : y = 2 * π * (a - 1)) {N : ℕ} (hN : N ≠ 0) :
    habiroSum (y * I) N = (VolumeConjecture.figureEightSum a N : ℂ) := by
  rw [habiroSum, VolumeConjecture.figureEightSum, ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← angle, exp_pow_mul_prod_eq_term _ hN, term, VolumeConjecture.figureEightProd, ofReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 : angle (y * I) * ((i + 1 : ℕ) / N) = ((2 * π * a * (i + 1 : ℕ) / N : ℝ) : ℂ) * I := by
    rw [angle, hy]
    push_cast
    ring
  have h2 : Real.cos y = Real.cos (2 * π * a) := by
    rw [hy, mul_sub, mul_one, Real.cos_sub_two_pi]
  rw [factor, VolumeConjecture.figureEightFactor, h1, ← h2]
  push_cast
  rw [two_cos, two_cos]
  ring_nf

/-- **The deformed limit of the figure-eight knot on the imaginary axis.**  For `|a - 1| ≤ 1/10`,
with `a = 1` or `a` irrational of finite irrationality measure, and `u = 2πi (a - 1)` the limit of
`log S_N / N`, for the values `S_N` of the coloured Jones polynomials and the logarithm followed
along `N`, has the real part `Vol(π|a - 1|) / (2πa)` and the imaginary part `π|a - 1| / a`. -/
theorem isLogLimit_habiroSum_imaginary {a : ℝ} (ha : |a - 1| ≤ 1 / 10)
    (h : a = 1 ∨ Real.HasFiniteIrrationalityMeasure a) :
    IsLogLimit (habiroSum (2 * π * (a - 1) * I))
      ((Hyperbolic.figureEightVolume (π * |a - 1|) / (2 * π * a) : ℝ) +
        ((|a - 1| / a : ℝ) : ℂ) * (π * I)) := by
  convert isLogLimit_figureEightSum ha h using 1
  funext N
  rcases eq_or_ne N 0 with rfl | hN
  · simp [habiroSum, VolumeConjecture.figureEightSum]
  · rw [← habiroSum_mul_I rfl hN]
    push_cast
    rfl

/-- At `u = 2πi (a - 1)` the number `u + 2πi` times the limit is `i Vol(π|a - 1|) - 2π² |a - 1|`. -/
theorem exists_isLogLimit_habiroSum_imaginary {a : ℝ} (ha : |a - 1| ≤ 1 / 10)
    (h : a = 1 ∨ Real.HasFiniteIrrationalityMeasure a) :
    ∃ L, IsLogLimit (habiroSum (2 * π * (a - 1) * I)) L ∧
      (2 * π * (a - 1) * I + 2 * π * I) * L =
        Hyperbolic.figureEightVolume (π * |a - 1|) * I - 2 * π ^ 2 * |a - 1| := by
  refine ⟨_, isLogLimit_habiroSum_imaginary ha h, ?_⟩
  have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 fun h => by
    rw [h] at ha
    norm_num at ha
  have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp
  linear_combination (2 * π ^ 2 * (|a - 1| : ℝ) * a : ℂ) * I_sq

/-- **The deformed limit of the figure-eight knot.**  Near the origin there is a holomorphic
function `G` with `G 0 = 6 i Λ(π/3)`, `i` times the volume of the complement of the knot, and
`G' 0 = πi`, such that for small `u` the number `u + 2πi` times the limit of `log S_N / N`, for the
values `S_N` of the coloured Jones polynomials and the logarithm followed along `N`, is `G u` on the
right of the imaginary axis and minus the complex conjugate of `G (-ū)` on the left.  At the origin
and at the numbers `iy` of the axis for which `1 + y / 2π` is irrational of finite irrationality
measure, it is as on the right for `y ≥ 0` and as on the left for `y < 0`.  The exponential `ℓ` of
the derivative of `G` solves `ℓ + 1/ℓ = X² - X - 4` for `X = 2 cosh u`, the equation of the
A-polynomial of the knot. -/
theorem exists_isLogLimit_habiroSum : ∃ ε > 0, ∃ G G' : ℂ → ℂ,
    (∀ u, ‖u‖ < ε → HasDerivAt G (G' u) u) ∧
    G 0 = ((6 * Hyperbolic.lobachevsky (π / 3) : ℝ) : ℂ) * I ∧ G' 0 = π * I ∧
    (∀ u, ‖u‖ < ε → exp (G' u) + exp (-G' u) = (2 * cosh u) ^ 2 - 2 * cosh u - 4) ∧
    ∀ u : ℂ, ‖u‖ < ε →
      (u.re = 0 → u = 0 ∨ Real.HasFiniteIrrationalityMeasure (1 + u.im / (2 * π))) →
      (0 < u.re ∨ u.re = 0 ∧ 0 ≤ u.im →
        ∃ L, IsLogLimit (habiroSum u) L ∧ (u + 2 * π * I) * L = G u) ∧
      (u.re < 0 ∨ u.re = 0 ∧ u.im < 0 →
        ∃ L, IsLogLimit (habiroSum u) L ∧ (u + 2 * π * I) * L = -conj (G (-conj u))) := by
  obtain ⟨ε, hε, G, G', h1, h2, h3, h4, h6, h5⟩ := exists_tendsto_sum_term_of_re_pos
  refine ⟨min ε (1 / 2), by positivity, G, G', fun u hu => h1 u (hu.trans_le (min_le_left _ _)), h2,
    h3, fun u hu => h4 u (hu.trans_le (min_le_left _ _)), fun u hu' ha => ?_⟩
  have hu := hu'.trans_le (min_le_left _ _)
  have hne : u.re ≠ 0 → angle u ≠ 0 := fun hw h => hw (by simpa [angle] using congrArg re h)
  have key : ∀ L γ : ℂ, γ ≠ 0 → |L.im| < π →
      Tendsto (fun N : ℕ => (∑ k ∈ Finset.range N, term u N k) / ((√N : ℝ) * exp (N * L))) atTop
        (𝓝 γ) → IsLogLimit (habiroSum u) L := by
    intro L γ hγ hL hlim
    refine Complex.tendsto_sum_log_div_of_tendsto_div hL
      (tendsto_div_of_tendsto hγ (hlim.congr' ?_))
    filter_upwards [eventually_ne_atTop 0] with N hN
    exact congrArg (· / _)
      (Finset.sum_congr rfl fun j _ => (exp_pow_mul_prod_eq_term u hN j).symm)
  -- the imaginary axis
  have axis : ∀ y : ℝ, u = y * I → ∃ L, IsLogLimit (habiroSum u) L ∧
      (u + 2 * π * I) * L = if 0 ≤ y then G u else -conj (G u) := by
    rintro y rfl
    have hπ := Real.pi_gt_three
    have hy : |y| < min ε (1 / 2) := by simpa using hu'
    have hy1 := hy.trans_le (min_le_right _ _)
    set a := 1 + y / (2 * π) with hadef
    have hay : 2 * (π * |a - 1|) = |y| := by
      rw [hadef, add_sub_cancel_left, abs_div, abs_of_pos (by positivity : 0 < 2 * π)]
      field_simp
    have ha1 : |a - 1| ≤ 1 / 10 := by nlinarith [abs_nonneg (a - 1)]
    have ha2 : a = 1 ∨ Real.HasFiniteIrrationalityMeasure a := by
      have h := ha (by simp)
      simp only [mul_eq_zero, ofReal_eq_zero, I_ne_zero, or_false, im_ofReal_mul, I_im,
        mul_one] at h
      exact h.imp (fun h => by rw [hadef, h, zero_div, add_zero]) id
    obtain ⟨L, hL, hL'⟩ := exists_isLogLimit_habiroSum_imaginary ha1 ha2
    have hya : (y * I : ℂ) = 2 * π * (a - 1) * I := by
      have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      rw [hadef]
      push_cast
      field_simp
      ring
    rw [← hya] at hL hL'
    refine ⟨L, hL, hL'.trans ?_⟩
    have h9 := h6 y (hy.trans_le (min_le_left _ _))
    have h10 : Real.arccos (Real.cos y - 1 / 2) / 2 = VolumeConjecture.figureEightAngle a := by
      rw [VolumeConjecture.figureEightAngle, hay, Real.cos_abs]
    rw [growth_mul_I (by linarith), h10] at h9
    have hd : (2 * π * (|a - 1| : ℝ) : ℂ) = (|y| : ℝ) := by
      rw [← hay]
      push_cast
      ring
    rw [h9, VolumeConjecture.figureEightVolume_eq_lobachevsky_figureEightAngle ha1,
      show π * |a - 1| = |y| / 2 by linarith]
    split_ifs with h0
    · rw [abs_of_nonneg h0] at hd ⊢
      push_cast
      linear_combination -(π : ℂ) * hd
    · rw [abs_of_neg (not_le.1 h0)] at hd ⊢
      simp only [map_add, map_neg, map_mul, conj_ofReal, conj_I, neg_div, sub_neg_eq_add,
        ← sub_eq_add_neg]
      push_cast at hd ⊢
      linear_combination -(π : ℂ) * hd
  refine ⟨?_, ?_⟩
  · rintro (hu0 | ⟨hu0, hu1⟩)
    · obtain ⟨hL, γ, hγ, hlim⟩ := h5 u hu hu0
      exact ⟨_, key _ γ hγ hL hlim, mul_div_cancel₀ _ (hne hu0.ne')⟩
    · have h := axis u.im (Complex.ext (by simp [hu0]) (by simp))
      rwa [if_pos hu1] at h
  · rintro (hu0 | ⟨hu0, hu1⟩)
    · obtain ⟨hL, γ, hγ, hlim⟩ := h5 (-conj u) (by rwa [norm_neg, norm_conj]) (by simpa using hu0)
      have ha : conj (angle (-conj u)) = -angle u := by
        simp only [angle, map_mul, map_add, map_neg, conj_conj, conj_I, conj_ofReal, map_ofNat]
        ring
      have hc : conj (G (-conj u) / angle (-conj u)) = -conj (G (-conj u)) / angle u := by
        rw [map_div₀, ha, div_neg, neg_div]
      refine ⟨_, key _ (conj γ) ((map_ne_zero _).2 hγ) (by rwa [conj_im, abs_neg]) ?_,
        (congrArg _ hc).trans (mul_div_cancel₀ _ (hne hu0.ne))⟩
      refine ((continuous_conj.tendsto γ).comp hlim).congr fun N => ?_
      simp only [Function.comp_apply, map_div₀, map_sum, conj_term, map_mul, conj_ofReal,
        ← exp_conj, map_natCast]
    · have h := axis u.im (Complex.ext (by simp [hu0]) (by simp))
      rw [if_neg (not_le.2 hu1)] at h
      rwa [show -conj u = u from Complex.ext (by simp [hu0]) (by simp)]

/-- Every number of a closed half-plane is a limit of numbers of the open half-plane, so that a
derivative along the open half-plane is unique. -/
theorem uniqueDiffWithinAt_halfPlane (u : ℂ) :
    (0 ≤ u.re → UniqueDiffWithinAt ℂ {w : ℂ | 0 < w.re} u) ∧
      (u.re ≤ 0 → UniqueDiffWithinAt ℂ {w : ℂ | w.re < 0} u) := by
  have key : ∀ (S : Set ℂ) (s : ℝ), s ≠ 0 → (∀ t : ℝ, 0 < t → u + t * s ∈ S) →
      UniqueDiffWithinAt ℂ S u := by
    intro S s hs h
    refine uniqueDiffWithinAt_iff_accPt.2 (accPt_iff_frequently.2 ?_)
    have hc : Tendsto (fun t : ℝ => u + t * s) (𝓝[>] 0) (𝓝 u) := by
      have h1 : Continuous fun t : ℝ => u + t * s := by fun_prop
      simpa using (h1.tendsto 0).mono_left nhdsWithin_le_nhds
    refine hc.frequently (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine ⟨fun h0 => ?_, h t ht⟩
    have h1 : (t * s : ℂ) = 0 := by linear_combination h0
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact ne_of_gt ht (Complex.ofReal_eq_zero.1 h2)
    · exact hs (Complex.ofReal_eq_zero.1 h2)
  refine ⟨fun hu => key _ 1 one_ne_zero fun t ht => ?_,
    fun hu => key _ (-1) (neg_ne_zero.2 one_ne_zero) fun t ht => ?_⟩
  · show 0 < (u + t * ((1 : ℝ) : ℂ)).re
    simp
    linarith
  · show (u + t * ((-1 : ℝ) : ℂ)).re < 0
    simp
    linarith

/-- The derivative of the mirror image of a holomorphic function in the imaginary axis. -/
theorem hasDerivAt_mirror {G : ℂ → ℂ} {d u : ℂ} (h : HasDerivAt G d (-conj u)) :
    HasDerivAt (fun w => -conj (G (-conj w))) (conj d) u := by
  have h1 : HasDerivAt (fun w => G (-w)) (-d) (conj u) := by
    have h2 := h.comp (conj u) (hasDerivAt_neg (conj u))
    rwa [mul_neg, mul_one] at h2
  have h3 := h1.conj_conj.neg
  rw [conj_conj, map_neg, neg_neg] at h3
  exact h3

/-- **The derivative at `0` from either side.**  A function `H` that is `u + 2πi` times the deformed
limit of the figure-eight knot wherever the limit exists has at `0` the derivative `πi` along the
open right half-plane and the derivative `-πi` along the open left half-plane. -/
theorem hasDerivWithinAt_zero_of_isLogLimit {H : ℂ → ℂ}
    (hH : ∀ u L : ℂ, IsLogLimit (habiroSum u) L → H u = (u + 2 * π * I) * L) :
    HasDerivWithinAt H (π * I) {w | 0 < w.re} 0 ∧
      HasDerivWithinAt H (-(π * I)) {w | w.re < 0} 0 := by
  obtain ⟨ε, hε, G, G', h1, h2, h3, -, h5⟩ := exists_isLogLimit_habiroSum
  have hball : ∀ᶠ w : ℂ in 𝓝 0, ‖w‖ < ε := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hε] with w hw using mem_ball_zero_iff.1 hw
  have h0 : H 0 = G 0 := by
    rw [h2, hH 0 ((6 * Hyperbolic.lobachevsky (π / 3) / (2 * π) : ℝ) : ℂ)
      (ColoredJones.isLogLimit_figureEight_sum_prod_one (zero_add _))]
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    field_simp
    ring
  have hG := h1 0 (by simpa using hε)
  rw [h3] at hG
  constructor
  · refine hG.hasDerivWithinAt.congr_of_eventuallyEq ?_ h0
    filter_upwards [mem_nhdsWithin_of_mem_nhds hball, self_mem_nhdsWithin] with w hw hw0
    obtain ⟨L, hL, hL'⟩ := (h5 w hw fun h => absurd h (ne_of_gt hw0)).1 (Or.inl hw0)
    rw [hH w L hL, hL']
  · have hG' : HasDerivAt (fun w => -conj (G (-conj w))) (-(π * I)) 0 := by
      have h := hasDerivAt_mirror (G := G) (u := 0) (d := π * I) (by rwa [map_zero, neg_zero])
      rwa [map_mul, conj_ofReal, conj_I, mul_neg] at h
    refine hG'.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds hball, self_mem_nhdsWithin] with w hw hw0
      obtain ⟨L, hL, hL'⟩ := (h5 w hw fun h => absurd h (ne_of_lt hw0)).2 (Or.inl hw0)
      rw [hH w L hL, hL']
    · rw [h0, map_zero, neg_zero, h2, map_mul, conj_ofReal, conj_I, mul_neg, neg_neg]

end ComplementaryLemmas.FigureEight
