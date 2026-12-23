/-
Tests of the deformed limit of the coloured Jones polynomials.
-/
import Canon.ColoredJones.DeformedLimit
import Canon.ColoredJones.OfLink.Sanity
import Canon.Hyperbolic.FigureEightVolume.Sanity
import Canon.NumberTheory.IrrationalityMeasure.Sanity
import Canon.Lemmas.ColoredJones.DeformedRoot
import Canon.Lemmas.ColoredJones.LogAlong
import Canon.Lemmas.VolumeConjecture.IrrationalityMeasure

/-!
# Tests of the `u`-deformed limit of the coloured Jones polynomials

* The logarithm followed along a sequence `z` is a logarithm of `z N / z 0` as long as no term
  is zero (`exp_logAlong`); along `exp (N c)` with `|Im c| < π` it is `N c`, through all the
  turns of the argument (`logAlong_exp_mul`), so that this sequence has the limit `c`, which
  need not be real (`isLogLimit_exp_mul`); a sequence with zero terms for arbitrarily large `N`
  has no limit (`not_isLogLimit_of_frequently_eq_zero`, `not_isLogLimit_indicator_odd`).
* The real part of the `u`-deformed limit of a knot is the rate of growth of the absolute
  values of `J_N(K; exp ((u + 2πi)/N))` (`tendsto_log_norm_of_isDeformedLimit`); when the ratios
  `J_{N+1} / J_N` tend to `exp L` with `|Im L| < π` the limit is `L`
  (`isDeformedLimit_of_tendsto_div`); when the values are positive real numbers the limit is
  the real one, of the real logarithms (`isDeformedLimit_iff_of_pos`); there is at most one
  limit (`isDeformedLimit_unique`); isotopic knots have the same limits
  (`isDeformedLimit_iff_of_isotopic`).
* The unknot has the limit `0` for every `u` (`isDeformedLimit_unknot`); a limit of a torus
  knot `T(a, b)` with `a, b ≥ 2` for `u = 0` has real part `0`
  (`re_eq_zero_of_isDeformedLimit_torusKnot`).
* For the figure-eight knot and `u = 0` the limit is the volume `6 Λ(π/3) = 2.0298…` of the
  complement of the knot divided by `2π`, the volume conjecture for this knot
  (`isDeformedLimit_figureEight_zero`, `two_pi_mul_isDeformedLimit_figureEight_bounds`), so
  that `0` is not its limit (`not_isDeformedLimit_figureEight_zero`).  For `u = 2πi (a - 1)`
  with `a` near `1` irrational of finite irrationality measure a limit has real part the value
  at `y = π|a - 1|` of the volume function of the knot divided by `2πa`
  (`re_of_isDeformedLimit_figureEight`).  The knot being its own mirror image, the parameters
  `u = 2πi (a - 1)` and `u = 2πi (-a - 1)` give the same limits
  (`isDeformedLimit_figureEight_neg_iff`).  For `u = -2πi`, where `q = 1`, the limit is `0`
  (`isDeformedLimit_figureEight_neg_two_pi`).
-/

namespace ColoredJones

namespace DeformedLimitSanity

open scoped Manifold

open Filter Topology Real

/-! ### The logarithm followed along a sequence -/

/-- Property. As long as no term is zero, the logarithm followed along a sequence `z` is a
logarithm of `z N / z 0`. -/
theorem exp_logAlong {z : ℕ → ℂ} {N : ℕ} (h : ∀ M ≤ N, z M ≠ 0) :
    Complex.exp (IsDeformedLimit.logAlong z N) = z N / z 0 :=
  Complex.exp_sum_log_div h

/-- Value. Along the sequence `exp (N c)` with `|Im c| < π` the logarithm is `N c`: it follows
the argument of the terms through all the turns, where the principal logarithm of `exp (N c)`
has imaginary part in `(-π, π]`. -/
theorem logAlong_exp_mul {c : ℂ} (hc : |c.im| < π) (N : ℕ) :
    IsDeformedLimit.logAlong (fun M : ℕ => Complex.exp (M * c)) N = N * c :=
  Complex.sum_log_div_exp_mul hc N

/-- Value. The sequence `exp (N c)` with `|Im c| < π` has the limit `c`, which need not be
real. -/
theorem isLogLimit_exp_mul {c : ℂ} (hc : |c.im| < π) :
    IsDeformedLimit.IsLogLimit (fun N : ℕ => Complex.exp (N * c)) c := by
  refine ⟨Eventually.of_forall fun N => Complex.exp_ne_zero _, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  rw [logAlong_exp_mul hc, mul_div_cancel_left₀ c (Nat.cast_ne_zero.2 hN)]

/-- Non-example. A sequence with zero terms for arbitrarily large `N` has no limit, although
its logarithm followed along the sequence, in which a ratio with a zero term counts for nothing,
may converge after division by `N`. -/
theorem not_isLogLimit_of_frequently_eq_zero {z : ℕ → ℂ} (h : ∃ᶠ N : ℕ in atTop, z N = 0)
    (L : ℂ) : ¬ IsDeformedLimit.IsLogLimit z L := fun hL =>
  h (hL.1.mono fun _ hN => hN)

/-- Non-example. The sequence `0, 1, 0, 1, …` has no limit, and its logarithm followed along
the sequence is `0`. -/
theorem not_isLogLimit_indicator_odd :
    (∀ N : ℕ, IsDeformedLimit.logAlong (fun M : ℕ => if Even M then (0 : ℂ) else 1) N = 0) ∧
      ∀ L : ℂ, ¬ IsDeformedLimit.IsLogLimit (fun M : ℕ => if Even M then (0 : ℂ) else 1) L := by
  refine ⟨fun N => Finset.sum_eq_zero fun M _ => ?_, fun L => ?_⟩
  · by_cases hM : Even M
    · simp [hM]
    · have hM1 : Even (M + 1) := Nat.even_add_one.2 hM
      simp [hM, hM1]
  · refine not_isLogLimit_of_frequently_eq_zero ?_ L
    refine frequently_atTop.2 fun a => ⟨2 * a, by omega, ?_⟩
    simp

/-! ### The limit and the growth of the absolute values -/

/-- Property. The real part of the `u`-deformed limit of a knot `K` is the rate of growth of
the absolute values: `log |J_N(K; exp ((u + 2πi)/N))| / N` tends to it. -/
theorem tendsto_log_norm_of_isDeformedLimit
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {u L : ℂ}
    (h : IsDeformedLimit K u L) :
    Tendsto
      (fun N : ℕ =>
        Real.log ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
          (Units.mk0 (Complex.exp ((u + 2 * π * Complex.I) / N / 4)) (Complex.exp_ne_zero _))
          (ofLink K N)‖ / N)
      atTop (𝓝 L.re) :=
  Complex.tendsto_log_norm_of_tendsto_sum_log_div h.1 h.2

/-- Property. If the ratios `J_{N+1} / J_N` of the values `J_N = J_N(K; exp ((u + 2πi)/N))`
tend to `exp L` with `|Im L| < π`, then `L` is the `u`-deformed limit of `K`: the limit is the
complex number `L` with `J_N = exp (N L + o(N))` whose imaginary part is the rate at which the
argument of `J_N` turns. -/
theorem isDeformedLimit_of_tendsto_div
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {u L : ℂ}
    (hL : |L.im| < π)
    (h : Tendsto (fun N : ℕ => deformedValue K u (N + 1) / deformedValue K u N) atTop
      (𝓝 (Complex.exp L))) :
    IsDeformedLimit K u L :=
  Complex.tendsto_sum_log_div_of_tendsto_div hL h

/-- Property. When the values `J_N(K; exp ((u + 2πi)/N))` are positive real numbers `r N` for
all large `N`, a number `L` is the `u`-deformed limit of `K` if and only if it is real and
`log (r N) / N` tends to it: then the logarithm followed along `N` is the real logarithm up to
a constant. -/
theorem isDeformedLimit_iff_of_pos
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {u : ℂ}
    {r : ℕ → ℝ} (h : ∀ᶠ N : ℕ in atTop, deformedValue K u N = r N ∧ 0 < r N) (L : ℂ) :
    IsDeformedLimit K u L ↔
      L.im = 0 ∧ Tendsto (fun N : ℕ => Real.log (r N) / N) atTop (𝓝 L.re) := by
  have hne : ∀ᶠ N : ℕ in atTop, deformedValue K u N ≠ 0 := by
    filter_upwards [h] with N hN
    rw [hN.1]
    exact Complex.ofReal_ne_zero.2 hN.2.ne'
  rw [← Complex.tendsto_sum_log_div_iff_of_pos h L]
  exact ⟨fun hL => hL.2, fun hL => ⟨hne, hL⟩⟩

/-- Property. A knot has at most one `u`-deformed limit. -/
theorem isDeformedLimit_unique
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {u L L' : ℂ}
    (h : IsDeformedLimit K u L) (h' : IsDeformedLimit K u L') : L = L' :=
  tendsto_nhds_unique h.2 h'.2

/-- Property. Isotopic knots of the 3-sphere have the same `u`-deformed limits. -/
theorem isDeformedLimit_iff_of_isotopic
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : K.IsotopicB K') (u L : ℂ) : IsDeformedLimit K u L ↔ IsDeformedLimit K' u L := by
  have e : deformedValue K u = deformedValue K' u := funext fun N => by
    simp only [deformedValue, OfLinkSanity.ofLink_eq_of_isotopic h]
  rw [IsDeformedLimit, IsDeformedLimit, e]

/-! ### Knots whose polynomials do not grow -/

/-- Value. The unknot has the `u`-deformed limit `0` for every `u`: its polynomials are `1`. -/
theorem isDeformedLimit_unknot (u : ℂ) : IsDeformedLimit Knot.unknot.toSphere u 0 := by
  have hval : ∀ᶠ N : ℕ in atTop,
      deformedValue Knot.unknot.toSphere u N = ((1 : ℝ) : ℂ) ∧ (0 : ℝ) < 1 := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [deformedValue, OfLinkSanity.ofLink_unknot N hN, map_one, Complex.ofReal_one]
    exact ⟨rfl, one_pos⟩
  rw [isDeformedLimit_iff_of_pos hval]
  simp

/-- Value. For coprime `a, b ≥ 2` the limit for `u = 0` of a knot of the 3-sphere isotopic to
the torus knot `T(a, b)`, if there is one, has real part `0`: its coloured Jones polynomials do
not grow exponentially at `q = exp (2πi/N)`, as its complement has no hyperbolic piece. -/
theorem re_eq_zero_of_isDeformedLimit_torusKnot (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : Int.gcd (a : ℤ) (b : ℤ) = 1)
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB (Knot.torusKnot a b h)) {L : ℂ} (hL : IsDeformedLimit K 0 L) :
    L.re = 0 := by
  have key := (eventually_ne_zero_and_tendsto_ofLink_torusKnot a b ha hb h hK).2
  have h1 := tendsto_log_norm_of_isDeformedLimit hL
  simp only [zero_add] at h1
  exact tendsto_nhds_unique h1 key

/-! ### The figure-eight knot -/

/-- Value. For `u = 0` the values `J_N(K; exp (2πi/N))` of a knot of the 3-sphere isotopic to
the figure-eight knot are positive real numbers, and the knot has the limit `Vol / (2π)`, where
`Vol = 6 Λ(π/3)` is the volume of its complement: the volume conjecture for the figure-eight
knot. -/
theorem isDeformedLimit_figureEight_zero
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB Knot.figureEight.toSphere) :
    IsDeformedLimit K 0 ((6 * Hyperbolic.lobachevsky (π / 3) / (2 * π) : ℝ) : ℂ) :=
  tendsto_sum_log_div_figureEight_one hK (z := deformedValue K 0) fun N _ => by
    simp only [deformedValue, zero_add]

/-- Value. For a knot of the 3-sphere isotopic to the figure-eight knot, `2π` times the limit
for `u = 0` lies between `2.02986` and `2.02992`. -/
theorem two_pi_mul_isDeformedLimit_figureEight_bounds
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB Knot.figureEight.toSphere) {L : ℂ} (hL : IsDeformedLimit K 0 L) :
    L.im = 0 ∧ 2.02986 < 2 * π * L.re ∧ 2 * π * L.re < 2.02992 := by
  have hLe := isDeformedLimit_unique (isDeformedLimit_figureEight_zero hK) hL
  rw [← hLe, Complex.ofReal_im, Complex.ofReal_re,
    ← Hyperbolic.FigureEightVolumeSanity.figureEightVolume_zero]
  have hb := Hyperbolic.FigureEightVolumeSanity.figureEightVolume_zero_bounds
  have e : 2 * π * (Hyperbolic.figureEightVolume 0 / (2 * π)) = Hyperbolic.figureEightVolume 0 := by
    field_simp
  rw [e]
  exact ⟨rfl, hb⟩

/-- Non-example. The number `0` is not the limit of the figure-eight knot for `u = 0`: its
coloured Jones polynomials grow exponentially at `q = exp (2πi/N)`. -/
theorem not_isDeformedLimit_figureEight_zero :
    ¬ IsDeformedLimit Knot.figureEight.toSphere 0 0 := by
  intro h
  have hb := two_pi_mul_isDeformedLimit_figureEight_bounds (Knot.Link.IsotopicB.refl _) h
  norm_num at hb

/-- Value. For `|a - 1| ≤ 1/10`, with `a = 1` or `a` irrational of finite irrationality
measure, and `u = 2πi (a - 1)`, so that `q = exp (2πi a / N)`, the limit of a knot of the
3-sphere isotopic to the figure-eight knot, if there is one, has real part `Vol(y) / (2πa)`,
where `Vol(y)` is the volume function of the knot on its A-polynomial curve at
`y = π|a - 1|`. -/
theorem re_of_isDeformedLimit_figureEight
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB Knot.figureEight.toSphere) {a : ℝ} (ha : |a - 1| ≤ 1 / 10)
    (h : a = 1 ∨ Real.HasFiniteIrrationalityMeasure a) {L : ℂ}
    (hL : IsDeformedLimit K (2 * π * (a - 1) * Complex.I) L) :
    L.re = Hyperbolic.figureEightVolume (π * |a - 1|) / (2 * π * a) := by
  have h' : a = 1 ∨ (Irrational a ∧
      Tendsto (fun N : ℕ => Real.log |(N : ℝ) / a - round ((N : ℝ) / a)| / N) atTop (𝓝 0)) :=
    h.imp id fun hm => ⟨hm.1, VolumeConjecture.tendsto_log_abs_sub_round_div hm⟩
  have hθ : (2 * π * (a - 1) * Complex.I + 2 * π * Complex.I : ℂ) = 2 * π * a * Complex.I := by
    ring
  have key := (eventually_ne_zero_and_tendsto_ofLink_figureEight hK ha h' hθ).2
  exact tendsto_nhds_unique (tendsto_log_norm_of_isDeformedLimit hL) key

/-- Property. The figure-eight knot is its own mirror image, so that its polynomials have the
same values at `q` and at `q⁻¹`: for real `a ≠ 0` the parameters `u = 2πi (a - 1)` and
`u = 2πi (-a - 1)`, for which `q = exp (2πi a / N)` and `q = exp (-2πi a / N)`, give the same
limits to a knot of the 3-sphere isotopic to the figure-eight knot. -/
theorem isDeformedLimit_figureEight_neg_iff
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB Knot.figureEight.toSphere) {a : ℝ} (ha : a ≠ 0) (L : ℂ) :
    IsDeformedLimit K (2 * π * (a - 1) * Complex.I) L ↔
      IsDeformedLimit K (2 * π * (-a - 1) * Complex.I) L := by
  have hval : ∀ (b : ℝ), b ≠ 0 → ∀ N : ℕ, N ≠ 0 →
      deformedValue K (2 * π * (b - 1) * Complex.I) N =
        ((VolumeConjecture.figureEightSum b N : ℝ) : ℂ) := fun b hb N hN => by
    have e : (2 * π * (b - 1) * Complex.I + 2 * π * Complex.I : ℂ) / N / 4 =
        2 * π * Complex.I / (((N : ℝ) / b : ℝ) : ℂ) / 4 := by
      push_cast
      rw [div_div_eq_mul_div]
      ring
    simp only [deformedValue, e]
    exact VolumeConjecture.eval₂_ofLink_figureEight hK hb hN
  have e : deformedValue K (2 * π * (a - 1) * Complex.I) =
      deformedValue K (2 * π * (-a - 1) * Complex.I) := funext fun N => by
    rcases eq_or_ne N 0 with rfl | hN
    · simp [deformedValue]
    · have h2 := hval (-a) (neg_ne_zero.2 ha) N hN
      rw [VolumeConjecture.figureEightSum_neg] at h2
      push_cast at h2
      rw [hval a ha N hN, h2]
  rw [IsDeformedLimit, IsDeformedLimit, e]

/-- Value. For `u = -2πi`, where `q = exp (0 / N) = 1`, a knot of the 3-sphere isotopic to the
figure-eight knot has the limit `0`: its coloured Jones polynomials have the value `1` at
`q = 1`. -/
theorem isDeformedLimit_figureEight_neg_two_pi
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB Knot.figureEight.toSphere) :
    IsDeformedLimit K (-(2 * π * Complex.I)) 0 := by
  have hval : ∀ᶠ N : ℕ in atTop,
      deformedValue K (-(2 * π * Complex.I)) N = ((1 : ℝ) : ℂ) ∧ (0 : ℝ) < 1 := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    refine ⟨?_, one_pos⟩
    rw [Complex.ofReal_one]
    refine eval₂_ofLink_figureEight_eq_one hK (by omega) ?_
    simp
  rw [isDeformedLimit_iff_of_pos hval]
  simp

end DeformedLimitSanity

end ColoredJones
