import Canon.Lemmas.ColoredJones.TorusKnotLimit
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.VolumeConjecture.FigureEightGrowth
import Canon.Lemmas.VolumeConjecture.FigureEightLimit
import Canon.Lemmas.VolumeConjecture.FigureEightValue
import Canon.Lemmas.VolumeConjecture.LimitValue

/-!
# The growth of the coloured Jones polynomials at deformed roots of unity

The logarithm of a sequence of complex numbers, divided by the index, converges exactly when
the logarithm of the absolute values, divided by the index, does, and the limit is real.  This
file states in this form what is known on the values of the coloured Jones polynomials of a knot
of the 3-sphere at `q = exp (θ/N)`, that is at `T = exp (θ/(4N))`.

## Main results

* `Complex.tendsto_log_div_natCast_iff`: `log (z N) / N → L` if and only if `L` is real and
  `log |z N| / N → L`.
* `ColoredJones.norm_eval₂_exp_conj`: the values of a Laurent polynomial with integer
  coefficients at `exp c` and at `exp c̄` have the same absolute value.
* `ColoredJones.eval₂_ofLink_figureEight_eq_one`: the `M`-th coloured Jones polynomial of the
  figure-eight knot has the value `1` where `q ^ M = q`.
* `ColoredJones.eventually_ne_zero_and_tendsto_ofLink_figureEight`: the growth of the coloured Jones
  polynomials of the figure-eight knot at `q = exp (2πi a / N)`, for `a` near `1`.
* `ColoredJones.eventually_ne_zero_and_tendsto_ofLink_figureEight_one`: the case `a = 1`, the
  volume conjecture for the figure-eight knot.
* `ColoredJones.eventually_ne_zero_and_tendsto_ofLink_torusKnot`: the coloured Jones polynomials
  of a positive torus knot do not grow exponentially at `q = exp (2πi / N)`.
-/

open scoped Manifold

open Filter Topology LaurentPolynomial

/-- For a sequence `z` of complex numbers, `log (z N) / N` tends to `L` if and only if `L` is
real and `log |z N| / N` tends to `L`: the imaginary part of the principal logarithm is
bounded. -/
theorem Complex.tendsto_log_div_natCast_iff (z : ℕ → ℂ) (L : ℂ) :
    Tendsto (fun N : ℕ => Complex.log (z N) / N) atTop (𝓝 L) ↔
      L.im = 0 ∧ Tendsto (fun N : ℕ => Real.log ‖z N‖ / N) atTop (𝓝 L.re) := by
  have hre : ∀ N : ℕ, (Complex.log (z N) / N).re = Real.log ‖z N‖ / N := fun N => by
    rw [Complex.div_natCast_re, Complex.log_re]
  have him : ∀ N : ℕ, (Complex.log (z N) / N).im = Complex.arg (z N) / N := fun N => by
    rw [Complex.div_natCast_im, Complex.log_im]
  have harg : Tendsto (fun N : ℕ => Complex.arg (z N) / N) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun N : ℕ => Real.pi / N) (fun N => ?_)
      (tendsto_const_div_atTop_nhds_zero_nat Real.pi)
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (Complex.abs_arg_le_pi _) (Nat.cast_nonneg N)
  constructor
  · intro h
    exact ⟨tendsto_nhds_unique (((Complex.continuous_im.tendsto L).comp h).congr him) harg,
      ((Complex.continuous_re.tendsto L).comp h).congr hre⟩
  · rintro ⟨h0, h⟩
    have key : Tendsto (fun N : ℕ => ((Real.log ‖z N‖ / N : ℝ) : ℂ) +
        ((Complex.arg (z N) / N : ℝ) : ℂ) * Complex.I) atTop
        (𝓝 ((L.re : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) :=
      ((Complex.continuous_ofReal.tendsto _).comp h).add
        (((Complex.continuous_ofReal.tendsto _).comp harg).mul_const _)
    have hL : (L.re : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = L := by
      apply Complex.ext <;> simp [h0]
    rw [hL] at key
    refine key.congr fun N => ?_
    apply Complex.ext
    · rw [hre]
      simp
    · rw [him]
      simp

namespace ColoredJones

/-- The values of a Laurent polynomial with integer coefficients at `T = exp c` and at
`T = exp c̄` have the same absolute value. -/
theorem norm_eval₂_exp_conj (c : ℂ) (P : ℤ[T;T⁻¹]) :
    ‖eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (Complex.exp (starRingEnd ℂ c)) (Complex.exp_ne_zero _)) P‖ =
      ‖eval₂ (Int.castRingHom ℂ) (Units.mk0 (Complex.exp c) (Complex.exp_ne_zero _)) P‖ := by
  have hu : Units.mk0 (Complex.exp (starRingEnd ℂ c)) (Complex.exp_ne_zero _) =
      Units.map (starRingEnd ℂ : ℂ →* ℂ)
        (Units.mk0 (Complex.exp c) (Complex.exp_ne_zero _)) := by
    apply Units.ext
    rw [Units.coe_map, Units.val_mk0, Units.val_mk0]
    exact Complex.exp_conj c
  rw [hu, norm_eval₂_conj]

/-- The `M`-th coloured Jones polynomial of a knot of the 3-sphere that is isotopic to the
figure-eight knot has the value `1` at every `T = ζ` with `ζ ^ (4M) = ζ ^ 4`, that is where
`q ^ M = q`: the first factor of every product of Habiro's formula but the empty one vanishes
there. -/
theorem eval₂_ofLink_figureEight_eq_one
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB Knot.figureEight.toSphere) {M : ℕ} (hM : M ≠ 0) {ζ : ℂˣ}
    (hζ : (ζ : ℂ) ^ (4 * M) = (ζ : ℂ) ^ 4) :
    eval₂ (Int.castRingHom ℂ) ζ (ofLink K M) = 1 := by
  have hcl : Braid.IsClosure (Braid.BraidGroup.mk 3
      (FreeGroup.mk [(0, true), (1, false), (0, true), (1, false)])) Knot.figureEight := by
    rw [Braid.ClosedBraid.mk_figureEightWord]
    exact Braid.ClosedBraid.isClosure_figureEight
  rw [eval₂_ofLink hcl hK.symm, normalized_figureEight_eq_sum, map_sum, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_range.2 (Nat.pos_of_ne_zero hk)) ?_
    have e := VolumeConjecture.eval₂_habiroFactor ζ⁻¹ M (((0 : ℕ) : ℤ) + 1)
    rw [e]
    have h1 : ((ζ⁻¹ : ℂˣ) : ℂ) ^ (4 * (M : ℤ)) = ((ζ : ℂ) ^ 4)⁻¹ := by
      rw [Units.val_inv_eq_inv_val, inv_zpow, ← hζ]
      norm_cast
    have h2 : ((ζ⁻¹ : ℂˣ) : ℂ) ^ (-(4 * (M : ℤ))) = (ζ : ℂ) ^ 4 := by
      rw [zpow_neg, h1, inv_inv]
    have h3 : ((ζ⁻¹ : ℂˣ) : ℂ) ^ (4 * (((0 : ℕ) : ℤ) + 1)) = ((ζ : ℂ) ^ 4)⁻¹ := by
      rw [Units.val_inv_eq_inv_val, inv_zpow]
      norm_cast
    have h4 : ((ζ⁻¹ : ℂˣ) : ℂ) ^ (-(4 * (((0 : ℕ) : ℤ) + 1))) = (ζ : ℂ) ^ 4 := by
      rw [zpow_neg, h3, inv_inv]
    rw [h1, h2, h3, h4]
    ring
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.pos_of_ne_zero hM)) h

/-- **The growth of the coloured Jones polynomials of the figure-eight knot.**  Let
`|a - 1| ≤ 1/10`, with `a = 1`, or `a` irrational and `log ‖N/a‖ / N → 0` for the distance
`‖x‖` to the nearest integer.  The values at `q = exp (2πi a / N)` of the coloured Jones
polynomials of a knot of the 3-sphere that is isotopic to the figure-eight knot are not zero for
all large `N`, and the logarithms of their absolute values, divided by `N`, tend to the volume
function of the knot at `y = π|a - 1|` divided by `2πa`. -/
theorem eventually_ne_zero_and_tendsto_ofLink_figureEight
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB Knot.figureEight.toSphere) {a : ℝ} (ha : |a - 1| ≤ 1 / 10)
    (h : a = 1 ∨ (Irrational a ∧
      Tendsto (fun N : ℕ => Real.log |(N : ℝ) / a - round ((N : ℝ) / a)| / N) atTop (𝓝 0)))
    {θ : ℂ} (hθ : θ = 2 * Real.pi * a * Complex.I) :
    (∀ᶠ N : ℕ in atTop,
        eval₂ (Int.castRingHom ℂ)
          (Units.mk0 (Complex.exp (θ / N / 4)) (Complex.exp_ne_zero _)) (ofLink K N) ≠ 0) ∧
      Tendsto
        (fun N : ℕ =>
          Real.log ‖eval₂ (Int.castRingHom ℂ)
            (Units.mk0 (Complex.exp (θ / N / 4)) (Complex.exp_ne_zero _)) (ofLink K N)‖ / N)
        atTop (𝓝 (Hyperbolic.figureEightVolume (Real.pi * |a - 1|) / (2 * Real.pi * a))) := by
  have ha0 : 0 < a := by
    have := (abs_le.1 ha).1
    linarith
  have e : ∀ N : ℕ, θ / N / 4 =
      2 * Real.pi * Complex.I / (((N : ℝ) / a : ℝ) : ℂ) / 4 := fun N => by
    rw [hθ]
    push_cast
    rw [div_div_eq_mul_div]
    ring
  have hval : ∀ N : ℕ, N ≠ 0 →
      eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (Complex.exp (θ / N / 4)) (Complex.exp_ne_zero _)) (ofLink K N) =
        ((VolumeConjecture.figureEightSum a N : ℝ) : ℂ) := fun N hN => by
    simp only [e N]
    exact VolumeConjecture.eval₂_ofLink_figureEight hK ha0.ne' hN
  have hvol := VolumeConjecture.figureEightVolume_eq_lobachevsky_figureEightAngle ha
  have hpos : 0 < Hyperbolic.lobachevsky (VolumeConjecture.figureEightAngle a +
        Real.pi * |a - 1|) +
      Hyperbolic.lobachevsky (VolumeConjecture.figureEightAngle a - Real.pi * |a - 1|) := by
    have := VolumeConjecture.figureEightVolume_pos_of_abs_sub_one_le ha
    rw [hvol] at this
    linarith
  obtain ⟨hne, hlim⟩ := VolumeConjecture.figureEightSum_growth ha hpos
    (VolumeConjecture.tendsto_log_abs_figureEightProd ha h)
  refine ⟨?_, ?_⟩
  · filter_upwards [hne, eventually_ne_atTop 0] with N hN hN0
    rw [hval N hN0]
    exact_mod_cast hN
  · rw [hvol]
    have hpa : Real.pi * a ≠ 0 := (mul_pos Real.pi_pos ha0).ne'
    have h2 := hlim.div_const (Real.pi * a)
    have e2 : (Hyperbolic.lobachevsky (VolumeConjecture.figureEightAngle a +
          Real.pi * |a - 1|) +
        Hyperbolic.lobachevsky (VolumeConjecture.figureEightAngle a - Real.pi * |a - 1|)) /
          (Real.pi * a) =
        2 * (Hyperbolic.lobachevsky (VolumeConjecture.figureEightAngle a +
          Real.pi * |a - 1|) +
        Hyperbolic.lobachevsky (VolumeConjecture.figureEightAngle a - Real.pi * |a - 1|)) /
          (2 * Real.pi * a) := by
      field_simp
    rw [e2] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with N hN0
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN0
    rw [hval N hN0, Complex.norm_real, Real.norm_eq_abs]
    field_simp

/-- **The volume conjecture for the figure-eight knot.**  The values at `q = exp (2πi / N)` of
the coloured Jones polynomials of a knot of the 3-sphere that is isotopic to the figure-eight
knot are not zero for all large `N`, and the logarithms of their absolute values, divided by
`N`, tend to `6 Λ(π/3) / (2π)`, where `6 Λ(π/3)` is the volume of the complement of the knot. -/
theorem eventually_ne_zero_and_tendsto_ofLink_figureEight_one
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB Knot.figureEight.toSphere) :
    (∀ᶠ N : ℕ in atTop,
        eval₂ (Int.castRingHom ℂ)
          (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _))
          (ofLink K N) ≠ 0) ∧
      Tendsto
        (fun N : ℕ =>
          Real.log ‖eval₂ (Int.castRingHom ℂ)
            (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _))
            (ofLink K N)‖ / N)
        atTop (𝓝 (6 * Hyperbolic.lobachevsky (Real.pi / 3) / (2 * Real.pi))) := by
  have key := eventually_ne_zero_and_tendsto_ofLink_figureEight hK (a := 1) (by norm_num)
    (Or.inl rfl) (θ := 2 * Real.pi * Complex.I) (by push_cast; ring)
  have e : Hyperbolic.figureEightVolume (Real.pi * |(1 : ℝ) - 1|) / (2 * Real.pi * 1) =
      6 * Hyperbolic.lobachevsky (Real.pi / 3) / (2 * Real.pi) := by
    simp [Hyperbolic.figureEightVolume]
  rw [e] at key
  exact key

/-- **Positive torus knots.**  For coprime `a, b ≥ 2` the values at `q = exp (2πi / N)` of the
coloured Jones polynomials of a knot of the 3-sphere that is isotopic to the torus knot
`T(a, b)` are not zero for all large `N`, and the logarithms of their absolute values, divided
by `N`, tend to `0`. -/
theorem eventually_ne_zero_and_tendsto_ofLink_torusKnot (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : Int.gcd (a : ℤ) (b : ℤ) = 1)
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB (Knot.torusKnot a b h)) :
    (∀ᶠ N : ℕ in atTop,
        eval₂ (Int.castRingHom ℂ)
          (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _))
          (ofLink K N) ≠ 0) ∧
      Tendsto
        (fun N : ℕ =>
          Real.log ‖eval₂ (Int.castRingHom ℂ)
            (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _))
            (ofLink K N)‖ / N)
        atTop (𝓝 0) := by
  obtain ⟨K₀, hK₀⟩ := Knot.Link.exists_isotopic_toSphere K
  obtain ⟨m, w, hw⟩ := exists_isClosure_mk K₀
  have e : ∀ N : ℕ,
      eval₂ (Int.castRingHom ℂ)
          (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _))
          (ofLink K N) =
        starRingEnd ℂ (eval₂ (Int.castRingHom ℂ)
          (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _))
          (normalized N m w)) :=
    fun N => eval₂_exp_ofLink hw hK₀.symm N N
  simp only [e, map_ne_zero, RCLike.norm_conj]
  exact eventually_ne_zero_and_tendsto_of_isotopic_torusKnot a b ha hb h (hK₀.symm.trans hK) w hw

end ColoredJones
