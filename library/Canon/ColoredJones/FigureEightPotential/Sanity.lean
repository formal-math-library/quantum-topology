/-
Tests of the functions `H(u)` and `v` of the figure-eight knot.
-/
import Canon.ColoredJones.FigureEightPotential
import Canon.Hyperbolic.FigureEightVolume
import Canon.NumberTheory.IrrationalityMeasure
import Canon.Lemmas.ColoredJones.FigureEightExplicit
import Canon.Lemmas.ColoredJones.FigureEightSides
import Canon.Lemmas.Hyperbolic.Lobachevsky

/-!
# Tests of the functions `H(u)` and `v` of the figure-eight knot

* `ColoredJones.figureEightPotential.value N q`, the values `J_N(E; q)`: `1` for `N = 1`, the
  Jones polynomial `q² - q + 1 - q⁻¹ + q⁻²` of the figure-eight knot for `N = 2`, with the value
  `5` at `q = -1`, the determinant of the knot, and `1` at `q = 1`; the value of a Laurent
  polynomial with integer coefficients, the same at `q` and at `q⁻¹`, as the knot is
  amphichiral; and at `q = exp c` the value of the `N`-th coloured Jones polynomial of every
  knot of the 3-sphere that is isotopic to the figure-eight knot
  (`eval₂_ofLink_eq_value`).  The values outside the domain of the source:
  `0` for `N = 0`, and `1` at `q = 0`.
* `ColoredJones.figureEightPotential.HasLimit u L`, the limit `L(u)`: there is at most one; its
  real part is the rate of growth of `|J_N|`; it is `L` when the quotients `J_{N+1}/J_N` tend
  to `exp L` and `|Im L| < π`, whereas the principal logarithm would give real limits only
  (`im_eq_zero_of_tendsto_log_deformedValue`); it is the `u`-deformed limit
  `ColoredJones.IsDeformedLimit` of
  the coloured Jones polynomials of the knots isotopic to the figure-eight knot;
  `L(0) = 6 Λ(π/3) / (2π)`, the volume conjecture for the knot; `L(u) = 0` for
  `|u + 2πi| ≤ 1/4`, where `q` is near `1`; and at the numbers `u = 2πi (a - 1)` near `0` with `a`
  irrational of finite irrationality measure it exists and is given by the volume function of the
  knot (`hasLimit_imaginary`).
* `ColoredJones.figureEightPotential u`, the pair `(H(u), v)`: `H(u) = (u + 2πi) L(u)` when the
  limit is `L(u)` and `H(u) = 0` when there is none; `H(0) = i · 6 Λ(π/3) = 2.0298… i`, the
  volume of the complement of the knot; `H(u) = i Vol(y) - 2πy` for `u = 2πi (a - 1)` as above and
  `y = π|a - 1|`; `H(-u - 4πi) = -H(u)`; `v = 2 dH/du - 2πi` wherever `H` is
  differentiable (`figureEightPotential_snd_of_hasDerivAt`); `(H(u), v) = (0, -2πi)` for
  `|u + 2πi| < 1/4`; and `v = -2πi` when `H` has no derivative.
* The complete hyperbolic structure: at `u = 0` the derivative of `H` is `πi` from the right and
  `-πi` from the left, so that `H` is not differentiable there, and `v = 0`
  (`figureEightPotential_zero_snd`).
* The theorem of the source for small `u` off the imaginary axis, for `u = 0` and for the numbers
  `iy` of the axis with `1 + y / 2π` irrational of finite irrationality measure: the limit exists,
  `H` is given by a holomorphic function on either side, and the numbers `exp (u/2)` and
  `-exp (v/2)` satisfy the equation of the A-polynomial of the knot
  (`exists_figureEightPotential_eq`, `exists_aPolynomial`); `v` tends to `0` as `u` tends to `0`
  from the right.  The values at `u` and at its mirror image `-ū` in the imaginary axis are related,
  and the volume `Im H(u) - π Re u - Re u Im v / 2` is the same for both.
-/

namespace ColoredJones

namespace FigureEightPotentialSanity

open scoped Manifold

open Filter Topology Real

/-! ### The coloured Jones polynomials of the figure-eight knot -/

/-- Value. The first coloured Jones polynomial is `1`. -/
theorem value_one (q : ℂ) : figureEightPotential.value 1 q = 1 := by
  simp [figureEightPotential.value]

/-- Value. The second coloured Jones polynomial of the figure-eight knot is its Jones
polynomial `q² - q + 1 - q⁻¹ + q⁻²`. -/
theorem value_two {q : ℂ} (hq : q ≠ 0) :
    figureEightPotential.value 2 q = q ^ 2 - q + 1 - q⁻¹ + q⁻¹ ^ 2 := by
  have e1 : q ^ (-((2 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = q⁻¹ ^ 3 := by
    rw [show -((2 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = -((3 : ℕ) : ℤ) by norm_num, zpow_neg,
      zpow_natCast, inv_pow]
  have e2 : q ^ (-((2 : ℕ) : ℤ) + ((1 : ℕ) : ℤ)) = q⁻¹ := by
    rw [show -((2 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) = -((1 : ℕ) : ℤ) by norm_num, zpow_neg,
      zpow_natCast, pow_one]
  rw [figureEightPotential.value, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Finset.Icc_self, Finset.prod_singleton, zero_mul, pow_zero, one_mul, e1, e2]
  rw [show Finset.Icc 1 0 = (∅ : Finset ℕ) by decide, Finset.prod_empty]
  field_simp
  ring

/-- Value. At `q = 1` every coloured Jones polynomial has the value `1`. -/
theorem value_at_one {N : ℕ} (hN : N ≠ 0) : figureEightPotential.value N 1 = 1 := by
  rw [figureEightPotential.value, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    rw [Finset.prod_eq_zero (i := 1) (Finset.mem_Icc.2 ⟨le_rfl, Nat.pos_of_ne_zero hj⟩) (by simp),
      mul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.pos_of_ne_zero hN)) h

/-- Value. The second coloured Jones polynomial has the value `5` at `q = -1`: the determinant of
the figure-eight knot. -/
theorem value_two_neg_one : figureEightPotential.value 2 (-1) = 5 := by
  rw [value_two (neg_ne_zero.2 one_ne_zero)]
  norm_num

/-- Value outside the domain of the source. For `N = 0` the sum is empty. -/
theorem value_zero_left (q : ℂ) : figureEightPotential.value 0 q = 0 := by
  simp [figureEightPotential.value]

/-- Value outside the domain of the source. At `q = 0`, where negative powers are `0` in Lean,
the value is `1`. -/
theorem value_zero_right {N : ℕ} (hN : N ≠ 0) : figureEightPotential.value N 0 = 1 := by
  rw [figureEightPotential.value, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    rw [zero_pow (Nat.mul_ne_zero hj hN), zero_mul]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.pos_of_ne_zero hN)) h

/-- Property. The figure-eight knot is amphichiral: its coloured Jones polynomials have the same
value at `q` and at `q⁻¹`. -/
theorem value_inv (N : ℕ) {q : ℂ} (hq : q ≠ 0) :
    figureEightPotential.value N q⁻¹ = figureEightPotential.value N q := by
  unfold figureEightPotential.value
  refine Finset.sum_congr rfl fun j _ => ?_
  have hk : ∀ k : ℕ, (1 - q⁻¹ ^ (-(N : ℤ) - k)) * (1 - q⁻¹ ^ (-(N : ℤ) + k)) =
      q ^ (2 * N) * ((1 - q ^ (-(N : ℤ) - k)) * (1 - q ^ (-(N : ℤ) + k))) := fun k => by
    have ha : q ^ (-(N : ℤ) - k) = (q ^ ((N : ℤ) + k))⁻¹ := by
      rw [← zpow_neg]
      congr 1
      ring
    have hb : q ^ (-(N : ℤ) + k) = (q ^ ((N : ℤ) - k))⁻¹ := by
      rw [← zpow_neg]
      congr 1
      ring
    have ha' : q⁻¹ ^ (-(N : ℤ) - k) = q ^ ((N : ℤ) + k) := by
      rw [inv_zpow']
      congr 1
      ring
    have hb' : q⁻¹ ^ (-(N : ℤ) + k) = q ^ ((N : ℤ) - k) := by
      rw [inv_zpow']
      congr 1
      ring
    have h2 : q ^ (2 * N) = q ^ ((N : ℤ) + k) * q ^ ((N : ℤ) - k) := by
      rw [← zpow_add₀ hq, ← zpow_natCast]
      congr 1
      push_cast
      ring
    have h1 : q ^ ((N : ℤ) + k) ≠ 0 := zpow_ne_zero _ hq
    have h1' : q ^ ((N : ℤ) - k) ≠ 0 := zpow_ne_zero _ hq
    rw [ha, hb, ha', hb', h2]
    field_simp
    ring
  rw [Finset.prod_congr rfl fun k _ => hk k, Finset.prod_mul_distrib, Finset.prod_const,
    Nat.card_Icc, add_tsub_cancel_right, ← mul_assoc]
  congr 1
  rw [inv_pow, ← pow_mul, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hq), ← pow_add]
  congr 1
  ring

/-- Property. The number `figureEightPotential.value N q` is the value at `q` of a Laurent
polynomial with integer coefficients. -/
theorem exists_eval₂_eq_value (N : ℕ) :
    ∃ P : LaurentPolynomial ℤ, ∀ ζ : ℂˣ,
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ) ζ P = figureEightPotential.value N ζ := by
  refine ⟨∑ j ∈ Finset.range N, LaurentPolynomial.T ((j * N : ℕ) : ℤ) *
    ∏ k ∈ Finset.Icc 1 j, (1 - LaurentPolynomial.T (-(N : ℤ) - k)) *
      (1 - LaurentPolynomial.T (-(N : ℤ) + k)), fun ζ => ?_⟩
  simp only [figureEightPotential.value, map_sum, map_mul, map_prod, map_sub, map_one,
    LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val, zpow_natCast, Units.val_pow_eq_pow_val]

/-- Property. The sum has real coefficients: its values at complex conjugate numbers are complex
conjugate. -/
theorem value_conj (N : ℕ) (q : ℂ) :
    figureEightPotential.value N (starRingEnd ℂ q) =
      starRingEnd ℂ (figureEightPotential.value N q) := by
  simp only [figureEightPotential.value, map_sum, map_mul, map_prod, map_sub, map_one, map_pow,
    map_zpow₀]

/-- Value. For `u = 0` and `N = 2` the polynomial is taken at `q = exp (2πi/2) = -1`: the value
is `5`, the determinant of the figure-eight knot. -/
theorem deformedValue_zero_two : figureEightPotential.deformedValue 0 2 = 5 := by
  have hq : Complex.exp ((0 + 2 * π * Complex.I) / (2 : ℕ)) = -1 := by
    rw [show (0 + 2 * π * Complex.I) / ((2 : ℕ) : ℂ) = π * Complex.I by push_cast; ring,
      Complex.exp_pi_mul_I]
  rw [figureEightPotential.deformedValue, hq, value_two (neg_ne_zero.2 one_ne_zero)]
  norm_num

/-- Value. The sum is the coloured Jones polynomial of the figure-eight knot: for a knot `K` of
the 3-sphere isotopic to the figure-eight knot, the value at `q = exp c`, that is at
`T = exp (c/4)`, of the polynomial `ColoredJones.ofLink K N` is
`figureEightPotential.value N (exp c)`. -/
theorem eval₂_ofLink_eq_value
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB Knot.figureEight.toSphere) (N : ℕ) (c : ℂ) :
    LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (Complex.exp (c / 4)) (Complex.exp_ne_zero _)) (ofLink K N) =
      figureEightPotential.value N (Complex.exp c) :=
  eval₂_ofLink_figureEight_eq_sum_prod hK N c

/-- Value. The numbers of which `H(u)` takes the limit are the values
`J_N(K; exp ((u + 2πi)/N))` of the coloured Jones polynomials of the figure-eight knot. -/
theorem deformedValue_eq_of_isotopic
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB Knot.figureEight.toSphere) (u : ℂ) (N : ℕ) :
    deformedValue K u N = figureEightPotential.deformedValue u N :=
  eval₂_ofLink_figureEight_eq_sum_prod hK N _

/-! ### The limit `L(u)` -/

/-- Property. There is at most one limit `L(u)`. -/
theorem hasLimit_unique {u L L' : ℂ} (h : figureEightPotential.HasLimit u L)
    (h' : figureEightPotential.HasLimit u L') : L = L' :=
  tendsto_nhds_unique h.2 h'.2

/-- Value. The function `ColoredJones.figureEightPotential.limit` takes the value `L` where the
limit is `L`. -/
theorem limit_eq {u L : ℂ} (h : figureEightPotential.HasLimit u L) :
    figureEightPotential.limit u = L := by
  have hex : ∃ L : ℂ, figureEightPotential.HasLimit u L := ⟨L, h⟩
  rw [figureEightPotential.limit, dif_pos hex]
  exact hasLimit_unique hex.choose_spec h

/-- Value outside the domain of the source. The function
`ColoredJones.figureEightPotential.limit` is `0` where there is no limit. -/
theorem limit_eq_zero {u : ℂ} (h : ¬ ∃ L : ℂ, figureEightPotential.HasLimit u L) :
    figureEightPotential.limit u = 0 := by
  rw [figureEightPotential.limit, dif_neg h]

/-- Property. The real part of the limit `L(u)` is the rate of growth of the absolute values
`|J_N(E; exp ((u + 2πi)/N))|`. -/
theorem hasLimit_tendsto_log_norm {u L : ℂ} (h : figureEightPotential.HasLimit u L) :
    Tendsto (fun N : ℕ => Real.log ‖figureEightPotential.deformedValue u N‖ / N) atTop (𝓝 L.re) :=
  Complex.tendsto_log_norm_of_tendsto_sum_log_div h.1 h.2

/-- Property. If the quotients `J_{N+1}/J_N` of the values `J_N(E; exp ((u + 2πi)/N))` tend to
`exp L` and `|Im L| < π`, then `L` is the limit `L(u)`: the imaginary part of `L(u)` is the angle
by which the argument of `J_N` turns at each step. -/
theorem hasLimit_of_tendsto_div {u L : ℂ} (hL : |L.im| < π)
    (h : Tendsto (fun N : ℕ =>
        figureEightPotential.deformedValue u (N + 1) / figureEightPotential.deformedValue u N)
      atTop (𝓝 (Complex.exp L))) : figureEightPotential.HasLimit u L :=
  Complex.tendsto_sum_log_div_of_tendsto_div hL h

/-- Non-example. With the principal logarithm in place of the logarithm followed along `N`, every
limit of `log J_N(E; exp ((u + 2πi)/N)) / N` would be a real number, as the imaginary part of the
principal logarithm is bounded: `H(u)` would be a real multiple of `u + 2πi` for every `u`, and
not an analytic function of `u`. -/
theorem im_eq_zero_of_tendsto_log_deformedValue {u L : ℂ}
    (h : Tendsto (fun N : ℕ => Complex.log (figureEightPotential.deformedValue u N) / N) atTop
      (𝓝 L)) : L.im = 0 :=
  ((Complex.tendsto_log_div_natCast_iff _ L).1 h).1

/-- Property. The figure-eight knot is amphichiral: the parameters `u` and `-u - 4πi`, for
which the polynomials are taken at `q` and at `q⁻¹`, have the same values
`J_N(E; exp ((u + 2πi)/N))`. -/
theorem deformedValue_neg (u : ℂ) (N : ℕ) :
    figureEightPotential.deformedValue (-u - 4 * π * Complex.I) N =
      figureEightPotential.deformedValue u N := by
  have e : (-u - 4 * π * Complex.I + 2 * π * Complex.I) / N = -((u + 2 * π * Complex.I) / N) := by
    ring
  rw [figureEightPotential.deformedValue, figureEightPotential.deformedValue, e, Complex.exp_neg,
    value_inv N (Complex.exp_ne_zero _)]

/-- Property. The parameters `u` and `-u - 4πi` have the same limit. -/
theorem hasLimit_neg_iff (u L : ℂ) :
    figureEightPotential.HasLimit (-u - 4 * π * Complex.I) L ↔
      figureEightPotential.HasLimit u L := by
  have e : figureEightPotential.deformedValue (-u - 4 * π * Complex.I) =
      figureEightPotential.deformedValue u := funext (deformedValue_neg u)
  rw [figureEightPotential.HasLimit, figureEightPotential.HasLimit, e]

/-- Property. The limit `L(u)` is the `u`-deformed limit of the coloured Jones polynomials
`ColoredJones.ofLink K N` of a knot `K` of the 3-sphere isotopic to the figure-eight knot. -/
theorem hasLimit_iff_isDeformedLimit
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB Knot.figureEight.toSphere) (u L : ℂ) :
    figureEightPotential.HasLimit u L ↔ IsDeformedLimit K u L := by
  have e : deformedValue K u = figureEightPotential.deformedValue u :=
    funext (deformedValue_eq_of_isotopic hK u)
  rw [IsDeformedLimit, e, figureEightPotential.HasLimit]

/-- Value. `L(0) = 6 Λ(π/3) / (2π)`, where `6 Λ(π/3)` is the volume of the complement of the
figure-eight knot: the volume conjecture for this knot.  The values `J_N(E; exp (2πi/N))` are
positive real numbers. -/
theorem hasLimit_zero :
    figureEightPotential.HasLimit 0 ((6 * Hyperbolic.lobachevsky (π / 3) / (2 * π) : ℝ) : ℂ) :=
  (hasLimit_iff_isDeformedLimit (Knot.Link.IsotopicB.refl _) 0 _).2
    (isDeformedLimit_figureEight_zero (Knot.Link.IsotopicB.refl _))

/-- Value. `L(u) = 0` for `|u + 2πi| ≤ 1/4`: there the polynomials are taken at
`q = exp (ε/N)` with `|ε| ≤ 1/4`, and their values stay within `1/3` of `1`. -/
theorem hasLimit_of_norm_le {u : ℂ} (hu : ‖u + 2 * π * Complex.I‖ ≤ 1 / 4) :
    figureEightPotential.HasLimit u 0 :=
  isLogLimit_figureEight_sum_prod_of_norm_le hu

/-- Value. For `|a - 1| ≤ 1/10`, with `a = 1` or `a` irrational of finite irrationality measure,
and `u = 2πi (a - 1)` on the imaginary axis, so that `q = exp (2πi a / N)`: the limit `L(u)` has the
real part `Vol(y) / (2πa)`, where `Vol(y)` is the volume function of the figure-eight knot on its
A-polynomial curve at `y = π|a - 1|`, the volume of the incomplete hyperbolic structure of the
complement whose meridian has the eigenvalue `exp (iy)`.  Its imaginary part is `y / a`: the values
of the coloured Jones polynomials are real, and their sign changes `N |a - 1| / a` times up to
`N`. -/
theorem hasLimit_imaginary {a : ℝ} (ha : |a - 1| ≤ 1 / 10)
    (h : a = 1 ∨ Real.HasFiniteIrrationalityMeasure a) :
    figureEightPotential.HasLimit (2 * π * (a - 1) * Complex.I)
      ((Hyperbolic.figureEightVolume (π * |a - 1|) / (2 * π * a) : ℝ) +
        ((|a - 1| / a : ℝ) : ℂ) * (π * Complex.I)) :=
  ComplementaryLemmas.FigureEight.isLogLimit_habiroSum_imaginary ha h

/-! ### The half-plane along which `H` is differentiated -/

/-- Value. To the right of the imaginary axis, at `0` and at `iy` with `y > 0` the function `H` is
differentiated along the open right half-plane. -/
theorem domain_eq_right {u : ℂ} (hu : 0 < u.re ∨ u.re = 0 ∧ 0 ≤ u.im) :
    figureEightPotential.domain u = {w | 0 < w.re} := by
  ext w
  exact ⟨fun hw => hw.2.2 hu, fun hw => ⟨ne_of_gt hw, fun _ => hu, fun _ => hw⟩⟩

/-- Value. To the left of the imaginary axis and at `iy` with `y < 0` the function `H` is
differentiated along the open left half-plane. -/
theorem domain_eq_left {u : ℂ} (hu : u.re < 0 ∨ u.re = 0 ∧ u.im < 0) :
    figureEightPotential.domain u = {w | w.re < 0} := by
  have hu' : ¬ (0 < u.re ∨ u.re = 0 ∧ 0 ≤ u.im) := by
    rintro (h | ⟨h, h1⟩) <;> rcases hu with h' | ⟨h', h2⟩ <;> linarith
  ext w
  exact ⟨fun hw => (lt_or_gt_of_ne hw.1).resolve_right fun h => hu' (hw.2.1 h),
    fun hw => ⟨ne_of_lt hw, fun h => absurd h (not_lt.2 (le_of_lt hw)), fun h => absurd h hu'⟩⟩

/-- Property. Off the imaginary axis the half-plane is a neighbourhood of `u`, so that the
derivative along it is the derivative at `u`. -/
theorem domain_mem_nhds {u : ℂ} (hu : u.re ≠ 0) : figureEightPotential.domain u ∈ 𝓝 u := by
  rcases lt_or_gt_of_ne hu with h | h
  · rw [domain_eq_left (Or.inl h)]
    exact (isOpen_lt Complex.continuous_re continuous_const).mem_nhds h
  · rw [domain_eq_right (Or.inl h)]
    exact (isOpen_lt continuous_const Complex.continuous_re).mem_nhds h

/-- Property. Every `u` is a limit of numbers of its half-plane, so that a derivative along it is
unique. -/
theorem uniqueDiffWithinAt_domain (u : ℂ) :
    UniqueDiffWithinAt ℂ (figureEightPotential.domain u) u := by
  by_cases hu : 0 < u.re ∨ u.re = 0 ∧ 0 ≤ u.im
  · rw [domain_eq_right hu]
    exact (ComplementaryLemmas.FigureEight.uniqueDiffWithinAt_halfPlane u).1
      (by rcases hu with h | h; exacts [h.le, h.1.ge])
  · rw [not_or, not_and, not_lt, not_le] at hu
    rw [domain_eq_left ((lt_or_eq_of_le hu.1).imp id fun h => ⟨h, hu.2 h⟩)]
    exact (ComplementaryLemmas.FigureEight.uniqueDiffWithinAt_halfPlane u).2 hu.1

/-! ### The functions `H(u)` and `v` -/

/-- Property. `H(u) = (u + 2πi) L(u)`: the first number of the pair is `(u + 2πi) L` when `L` is
the limit `L(u)`. -/
theorem figureEightPotential_fst {u L : ℂ} (h : figureEightPotential.HasLimit u L) :
    (figureEightPotential u).1 = (u + 2 * π * Complex.I) * L := by
  show (u + 2 * π * Complex.I) * figureEightPotential.limit u = _
  rw [limit_eq h]

/-- Value outside the domain of the source. `H(u) = 0` where there is no limit `L(u)`. -/
theorem figureEightPotential_fst_of_not {u : ℂ} (h : ¬ ∃ L : ℂ, figureEightPotential.HasLimit u L) :
    (figureEightPotential u).1 = 0 := by
  show (u + 2 * π * Complex.I) * figureEightPotential.limit u = _
  rw [limit_eq_zero h, mul_zero]

/-- Property. If the quotients `J_{N+1}/J_N` of the values `J_N(E; exp ((u + 2πi)/N))` tend to
`exp L` and `|Im L| < π`, then `H(u) = (u + 2πi) L`: the logarithm followed along `N` gives the
limit with its imaginary part. -/
theorem figureEightPotential_fst_of_tendsto_div {u L : ℂ} (hL : |L.im| < π)
    (h : Tendsto (fun N : ℕ =>
        figureEightPotential.deformedValue u (N + 1) / figureEightPotential.deformedValue u N)
      atTop (𝓝 (Complex.exp L))) :
    (figureEightPotential u).1 = (u + 2 * π * Complex.I) * L :=
  figureEightPotential_fst (hasLimit_of_tendsto_div hL h)

/-- Property. `H(u)` belongs to the coloured Jones polynomials of the figure-eight knot: if `L`
is the `u`-deformed limit of the coloured Jones polynomials `ColoredJones.ofLink K N` of a knot
`K` of the 3-sphere isotopic to the figure-eight knot, then `H(u) = (u + 2πi) L`. -/
theorem figureEightPotential_fst_of_isDeformedLimit
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB Knot.figureEight.toSphere) {u L : ℂ} (hL : IsDeformedLimit K u L) :
    (figureEightPotential u).1 = (u + 2 * π * Complex.I) * L :=
  figureEightPotential_fst ((hasLimit_iff_isDeformedLimit hK u L).2 hL)

/-- Property. Where the limit `L(u)` exists and `u ≠ -2πi`, the absolute values
`|J_N(E; exp ((u + 2πi)/N))|` grow at the rate `Re (H(u) / (u + 2πi))`. -/
theorem tendsto_log_norm_of_figureEightPotential {u L : ℂ} (h : figureEightPotential.HasLimit u L)
    (hu : u + 2 * π * Complex.I ≠ 0) :
    Tendsto (fun N : ℕ => Real.log ‖figureEightPotential.deformedValue u N‖ / N) atTop
      (𝓝 ((figureEightPotential u).1 / (u + 2 * π * Complex.I)).re) := by
  rw [figureEightPotential_fst h, mul_div_cancel_left₀ _ hu]
  exact hasLimit_tendsto_log_norm h

/-- Value. `H(0) = i Vol(S³ ∖ E)`, where `Vol(S³ ∖ E) = 6 Λ(π/3)` is the volume of the complement
of the figure-eight knot: the volume conjecture for this knot. -/
theorem figureEightPotential_zero_fst :
    (figureEightPotential 0).1 = Complex.I * ((6 * Hyperbolic.lobachevsky (π / 3) : ℝ) : ℂ) := by
  rw [figureEightPotential_fst hasLimit_zero]
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pi_ne_zero
  push_cast
  field_simp
  ring

/-- Value. The number `H(0)` is purely imaginary, and its imaginary part lies between `2.02986`
and `2.02992`. -/
theorem figureEightPotential_zero_fst_bounds :
    (figureEightPotential 0).1.re = 0 ∧ 2.02986 < (figureEightPotential 0).1.im ∧
      (figureEightPotential 0).1.im < 2.02992 := by
  rw [figureEightPotential_zero_fst]
  have hb := Hyperbolic.six_mul_lobachevsky_pi_div_three_bounds
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  constructor
  · ring
  · constructor <;> linarith [hb.1, hb.2]

/-- Non-example. `H(0)` is not `0`: the coloured Jones polynomials of the figure-eight knot grow
exponentially at `q = exp (2πi/N)`. -/
theorem figureEightPotential_zero_fst_ne_zero : (figureEightPotential 0).1 ≠ 0 := by
  intro h
  have hb := figureEightPotential_zero_fst_bounds.2.1
  rw [h, Complex.zero_im] at hb
  norm_num at hb

/-- Property. The figure-eight knot is amphichiral: `H(-u - 4πi) = -H(u)`, the parameters `u`
and `-u - 4πi` having the same limit and opposite factors `u + 2πi`. -/
theorem figureEightPotential_neg_fst (u : ℂ) :
    (figureEightPotential (-u - 4 * π * Complex.I)).1 = -(figureEightPotential u).1 := by
  have hL : figureEightPotential.limit (-u - 4 * π * Complex.I) = figureEightPotential.limit u := by
    by_cases h : ∃ L : ℂ, figureEightPotential.HasLimit u L
    · obtain ⟨L, hL⟩ := h
      rw [limit_eq hL, limit_eq ((hasLimit_neg_iff u L).2 hL)]
    · rw [limit_eq_zero h, limit_eq_zero fun ⟨L, hL⟩ =>
        h ⟨L, (hasLimit_neg_iff u L).1 hL⟩]
  show (-u - 4 * π * Complex.I + 2 * π * Complex.I) *
      figureEightPotential.limit (-u - 4 * π * Complex.I) =
    -((u + 2 * π * Complex.I) * figureEightPotential.limit u)
  rw [hL]
  ring

/-- Value. For `|a - 1| ≤ 1/10`, with `a = 1` or `a` irrational of finite irrationality measure,
and `u = 2πi (a - 1)` on the imaginary axis: `H(u) = i Vol(y) - 2πy`, where `Vol(y)` is the value at
`y = π|a - 1|` of the volume function of the figure-eight knot on its A-polynomial curve. -/
theorem figureEightPotential_imaginary_fst {a : ℝ} (ha : |a - 1| ≤ 1 / 10)
    (h : a = 1 ∨ Real.HasFiniteIrrationalityMeasure a) :
    (figureEightPotential (2 * π * (a - 1) * Complex.I)).1 =
      Hyperbolic.figureEightVolume (π * |a - 1|) * Complex.I - 2 * π ^ 2 * |a - 1| := by
  obtain ⟨L, hL, hL'⟩ := ComplementaryLemmas.FigureEight.exists_isLogLimit_habiroSum_imaginary ha h
  exact (figureEightPotential_fst hL).trans hL'

/-- Property. `v = 2 dH/du - 2πi`: if the function `H` has the derivative `d` at `u` along the
half-plane of `u`, then the second number of the pair is `2d - 2πi`. -/
theorem figureEightPotential_snd_of_hasDerivWithinAt {u d : ℂ}
    (hd : HasDerivWithinAt (fun w : ℂ => (figureEightPotential w).1) d
      (figureEightPotential.domain u) u) :
    (figureEightPotential u).2 = 2 * d - 2 * π * Complex.I := by
  have e : (figureEightPotential u).2 =
      2 * derivWithin (fun w : ℂ => (figureEightPotential w).1)
        (figureEightPotential.domain u) u - 2 * π * Complex.I := rfl
  rw [e, hd.derivWithin (uniqueDiffWithinAt_domain u)]

/-- Property. Wherever `H` is differentiable, on the imaginary axis too, `dH/du` is its derivative:
if `H` has the derivative `d` at `u`, then `v = 2d - 2πi`. -/
theorem figureEightPotential_snd_of_hasDerivAt {u d : ℂ}
    (hd : HasDerivAt (fun w : ℂ => (figureEightPotential w).1) d u) :
    (figureEightPotential u).2 = 2 * d - 2 * π * Complex.I :=
  figureEightPotential_snd_of_hasDerivWithinAt hd.hasDerivWithinAt

/-- Property. Off the imaginary axis `v` is `2 dH/du - 2πi` with the derivative along the set
`(O \ πiℚ) ∪ {0}` of the source, whatever the neighbourhood `O` of `u` is. -/
theorem figureEightPotential_snd_eq_derivWithin_sourceDomain {u : ℂ} (hu : u.re ≠ 0) {O : Set ℂ}
    (hO : O ∈ 𝓝 u) :
    (figureEightPotential u).2 =
      2 * derivWithin (fun w : ℂ => (figureEightPotential w).1)
        {w | w ∈ O ∧ (w = 0 ∨ ∀ r : ℚ, w ≠ r * π * Complex.I)} u - 2 * π * Complex.I := by
  have h : {w | w ∈ O ∧ (w = 0 ∨ ∀ r : ℚ, w ≠ r * π * Complex.I)} ∈ 𝓝 u := by
    filter_upwards [hO, domain_mem_nhds hu] with w hw hw'
    refine ⟨hw, Or.inr fun r hr => hw'.1 ?_⟩
    rw [hr]
    simp
  have e : (figureEightPotential u).2 =
      2 * derivWithin (fun w : ℂ => (figureEightPotential w).1)
        (figureEightPotential.domain u) u - 2 * π * Complex.I := rfl
  rw [e, derivWithin_of_mem_nhds h, derivWithin_of_mem_nhds (domain_mem_nhds hu)]

/-- Property. The derivative of `H` at `0` is `πi` from the right and `-πi` from the left. -/
theorem hasDerivWithinAt_figureEightPotential_zero :
    HasDerivWithinAt (fun w : ℂ => (figureEightPotential w).1) (π * Complex.I) {w | 0 < w.re} 0 ∧
      HasDerivWithinAt (fun w : ℂ => (figureEightPotential w).1) (-(π * Complex.I))
        {w | w.re < 0} 0 :=
  ComplementaryLemmas.FigureEight.hasDerivWithinAt_zero_of_isLogLimit
    fun _ _ h => figureEightPotential_fst h

/-- **The complete hyperbolic structure.** Value. At `u = 0`, where the meridian is parabolic, the
longitude is parabolic too: `v = 0`. -/
theorem figureEightPotential_zero_snd : (figureEightPotential 0).2 = 0 := by
  have h := hasDerivWithinAt_figureEightPotential_zero.1
  rw [← domain_eq_right (u := 0) (Or.inr ⟨rfl, le_rfl⟩)] at h
  rw [figureEightPotential_snd_of_hasDerivWithinAt h]
  ring

/-- Property. The function `H` is not differentiable at `0`: this is why the derivative there is
taken from one side. -/
theorem not_differentiableAt_figureEightPotential_zero :
    ¬ DifferentiableAt ℂ (fun w : ℂ => (figureEightPotential w).1) 0 := by
  intro h
  obtain ⟨h1, h2⟩ := hasDerivWithinAt_figureEightPotential_zero
  have u1 := (ComplementaryLemmas.FigureEight.uniqueDiffWithinAt_halfPlane 0).1 le_rfl
  have u2 := (ComplementaryLemmas.FigureEight.uniqueDiffWithinAt_halfPlane 0).2 le_rfl
  have e1 := (h.hasDerivAt.hasDerivWithinAt (s := {w : ℂ | 0 < w.re})).derivWithin u1
  have e2 := (h.hasDerivAt.hasDerivWithinAt (s := {w : ℂ | w.re < 0})).derivWithin u2
  rw [h1.derivWithin u1] at e1
  rw [h2.derivWithin u2, ← e1] at e2
  have h4 := congrArg Complex.im e2
  simp at h4
  linarith [pi_pos]

/-- Value outside the domain of the source. `v = -2πi` where `H` has no derivative at `u` along
the half-plane of `u`. -/
theorem figureEightPotential_snd_of_not_differentiableWithinAt {u : ℂ}
    (h : ¬ DifferentiableWithinAt ℂ (fun w : ℂ => (figureEightPotential w).1)
      (figureEightPotential.domain u) u) :
    (figureEightPotential u).2 = -(2 * π * Complex.I) := by
  have e : (figureEightPotential u).2 =
      2 * derivWithin (fun w : ℂ => (figureEightPotential w).1)
        (figureEightPotential.domain u) u - 2 * π * Complex.I := rfl
  rw [e, derivWithin_zero_of_not_differentiableWithinAt h]
  ring

/-- Value. `H(u) = 0` and `v = -2πi` for `|u + 2πi| < 1/4`: there the polynomials are taken at
`q = exp (ε/N)` with `|ε| < 1/4`, where their values stay near `1` and do not grow, so that
`L = 0` and `H = 0` on a disc around `u`. -/
theorem figureEightPotential_of_norm_lt {u : ℂ} (hu : ‖u + 2 * π * Complex.I‖ < 1 / 4) :
    figureEightPotential u = (0, -(2 * π * Complex.I)) := by
  have hc : Continuous fun w : ℂ => ‖w + 2 * π * Complex.I‖ := by fun_prop
  have hball : ∀ᶠ w in 𝓝 u, ‖w + 2 * π * Complex.I‖ < 1 / 4 :=
    (isOpen_lt hc continuous_const).mem_nhds hu
  have hH : (fun w : ℂ => (figureEightPotential w).1) =ᶠ[𝓝 u] fun _ => 0 :=
    hball.mono fun w hw => by
      show (figureEightPotential w).1 = 0
      rw [figureEightPotential_fst (hasLimit_of_norm_le hw.le), mul_zero]
  have hd : HasDerivAt (fun w : ℂ => (figureEightPotential w).1) 0 u :=
    (hasDerivAt_const u (0 : ℂ)).congr_of_eventuallyEq hH
  refine Prod.ext ?_ ?_
  · rw [figureEightPotential_fst (hasLimit_of_norm_le hu.le), mul_zero]
  · rw [figureEightPotential_snd_of_hasDerivAt hd]
    ring

/-- Value. At `u = -2πi`, where `q = 1`: `H = 0` and `v = -2πi`. -/
theorem figureEightPotential_neg_two_pi :
    figureEightPotential (-(2 * π * Complex.I)) = (0, -(2 * π * Complex.I)) :=
  figureEightPotential_of_norm_lt (by rw [neg_add_cancel, norm_zero]; norm_num)

/-! ### The functions near `0` -/

/-- **The functions near `0`.** Property. Near `0` there is a holomorphic function `G` such that for
small `u` to the right of the imaginary axis, for `u = 0` and for `u = iy` with `y > 0`, the limit
exists and the pair `(H(u), v)` is `(G(u), 2 dG/du - 2πi)`.  For small `u` to the left of the axis
and for `u = iy` with `y < 0` the limit exists too, and the pair is that of the mirror image of `G`,
minus the complex conjugate of `G(-ū)`.  The numbers `iy` are those for which `1 + y / 2π` is
irrational of finite irrationality measure. -/
theorem exists_figureEightPotential_eq : ∃ ε > 0, ∃ G G' : ℂ → ℂ,
    (∀ u, ‖u‖ < ε → HasDerivAt G (G' u) u) ∧
    (∀ u, ‖u‖ < ε → Complex.exp (G' u) + Complex.exp (-G' u) =
      (2 * Complex.cosh u) ^ 2 - 2 * Complex.cosh u - 4) ∧
    ∀ u, ‖u‖ < ε →
      (u.re = 0 → u = 0 ∨ Real.HasFiniteIrrationalityMeasure (1 + u.im / (2 * π))) →
      (0 < u.re ∨ u.re = 0 ∧ 0 ≤ u.im → (∃ L, figureEightPotential.HasLimit u L) ∧
        figureEightPotential u = (G u, 2 * G' u - 2 * π * Complex.I)) ∧
      (u.re < 0 ∨ u.re = 0 ∧ u.im < 0 → (∃ L, figureEightPotential.HasLimit u L) ∧
        figureEightPotential u = (-starRingEnd ℂ (G (-starRingEnd ℂ u)),
          2 * starRingEnd ℂ (G' (-starRingEnd ℂ u)) - 2 * π * Complex.I)) := by
  obtain ⟨ε, hε, G, G', h1, -, -, h4, h5⟩ := ComplementaryLemmas.FigureEight.exists_isLogLimit_habiroSum
  have hball : ∀ u : ℂ, ‖u‖ < ε → ∀ᶠ w in 𝓝 u, ‖w‖ < ε := fun u hu =>
    (isOpen_lt continuous_norm continuous_const).mem_nhds hu
  refine ⟨ε, hε, G, G', h1, h4, fun u hu ha => ⟨fun hu0 => ?_, fun hu0 => ?_⟩⟩
  · obtain ⟨L, hL, hL'⟩ := (h5 u hu ha).1 hu0
    have hH : (figureEightPotential u).1 = G u := (figureEightPotential_fst hL).trans hL'
    refine ⟨⟨L, hL⟩, Prod.ext hH (figureEightPotential_snd_of_hasDerivWithinAt ?_)⟩
    rw [domain_eq_right hu0]
    refine (h1 u hu).hasDerivWithinAt.congr_of_eventuallyEq ?_ hH
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hball u hu), self_mem_nhdsWithin] with w hw hw0
    obtain ⟨L', hL, hL'⟩ := (h5 w hw fun h => absurd h (ne_of_gt hw0)).1 (Or.inl hw0)
    exact (figureEightPotential_fst hL).trans hL'
  · obtain ⟨L, hL, hL'⟩ := (h5 u hu ha).2 hu0
    have hH : (figureEightPotential u).1 = -starRingEnd ℂ (G (-starRingEnd ℂ u)) :=
      (figureEightPotential_fst hL).trans hL'
    refine ⟨⟨L, hL⟩, Prod.ext hH (figureEightPotential_snd_of_hasDerivWithinAt ?_)⟩
    rw [domain_eq_left hu0]
    refine (ComplementaryLemmas.FigureEight.hasDerivAt_mirror (h1 (-starRingEnd ℂ u)
      (by rwa [norm_neg, Complex.norm_conj]))).hasDerivWithinAt.congr_of_eventuallyEq ?_ hH
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hball u hu), self_mem_nhdsWithin] with w hw hw0
    obtain ⟨L', hL, hL'⟩ := (h5 w hw fun h => absurd h (ne_of_lt hw0)).2 (Or.inl hw0)
    exact (figureEightPotential_fst hL).trans hL'

/-- Property. For small `u` with `Re u > 0` the values at `u` and at its mirror image `-ū` in the
imaginary axis are related: `H(-ū)` is minus the complex conjugate of `H(u)`, and `v(-ū)` is the
complex conjugate of `v(u)` minus `4πi`. -/
theorem exists_figureEightPotential_mirror : ∃ ε > 0, ∀ u : ℂ, ‖u‖ < ε → 0 < u.re →
    figureEightPotential (-starRingEnd ℂ u) = (-starRingEnd ℂ (figureEightPotential u).1,
      starRingEnd ℂ (figureEightPotential u).2 - 4 * π * Complex.I) := by
  obtain ⟨ε, hε, G, G', -, -, h⟩ := exists_figureEightPotential_eq
  refine ⟨ε, hε, fun u hu hu0 => ?_⟩
  rw [((h u hu fun h => absurd h hu0.ne').1 (Or.inl hu0)).2,
    ((h (-starRingEnd ℂ u) (by rwa [norm_neg, Complex.norm_conj])
      fun h => absurd h (by simpa using hu0.ne')).2 (Or.inl (by simpa using hu0))).2]
  refine Prod.ext ?_ ?_
  · simp
  · simp only [map_neg, Complex.conj_conj, neg_neg, map_sub, map_mul, map_ofNat,
      Complex.conj_ofReal, Complex.conj_I]
    ring

/-- Property. For small `u` with `Re u > 0` the number `Im H(u) - π Re u - Re u Im v / 2`, the
volume of the hyperbolic structure of the parameter `u`, is the same for `u` and for `-ū`. -/
theorem exists_volume_mirror : ∃ ε > 0, ∀ u : ℂ, ‖u‖ < ε → 0 < u.re →
    (figureEightPotential (-starRingEnd ℂ u)).1.im - π * (-starRingEnd ℂ u).re -
        (-starRingEnd ℂ u).re * (figureEightPotential (-starRingEnd ℂ u)).2.im / 2 =
      (figureEightPotential u).1.im - π * u.re - u.re * (figureEightPotential u).2.im / 2 := by
  obtain ⟨ε, hε, h⟩ := exists_figureEightPotential_mirror
  refine ⟨ε, hε, fun u hu hu0 => ?_⟩
  rw [h u hu hu0]
  simp
  ring

/-- Property. As `u` tends to `0` from the right, `v` tends to `0`, its value at `0`. -/
theorem tendsto_figureEightPotential_snd :
    Tendsto (fun u : ℂ => (figureEightPotential u).2) (𝓝[{w | 0 < w.re}] 0) (𝓝 0) := by
  obtain ⟨ε, hε, G, G', hG, -, h⟩ := exists_figureEightPotential_eq
  have hball : ∀ᶠ w : ℂ in 𝓝 0, ‖w‖ < ε :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa using hε)
  have hd : DifferentiableOn ℂ G {w | ‖w‖ < ε} := fun w hw =>
    (hG w hw).differentiableAt.differentiableWithinAt
  have hc : ContinuousAt G' 0 := by
    have h1 := ((hd.deriv (isOpen_lt continuous_norm continuous_const)).continuousOn).continuousAt
      hball
    exact h1.congr (hball.mono fun w hw => (hG w hw).deriv)
  have h0 : 2 * G' 0 - 2 * π * Complex.I = 0 :=
    (congrArg Prod.snd ((h 0 (by simpa using hε) fun _ => Or.inl rfl).1
      (Or.inr ⟨rfl, le_rfl⟩)).2).symm.trans figureEightPotential_zero_snd
  have h2 : Tendsto (fun w => 2 * G' w - 2 * π * Complex.I) (𝓝 0) (𝓝 0) := by
    have h3 := (hc.tendsto.const_mul 2).sub_const (2 * π * Complex.I)
    rwa [h0] at h3
  refine (h2.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds hball, self_mem_nhdsWithin] with w hw hw0
  rw [((h w hw fun h => absurd h (ne_of_gt hw0)).1 (Or.inl hw0)).2]

/-- **The A-polynomial.** Property. For small `u` off the imaginary axis, for `u = 0` and for
`u = iy` with `1 + y / 2π` irrational of finite irrationality measure, the numbers `exp (u/2)` and
`-exp (v/2)` are the eigenvalues of the meridian and the longitude of a representation of the knot
group: they satisfy the equation `ℓ + 1/ℓ = X² - X - 4`, with `X = 2 cosh u`, of the A-polynomial of
the figure-eight knot. -/
theorem exists_aPolynomial : ∃ ε > 0, ∀ u : ℂ, ‖u‖ < ε →
    (u.re = 0 → u = 0 ∨ Real.HasFiniteIrrationalityMeasure (1 + u.im / (2 * π))) →
    -Complex.exp ((figureEightPotential u).2 / 2) -
        Complex.exp (-((figureEightPotential u).2 / 2)) =
      (2 * Complex.cosh u) ^ 2 - 2 * Complex.cosh u - 4 := by
  obtain ⟨ε, hε, G, G', -, hA, h⟩ := exists_figureEightPotential_eq
  have key : ∀ z : ℂ, -Complex.exp ((2 * z - 2 * π * Complex.I) / 2) -
      Complex.exp (-((2 * z - 2 * π * Complex.I) / 2)) = Complex.exp z + Complex.exp (-z) := by
    intro z
    have e1 : (2 * z - 2 * π * Complex.I) / 2 = z - π * Complex.I := by ring
    rw [e1, neg_sub, Complex.exp_sub, Complex.exp_sub, Complex.exp_pi_mul_I, Complex.exp_neg]
    field_simp
    ring
  refine ⟨ε, hε, fun u hu ha => ?_⟩
  by_cases hu0 : 0 < u.re ∨ u.re = 0 ∧ 0 ≤ u.im
  · rw [((h u hu ha).1 hu0).2, key, hA u hu]
  · rw [not_or, not_and, not_lt, not_le] at hu0
    rw [((h u hu ha).2 ((lt_or_eq_of_le hu0.1).imp id fun h => ⟨h, hu0.2 h⟩)).2]
    have h1 := congrArg (starRingEnd ℂ)
      (hA (-starRingEnd ℂ u) (by rwa [norm_neg, Complex.norm_conj]))
    have h2 : starRingEnd ℂ (Complex.cosh (-starRingEnd ℂ u)) = Complex.cosh u := by
      rw [← Complex.cosh_conj, map_neg, Complex.conj_conj, Complex.cosh_neg]
    simp only [map_add, ← Complex.exp_conj, map_neg, map_sub, map_pow, map_mul, map_ofNat, h2] at h1
    rw [key, ← h1]

end FigureEightPotentialSanity

end ColoredJones
