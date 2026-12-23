import Canon.Lemmas.ColoredJones.LogAlong
import Canon.Lemmas.ColoredJones.LogAlongRePos

/-!
# The coloured Jones polynomials of the figure-eight knot as explicit sums

Habiro's formula writes the `N`-th coloured Jones polynomial of the figure-eight knot as the sum
over `j < N` of `q^{jN} ∏_{k = 1}^{j} (1 - q^{-N-k}) (1 - q^{-N+k})`.  This file states, for the
values of this sum at complex numbers, what is known on the values of the coloured Jones
polynomials of a knot of the 3-sphere that is isotopic to the figure-eight knot.

## Main results

* `ColoredJones.eval₂_ofLink_figureEight_eq_sum_prod`: the value at `q = exp c`, that is at
  `T = exp (c/4)`, of the `N`-th coloured Jones polynomial of the figure-eight knot is the sum.
* `ColoredJones.eventually_ne_zero_and_tendsto_log_figureEight_sum_prod`: for `a` near `1`, `a = 1`
  or `a` irrational with `log ‖N/a‖ / N → 0`, the sums at `q = exp (2πi a / N)` are not zero for
  large `N` and their logarithms, divided by `N`, tend to the volume function of the knot at
  `y = π|a - 1|` divided by `2πa`.
* `ColoredJones.isLogLimit_figureEight_sum_prod_one`: `6 Λ(π/3) / (2π)` is the limit of the
  logarithms of the sums at `q = exp (2πi / N)`, followed along `N` and divided by `N`.
* `ColoredJones.norm_figureEight_sum_prod_sub_one_le`: the sums at `q = exp (ε / N)` with
  `‖ε‖ ≤ 1/4` lie within `1/3` of `1`.
* `ColoredJones.isLogLimit_figureEight_sum_prod_of_norm_le`: for these `ε` the limit of the
  logarithms followed along `N`, divided by `N`, is `0`.
* `ColoredJones.isDeformedLimit_figureEight_zero`,
  `ColoredJones.isDeformedLimit_figureEight_of_norm_le`: the two limits for the knots of the
  3-sphere isotopic to the figure-eight knot.
-/

open scoped Manifold

open Filter Topology LaurentPolynomial

namespace ColoredJones

/-- The product over `k = 1, …, j` as a product over `i < j`. -/
theorem prod_Icc_one_eq_prod_range {M : Type*} [CommMonoid M] (f : ℕ → M) (j : ℕ) :
    ∏ k ∈ Finset.Icc 1 j, f k = ∏ i ∈ Finset.range j, f (i + 1) := by
  rw [Finset.range_eq_Ico, Finset.prod_Ico_add' f 0 j 1, zero_add]
  rfl

/-- **Habiro's formula at a complex number.**  The value at `q = exp c`, that is at
`T = exp (c/4)`, of the `N`-th coloured Jones polynomial of a knot of the 3-sphere that is
isotopic to the figure-eight knot is the sum over `j < N` of
`q^{jN} ∏_{k = 1}^{j} (1 - q^{-N-k}) (1 - q^{-N+k})`. -/
theorem eval₂_ofLink_figureEight_eq_sum_prod
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB Knot.figureEight.toSphere) (N : ℕ) (c : ℂ) :
    eval₂ (Int.castRingHom ℂ) (Units.mk0 (Complex.exp (c / 4)) (Complex.exp_ne_zero _))
        (ofLink K N) =
      ∑ j ∈ Finset.range N, Complex.exp c ^ (j * N) *
        ∏ k ∈ Finset.Icc 1 j,
          (1 - Complex.exp c ^ (-(N : ℤ) - k)) * (1 - Complex.exp c ^ (-(N : ℤ) + k)) := by
  have hcl : Braid.IsClosure (Braid.BraidGroup.mk 3
      (FreeGroup.mk [(0, true), (1, false), (0, true), (1, false)])) Knot.figureEight := by
    rw [Braid.ClosedBraid.mk_figureEightWord]
    exact Braid.ClosedBraid.isClosure_figureEight
  rw [eval₂_ofLink hcl hK.symm, normalized_figureEight_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hpow : (Complex.exp c ^ N) ^ j = ∏ _i ∈ Finset.range j, Complex.exp c ^ N := by
    rw [Finset.prod_const, Finset.card_range]
  rw [map_prod, prod_Icc_one_eq_prod_range, pow_mul', hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hq : ∀ m : ℤ, ((Complex.exp (c / 4))⁻¹ : ℂ) ^ (4 * m) = Complex.exp c ^ (-m) := fun m => by
    rw [← Complex.exp_neg, ← Complex.exp_int_mul, ← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  have hq' : ∀ m : ℤ, ((Complex.exp (c / 4))⁻¹ : ℂ) ^ (-(4 * m)) = Complex.exp c ^ m := fun m => by
    rw [show -(4 * m) = 4 * (-m) by ring, hq, neg_neg]
  have e := VolumeConjecture.eval₂_habiroFactor
    (Units.mk0 (Complex.exp (c / 4)) (Complex.exp_ne_zero _))⁻¹ N ((i : ℤ) + 1)
  rw [e, Units.val_inv_eq_inv_val, Units.val_mk0, hq, hq', hq, hq']
  have h0 : Complex.exp c ≠ 0 := Complex.exp_ne_zero c
  have hx : Complex.exp c ^ (N : ℤ) ≠ 0 := zpow_ne_zero _ h0
  have hy : Complex.exp c ^ ((i : ℤ) + 1) ≠ 0 := zpow_ne_zero _ h0
  have e1 : Complex.exp c ^ (-(N : ℤ) - ((i + 1 : ℕ) : ℤ)) =
      (Complex.exp c ^ (N : ℤ))⁻¹ * (Complex.exp c ^ ((i : ℤ) + 1))⁻¹ := by
    rw [← zpow_neg, ← zpow_neg, ← zpow_add₀ h0]
    congr 1
  have e2 : Complex.exp c ^ (-(N : ℤ) + ((i + 1 : ℕ) : ℤ)) =
      (Complex.exp c ^ (N : ℤ))⁻¹ * Complex.exp c ^ ((i : ℤ) + 1) := by
    rw [← zpow_neg, ← zpow_add₀ h0]
    congr 1
  rw [e1, e2, zpow_neg, zpow_neg, ← zpow_natCast (Complex.exp c) N]
  field_simp
  ring

/-- **The growth of Habiro's sums for the figure-eight knot.**  Let `|a - 1| ≤ 1/10`, with
`a = 1`, or `a` irrational and `log ‖N/a‖ / N → 0` for the distance `‖x‖` to the nearest integer,
and let `θ = 2πi a`.  The sums over `j < N` of
`q^{jN} ∏_{k = 1}^{j} (1 - q^{-N-k}) (1 - q^{-N+k})` at `q = exp (θ/N)` are not zero for all
large `N`, and their logarithms, divided by `N`, tend to the volume function of the knot at
`y = π|a - 1|` divided by `2πa`. -/
theorem eventually_ne_zero_and_tendsto_log_figureEight_sum_prod {a : ℝ} (ha : |a - 1| ≤ 1 / 10)
    (h : a = 1 ∨ (Irrational a ∧
      Tendsto (fun N : ℕ => Real.log |(N : ℝ) / a - round ((N : ℝ) / a)| / N) atTop (𝓝 0)))
    {θ : ℂ} (hθ : θ = 2 * Real.pi * a * Complex.I) :
    (∀ᶠ N : ℕ in atTop,
        (∑ j ∈ Finset.range N, Complex.exp (θ / N) ^ (j * N) *
          ∏ k ∈ Finset.Icc 1 j, (1 - Complex.exp (θ / N) ^ (-(N : ℤ) - k)) *
            (1 - Complex.exp (θ / N) ^ (-(N : ℤ) + k))) ≠ 0) ∧
      Tendsto
        (fun N : ℕ =>
          Complex.log (∑ j ∈ Finset.range N, Complex.exp (θ / N) ^ (j * N) *
            ∏ k ∈ Finset.Icc 1 j, (1 - Complex.exp (θ / N) ^ (-(N : ℤ) - k)) *
              (1 - Complex.exp (θ / N) ^ (-(N : ℤ) + k))) / N)
        atTop
        (𝓝 ((Hyperbolic.figureEightVolume (Real.pi * |a - 1|) / (2 * Real.pi * a) : ℝ) : ℂ)) := by
  have key := eventually_ne_zero_and_tendsto_ofLink_figureEight
    (Knot.Link.IsotopicB.refl Knot.figureEight.toSphere) ha h hθ
  simp only [eval₂_ofLink_figureEight_eq_sum_prod (Knot.Link.IsotopicB.refl _)] at key
  refine ⟨key.1, ?_⟩
  rw [Complex.tendsto_log_div_natCast_iff]
  exact ⟨Complex.ofReal_im _, by simpa only [Complex.ofReal_re] using key.2⟩

/-- **The volume conjecture for the figure-eight knot, for Habiro's sums.**  The number
`6 Λ(π/3) / (2π)`, where `6 Λ(π/3)` is the volume of the complement of the knot, is the limit of
`log S_N / N`, the logarithm being followed along `N`, for the sums `S_N` over `j < N` of
`q^{jN} ∏_{k = 1}^{j} (1 - q^{-N-k}) (1 - q^{-N+k})` at `q = exp (2πi/N)`. -/
theorem isLogLimit_figureEight_sum_prod_one {θ : ℂ} (hθ : θ = 2 * Real.pi * Complex.I) :
    IsDeformedLimit.IsLogLimit
      (fun N : ℕ => ∑ j ∈ Finset.range N, Complex.exp (θ / N) ^ (j * N) *
        ∏ k ∈ Finset.Icc 1 j, (1 - Complex.exp (θ / N) ^ (-(N : ℤ) - k)) *
          (1 - Complex.exp (θ / N) ^ (-(N : ℤ) + k)))
      ((6 * Hyperbolic.lobachevsky (Real.pi / 3) / (2 * Real.pi) : ℝ) : ℂ) :=
  tendsto_sum_log_div_figureEight_one (Knot.Link.IsotopicB.refl Knot.figureEight.toSphere)
    fun N _ => by
      rw [hθ]
      exact (eval₂_ofLink_figureEight_eq_sum_prod (Knot.Link.IsotopicB.refl _) N _).symm

/-- For a complex number `z` with `‖z‖ ≤ 1`, the number `exp z + exp (-z) - 2 = 2 cosh z - 2` has
absolute value at most `2 ‖z‖²`. -/
theorem norm_exp_add_exp_neg_sub_two_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Complex.exp z + Complex.exp (-z) - 2‖ ≤ 2 * ‖z‖ ^ 2 := by
  have h1 := Complex.norm_exp_sub_one_sub_id_le hz
  have h2 := Complex.norm_exp_sub_one_sub_id_le (x := -z) (by rwa [norm_neg])
  rw [norm_neg] at h2
  calc ‖Complex.exp z + Complex.exp (-z) - 2‖
      = ‖(Complex.exp z - 1 - z) + (Complex.exp (-z) - 1 - -z)‖ := by
        congr 1
        ring
    _ ≤ ‖Complex.exp z - 1 - z‖ + ‖Complex.exp (-z) - 1 - -z‖ := norm_add_le _ _
    _ ≤ ‖z‖ ^ 2 + ‖z‖ ^ 2 := add_le_add h1 h2
    _ = 2 * ‖z‖ ^ 2 := by ring

/-- The factor `q^N (1 - q^{-N-k}) (1 - q^{-N+k})` of the formula of Habiro and Le at `q = exp c`
is `exp (Nc) + exp (-Nc) - exp (kc) - exp (-kc)`. -/
theorem exp_pow_mul_figureEight_factor (c : ℂ) (N k : ℕ) :
    Complex.exp c ^ N * ((1 - Complex.exp c ^ (-(N : ℤ) - k)) *
        (1 - Complex.exp c ^ (-(N : ℤ) + k))) =
      Complex.exp (N * c) + Complex.exp (-(N * c)) - Complex.exp (k * c) -
        Complex.exp (-(k * c)) := by
  have e0 : Complex.exp c ^ N = Complex.exp (N * c) := (Complex.exp_nat_mul c N).symm
  have e1 : Complex.exp c ^ (-(N : ℤ) - k) = Complex.exp (-(N * c)) * Complex.exp (-(k * c)) := by
    rw [← Complex.exp_add, ← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  have e2 : Complex.exp c ^ (-(N : ℤ) + k) = Complex.exp (-(N * c)) * Complex.exp (k * c) := by
    rw [← Complex.exp_add, ← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  have hA : Complex.exp (N * c) * Complex.exp (-(N * c)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hB : Complex.exp (k * c) * Complex.exp (-(k * c)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [e0, e1, e2]
  linear_combination (-(Complex.exp (k * c) + Complex.exp (-(k * c))) +
    Complex.exp (-(N * c)) * Complex.exp (k * c) * Complex.exp (-(k * c))) * hA +
    Complex.exp (-(N * c)) * hB

/-- **The coloured Jones polynomials of the figure-eight knot near `q = 1`.**  For a complex
number `ε` with `‖ε‖ ≤ 1/4` and `N ≥ 1`, the sum over `j < N` of
`q^{jN} ∏_{k = 1}^{j} (1 - q^{-N-k}) (1 - q^{-N+k})` at `q = exp (ε/N)` lies within `1/3` of `1`:
its `j`-th term is a product of `j` numbers `2 cosh ε - 2 cosh (kε/N)` of absolute value at most
`1/4`. -/
theorem norm_figureEight_sum_prod_sub_one_le {ε : ℂ} (hε : ‖ε‖ ≤ 1 / 4) {N : ℕ} (hN : N ≠ 0) :
    ‖(∑ j ∈ Finset.range N, Complex.exp (ε / N) ^ (j * N) *
        ∏ k ∈ Finset.Icc 1 j, (1 - Complex.exp (ε / N) ^ (-(N : ℤ) - k)) *
          (1 - Complex.exp (ε / N) ^ (-(N : ℤ) + k))) - 1‖ ≤ 1 / 3 := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have hNc : (N : ℂ) * (ε / N) = ε := by field_simp
  have hfac : ∀ k : ℕ, k ≤ N →
      ‖Complex.exp (ε / N) ^ N * ((1 - Complex.exp (ε / N) ^ (-(N : ℤ) - k)) *
        (1 - Complex.exp (ε / N) ^ (-(N : ℤ) + k)))‖ ≤ 1 / 4 := fun k hk => by
    rw [exp_pow_mul_figureEight_factor, hNc]
    have hk' : ‖(k : ℂ) * (ε / N)‖ ≤ 1 / 4 := by
      rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
      have hkN : (k : ℝ) ≤ N := Nat.cast_le.2 hk
      calc (k : ℝ) * (‖ε‖ / N) = (k / N) * ‖ε‖ := by ring
        _ ≤ 1 * ‖ε‖ :=
          mul_le_mul_of_nonneg_right ((div_le_one hNpos).2 hkN) (norm_nonneg ε)
        _ ≤ 1 / 4 := by rw [one_mul]; exact hε
    have h1 := norm_exp_add_exp_neg_sub_two_le (z := ε) (by linarith)
    have h2 := norm_exp_add_exp_neg_sub_two_le (z := (k : ℂ) * (ε / N)) (by linarith)
    have h3 : ‖ε‖ ^ 2 ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg ε) hε 2
    have h4 : ‖(k : ℂ) * (ε / N)‖ ^ 2 ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hk' 2
    calc ‖Complex.exp ε + Complex.exp (-ε) - Complex.exp (k * (ε / N)) -
          Complex.exp (-(k * (ε / N)))‖
        = ‖(Complex.exp ε + Complex.exp (-ε) - 2) -
            (Complex.exp (k * (ε / N)) + Complex.exp (-(k * (ε / N))) - 2)‖ := by
          congr 1
          ring
      _ ≤ ‖Complex.exp ε + Complex.exp (-ε) - 2‖ +
            ‖Complex.exp (k * (ε / N)) + Complex.exp (-(k * (ε / N))) - 2‖ := norm_sub_le _ _
      _ ≤ 2 * ‖ε‖ ^ 2 + 2 * ‖(k : ℂ) * (ε / N)‖ ^ 2 := add_le_add h1 h2
      _ ≤ 1 / 4 := by nlinarith
  have hterm : ∀ j : ℕ, j < N →
      ‖Complex.exp (ε / N) ^ (j * N) *
        ∏ k ∈ Finset.Icc 1 j, (1 - Complex.exp (ε / N) ^ (-(N : ℤ) - k)) *
          (1 - Complex.exp (ε / N) ^ (-(N : ℤ) + k))‖ ≤ (1 / 4 : ℝ) ^ j := fun j hj => by
    have e : Complex.exp (ε / N) ^ (j * N) *
        ∏ k ∈ Finset.Icc 1 j, (1 - Complex.exp (ε / N) ^ (-(N : ℤ) - k)) *
          (1 - Complex.exp (ε / N) ^ (-(N : ℤ) + k)) =
        ∏ k ∈ Finset.Icc 1 j, Complex.exp (ε / N) ^ N *
          ((1 - Complex.exp (ε / N) ^ (-(N : ℤ) - k)) *
            (1 - Complex.exp (ε / N) ^ (-(N : ℤ) + k))) := by
      conv_rhs =>
        rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, add_tsub_cancel_right,
          ← pow_mul, mul_comm N j]
    rw [e, norm_prod]
    calc ∏ k ∈ Finset.Icc 1 j, ‖Complex.exp (ε / N) ^ N *
          ((1 - Complex.exp (ε / N) ^ (-(N : ℤ) - k)) *
            (1 - Complex.exp (ε / N) ^ (-(N : ℤ) + k)))‖
        ≤ ∏ _k ∈ Finset.Icc 1 j, (1 / 4 : ℝ) :=
          Finset.prod_le_prod (fun k _ => norm_nonneg _) fun k hk =>
            hfac k (((Finset.mem_Icc.1 hk).2.trans hj.le))
      _ = (1 / 4 : ℝ) ^ j := by
        rw [Finset.prod_const, Nat.card_Icc, add_tsub_cancel_right]
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.pos_of_ne_zero hN)]
  simp only [zero_mul, pow_zero, one_mul, zero_add]
  rw [show Finset.Icc 1 0 = (∅ : Finset ℕ) by decide, Finset.prod_empty, add_sub_cancel_left]
  calc ‖∑ j ∈ Finset.Ico 1 N, Complex.exp (ε / N) ^ (j * N) *
        ∏ k ∈ Finset.Icc 1 j, (1 - Complex.exp (ε / N) ^ (-(N : ℤ) - k)) *
          (1 - Complex.exp (ε / N) ^ (-(N : ℤ) + k))‖
      ≤ ∑ j ∈ Finset.Ico 1 N, (1 / 4 : ℝ) ^ j :=
        norm_sum_le_of_le _ fun j hj => hterm j (Finset.mem_Ico.1 hj).2
    _ ≤ (1 / 4 : ℝ) ^ 1 / (1 - 1 / 4) :=
        geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    _ = 1 / 3 := by norm_num

/-- For a complex number `ε` with `‖ε‖ ≤ 1/4`, the number `0` is the limit of `log S_N / N`, the
logarithm being followed along `N`, for the sums `S_N` over `j < N` of
`q^{jN} ∏_{k = 1}^{j} (1 - q^{-N-k}) (1 - q^{-N+k})` at `q = exp (ε/N)`: near `q = 1` the coloured
Jones polynomials of the figure-eight knot do not grow exponentially. -/
theorem isLogLimit_figureEight_sum_prod_of_norm_le {ε : ℂ} (hε : ‖ε‖ ≤ 1 / 4) :
    IsDeformedLimit.IsLogLimit
      (fun N : ℕ => ∑ j ∈ Finset.range N, Complex.exp (ε / N) ^ (j * N) *
        ∏ k ∈ Finset.Icc 1 j, (1 - Complex.exp (ε / N) ^ (-(N : ℤ) - k)) *
          (1 - Complex.exp (ε / N) ^ (-(N : ℤ) + k))) 0 := by
  set z : ℕ → ℂ := fun N : ℕ => ∑ j ∈ Finset.range N, Complex.exp (ε / N) ^ (j * N) *
    ∏ k ∈ Finset.Icc 1 j, (1 - Complex.exp (ε / N) ^ (-(N : ℤ) - k)) *
      (1 - Complex.exp (ε / N) ^ (-(N : ℤ) + k)) with hz
  have hb : ∀ N : ℕ, N ≠ 0 → ‖z N - 1‖ ≤ 1 / 3 := fun N hN =>
    norm_figureEight_sum_prod_sub_one_le hε hN
  have hre : ∀ N : ℕ, N ≠ 0 → 2 / 3 ≤ (z N).re := fun N hN => by
    have h1 : |(z N - 1).re| ≤ ‖z N - 1‖ := Complex.abs_re_le_norm _
    have h2 := (abs_le.1 (h1.trans (hb N hN))).1
    rw [Complex.sub_re, Complex.one_re] at h2
    linarith
  have hnorm : ∀ N : ℕ, N ≠ 0 → 2 / 3 ≤ ‖z N‖ ∧ ‖z N‖ ≤ 4 / 3 := fun N hN => by
    constructor
    · exact (hre N hN).trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    · have h1 : ‖z N‖ ≤ ‖z N - 1‖ + ‖(1 : ℂ)‖ := by
        simpa using norm_add_le (z N - 1) 1
      rw [norm_one] at h1
      linarith [hb N hN]
  rw [IsDeformedLimit.isLogLimit_iff_of_re_pos
    ((eventually_ne_atTop 0).mono fun N hN => by linarith [hre N hN]),
    Complex.tendsto_log_div_natCast_iff]
  refine ⟨Complex.zero_re ▸ rfl, ?_⟩
  rw [Complex.zero_re]
  refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat 1)
  filter_upwards [eventually_ne_atTop 0] with N hN
  obtain ⟨h1, h2⟩ := hnorm N hN
  have hpos : (0 : ℝ) < ‖z N‖ := by linarith
  have hlog1 : Real.log ‖z N‖ ≤ 1 := by
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  have hlog2 : -1 ≤ Real.log ‖z N‖ := by
    have := Real.one_sub_inv_le_log_of_pos hpos
    have h3 : (‖z N‖)⁻¹ ≤ (2 / 3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
    norm_num at h3
    linarith
  rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_le.2 ⟨hlog2, hlog1⟩) (Nat.cast_nonneg N)

/-- **The volume conjecture for the figure-eight knot, as a deformed limit.**  For a knot `K` of
the 3-sphere isotopic to the figure-eight knot, the number `6 Λ(π/3) / (2π)` is the `0`-deformed
limit of the coloured Jones polynomials of `K`, the logarithm being followed along `N`. -/
theorem isDeformedLimit_figureEight_zero
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB Knot.figureEight.toSphere) :
    IsDeformedLimit K 0
      ((6 * Hyperbolic.lobachevsky (Real.pi / 3) / (2 * Real.pi) : ℝ) : ℂ) :=
  tendsto_sum_log_div_figureEight_one hK (z := deformedValue K 0) fun N _ => by
    simp only [deformedValue, zero_add]

/-- For a knot `K` of the 3-sphere isotopic to the figure-eight knot and a complex number `u`
with `‖u + 2πi‖ ≤ 1/4`, the `u`-deformed limit of the coloured Jones polynomials of `K` is `0`:
the polynomials are taken near `q = 1`, where their values stay near `1`. -/
theorem isDeformedLimit_figureEight_of_norm_le
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB Knot.figureEight.toSphere) {u : ℂ}
    (hu : ‖u + 2 * Real.pi * Complex.I‖ ≤ 1 / 4) : IsDeformedLimit K u 0 := by
  have e : deformedValue K u = fun N : ℕ => ∑ j ∈ Finset.range N,
      Complex.exp ((u + 2 * Real.pi * Complex.I) / N) ^ (j * N) *
        ∏ k ∈ Finset.Icc 1 j,
          (1 - Complex.exp ((u + 2 * Real.pi * Complex.I) / N) ^ (-(N : ℤ) - k)) *
            (1 - Complex.exp ((u + 2 * Real.pi * Complex.I) / N) ^ (-(N : ℤ) + k)) :=
    funext fun N => eval₂_ofLink_figureEight_eq_sum_prod hK N _
  rw [IsDeformedLimit, e]
  exact isLogLimit_figureEight_sum_prod_of_norm_le hu

end ColoredJones
