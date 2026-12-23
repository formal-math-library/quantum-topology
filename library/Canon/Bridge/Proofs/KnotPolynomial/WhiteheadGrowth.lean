import Canon.Other.Proofs.KnotPolynomial.VolumeConjecture.Proofs.WhiteheadDouble

/-!
# Growth of the coloured Jones values of twisted Whitehead doubles of `T(2, b)`

Full twists of the two strands of a Whitehead double multiply the summand of the colour `2c + 1` in
its coloured Jones polynomial by a power of `A^(4c(c+1))`.  At the root of unity this is one more
chirp, so the values of a twisted double have the growth rate of those of the untwisted one.

## Main result

* `VolumeConjecture.TwistedDouble.eventually_ne_zero_and_tendsto_log`
-/

noncomputable section

open Finset Filter Topology Real LaurentPolynomial
open Canon.WhiteheadDouble Canon.TorusKnotAsymptotics
open Canon.TorusKnotJones (mortonSum)

namespace VolumeConjecture.TwistedDouble

/-- The coefficient of the colour `2c + 1` of the companion in a double with `t` full twists. -/
def twistedCoeff (t : ℤ) (N c : ℕ) : ℤ[T;T⁻¹] :=
  T (4 * t * ((c : ℤ) * (c + 1))) * colourCoeff N c

/-- The chirp of a twisted double about the middle colour. -/
def chirp (t b : ℤ) (N n : ℕ) : ℂ :=
  Complex.exp (Complex.I * (π / 2 - 4 * π * b + 2 * π * t : ℝ) *
    ((n : ℝ) - ((N : ℝ) - 1) / 2 : ℝ) ^ 2 / N)

/-- A power of `A` at the root of unity has modulus one. -/
theorem norm_exp_mul_rootArg (N : ℕ) (k : ℤ) : ‖Complex.exp (k * rootArg N)‖ = 1 := by
  rw [show (k : ℂ) * rootArg N = ((k * (π / (2 * N)) : ℝ) : ℂ) * Complex.I by
    rw [rootArg]; push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- Against the chirp of the companion, a twisted coefficient at the root of unity is a chirp
centred at the middle colour, with a factor of modulus one that does not depend on the colour. -/
theorem exists_valueAt_twistedCoeff (t b : ℤ) {N : ℕ} (hN : 0 < N) : ∃ K : ℂ, ‖K‖ = 1 ∧
    ∀ c < N, valueAt (rootArg N) (twistedCoeff t N c) * companionPhase b N c =
      K * N * (claspWeight N (N - 1 - c) * chirp t b N c) := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  refine ⟨Complex.exp (((-(π * t * (N - 1)) + π * t * (N ^ 2 - 1) / (2 * N) : ℝ) : ℂ) *
    Complex.I) * ((-1) ^ (N + 1) * Complex.exp (Complex.I * ((π / (2 * N) *
      (-2 * ((N : ℝ) - 1) - ((N : ℝ) - 1) ^ 2 / 4) : ℝ) : ℂ))), ?_, fun c hc => ?_⟩
  · simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_exp_I_mul_ofReal, Complex.norm_exp_ofReal_mul_I]
  have htw : Complex.exp (((4 * t * ((c : ℤ) * (c + 1)) : ℤ) : ℂ) * rootArg N) =
      Complex.exp (((-(π * t * (N - 1)) + π * t * (N ^ 2 - 1) / (2 * N) : ℝ) : ℂ) *
        Complex.I) * Complex.exp (Complex.I * (2 * π * t : ℝ) *
          ((c : ℝ) - ((N : ℝ) - 1) / 2 : ℝ) ^ 2 / N) := by
    rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨t * c, ?_⟩
    rw [rootArg]
    push_cast
    field_simp
    ring
  have hsplit : chirp t b N c = Complex.exp (Complex.I * (2 * π * t : ℝ) *
      ((c : ℝ) - ((N : ℝ) - 1) / 2 : ℝ) ^ 2 / N) * Complex.exp (Complex.I *
        (π / 2 - 4 * π * b : ℝ) * (((c : ℝ) - ((N : ℝ) - 1) / 2 : ℝ) : ℂ) ^ 2 / N) := by
    rw [chirp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h := coefficientPhase_mul_companionPhase b (c := c) hN
  rw [twistedCoeff, valueAt_mul, valueAt_T, htw, valueAt_colourCoeff hc, hsplit]
  push_cast at h ⊢
  linear_combination (Complex.exp ((-(π * t * (N - 1)) + π * t * (N ^ 2 - 1) / (2 * N)) *
    Complex.I) * Complex.exp (Complex.I * (2 * π * t) * ((c : ℂ) - ((N : ℂ) - 1) / 2) ^ 2 / N) *
      (N * claspWeight N (N - 1 - c))) * h

/-- The modulus of a twisted coefficient at the root of unity is that of the untwisted one, and its
derivative there is larger by a factor of order `N² log N` at most. -/
theorem exists_hasDerivAt_twistedCoeff (t : ℤ) {N c : ℕ} (hc : c < N) (hl : 1 ≤ log N) :
    ∃ d : ℂ, HasDerivAt (fun x => valueAt x (twistedCoeff t N c)) d (rootArg N) ∧
      ‖valueAt (rootArg N) (twistedCoeff t N c)‖ = N * claspWeight N (N - 1 - c) ∧
      ‖d‖ ≤ (21 + 4 * |(t : ℝ)|) * (N ^ 2 * log N) * (N * claspWeight N (N - 1 - c)) := by
  obtain ⟨d, hd, hle⟩ := exists_hasDerivAt_colourCoeff hc
  set k : ℤ := 4 * t * ((c : ℤ) * (c + 1)) with hk
  have hw : 0 ≤ (N : ℝ) * claspWeight N (N - 1 - c) :=
    mul_nonneg N.cast_nonneg (claspWeight_pos (by omega)).le
  have hval : ‖valueAt (rootArg N) (colourCoeff N c)‖ = N * claspWeight N (N - 1 - c) := by
    rw [valueAt_colourCoeff hc, norm_mul, norm_coefficientPhase, one_mul, Complex.norm_real,
      norm_of_nonneg hw]
  have hexp : HasDerivAt (fun x : ℂ => Complex.exp (k * x)) (Complex.exp (k * rootArg N) * k)
      (rootArg N) := by
    simpa using ((hasDerivAt_id (rootArg N)).const_mul (k : ℂ)).cexp
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  refine ⟨_, (hexp.mul hd).congr_of_eventuallyEq (.of_forall fun x => ?_), ?_, ?_⟩
  · simp only [twistedCoeff, valueAt_mul, valueAt_T, Pi.mul_apply, hk]
  · rw [twistedCoeff, valueAt_mul, valueAt_T, norm_mul, norm_exp_mul_rootArg, one_mul, hval]
  · have hkN : |(k : ℝ)| ≤ 4 * |(t : ℝ)| * (N ^ 2 * log N) := by
      have h1 : (c : ℝ) + 1 ≤ N := by exact_mod_cast hc
      have h2 : (c : ℝ) * (c + 1) ≤ N ^ 2 * log N := by
        nlinarith [Nat.cast_nonneg (α := ℝ) c, mul_le_mul_of_nonneg_left hl (sq_nonneg (N : ℝ))]
      rw [hk]
      push_cast
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_nonneg (by positivity : 0 ≤ (c : ℝ) * (c + 1))]
      gcongr
    have hr : coefficientRate N ≤ 21 * (N ^ 2 * log N) := by
      rw [coefficientRate, productRate]
      nlinarith [mul_le_mul_of_nonneg_left hl (sq_nonneg (N : ℝ))]
    calc _ ≤ |(k : ℝ)| * (N * claspWeight N (N - 1 - c)) + ‖d‖ := by
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_mul, norm_mul, norm_mul, norm_exp_mul_rootArg, one_mul, one_mul, hval,
            Complex.norm_intCast]
      _ ≤ 4 * |(t : ℝ)| * (N ^ 2 * log N) * (N * claspWeight N (N - 1 - c)) +
            21 * (N ^ 2 * log N) * (N * claspWeight N (N - 1 - c)) := by
          refine add_le_add ?_ (hle.trans ?_) <;> gcongr
      _ = _ := by ring

/-- The weighted sum of chirps that carries the growth of a twisted double. -/
def chirpSum (t b : ℤ) (N : ℕ) : ℂ := ∑ n ∈ range N, claspWeight N n * chirp t b N n

/-- The chirp is symmetric about the middle colour, so it may be summed from either end. -/
theorem sum_claspWeight_reflect (t b : ℤ) {N : ℕ} :
    ∑ c ∈ range N, (claspWeight N (N - 1 - c) * chirp t b N c : ℂ) = chirpSum t b N := by
  rw [chirpSum, ← sum_range_reflect (fun n => (claspWeight N n * chirp t b N n : ℂ))]
  refine sum_congr rfl fun c hc => ?_
  have hc' := mem_range.1 hc
  rw [chirp, chirp, Nat.cast_sub (show c ≤ N - 1 by omega), Nat.cast_sub (show 1 ≤ N by omega)]
  congr 3
  push_cast
  ring

/-- The value of a twisted double at the root of unity differs from `N |S| |R|`, with `S` the sum of
chirps and `R` the value of the companion in colour `N`, by less than `N³ log⁴ N` times the largest
weight. -/
theorem exists_abs_norm_sub_le (t b : ℤ) : ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ P R : ℤ[T;T⁻¹],
    (T (2 * (N : ℤ)) - T (-(2 * (N : ℤ)))) * P =
      ∑ c ∈ range N, twistedCoeff t N c * mortonSum 2 b (2 * c + 1) →
    (T (2 * (N : ℤ)) - T (-(2 * (N : ℤ)))) * R = mortonSum 2 b N →
      |‖valueAt (rootArg N) P‖ - N * ‖chirpSum t b N‖ * ‖valueAt (rootArg N) R‖| ≤
        C * (exp (centreLog N) * N ^ 3 * log N ^ 4) := by
  obtain ⟨C₁, hC₁, hnear⟩ := exists_mortonSum_two_near b
  obtain ⟨C₂, hC₂⟩ := exists_sum_claspWeight_mul_sq_le
  refine ⟨C₁ * (22 + 4 * |(t : ℝ)|) * C₂, ?_⟩
  filter_upwards [hC₂, eventually_gt_atTop 0, tendsto_log_natCast.eventually_ge_atTop 1]
    with N hsum hN hl P R hP hR
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  obtain ⟨K, hK, hphase⟩ := exists_valueAt_twistedCoeff t b hN
  have hnP := (valueAt_eq_zero_and_norm_deriv hN hP).2
  have hnR := (valueAt_eq_zero_and_norm_deriv hN hR).2
  set x₀ := rootArg N
  set V : ℂ := deriv (fun x => valueAt x (mortonSum 2 b N)) x₀
  choose! d hd hval hdle using fun c (hc : c < N) => exists_hasDerivAt_twistedCoeff t hc hl
  -- the derivative of the sum, term by term
  have hD : HasDerivAt
      (fun x => valueAt x (∑ c ∈ range N, twistedCoeff t N c * mortonSum 2 b (2 * c + 1)))
      (∑ c ∈ range N, (d c * valueAt x₀ (mortonSum 2 b (2 * c + 1)) +
        valueAt x₀ (twistedCoeff t N c) *
          deriv (fun x => valueAt x (mortonSum 2 b (2 * c + 1))) x₀)) x₀ := by
    simp only [valueAt_sum, valueAt_mul]
    exact HasDerivAt.fun_sum fun c hc => (hd c (mem_range.1 hc)).mul
      (differentiable_valueAt _ x₀).hasDerivAt
  have hM : ∑ c ∈ range N, valueAt x₀ (twistedCoeff t N c) * companionPhase b N c * V =
      K * N * chirpSum t b N * V := by
    rw [← sum_mul, sum_congr rfl fun c hc => hphase c (mem_range.1 hc), ← mul_sum,
      sum_claspWeight_reflect]
  have hdiff : ‖(∑ c ∈ range N, (d c * valueAt x₀ (mortonSum 2 b (2 * c + 1)) +
        valueAt x₀ (twistedCoeff t N c) *
          deriv (fun x => valueAt x (mortonSum 2 b (2 * c + 1))) x₀)) -
      K * N * chirpSum t b N * V‖ ≤ C₁ * (22 + 4 * |(t : ℝ)|) * (N ^ 2 * log N) *
        ∑ n ∈ range N, claspWeight N n * (|2 * (n : ℝ) + 1 - N| + 1) ^ 2 := by
    rw [← hM, ← sum_sub_distrib, ← sum_range_reflect (fun n => claspWeight N n * _), mul_sum]
    refine norm_sum_le_of_le _ fun c hc => ?_
    have hc' := mem_range.1 hc
    obtain ⟨h1, h2⟩ := hnear N hN R hR c hc'
    have hw : 0 ≤ claspWeight N (N - 1 - c) := (claspWeight_pos (by omega)).le
    have hsym : |2 * ((N - 1 - c : ℕ) : ℝ) + 1 - N| = |2 * (c : ℝ) + 1 - N| := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ← abs_neg]
      congr 1
      push_cast
      ring
    rw [hsym]
    set q := (|2 * (c : ℝ) + 1 - N| + 1) ^ 2
    have hq : 0 ≤ q := sq_nonneg _
    calc _ = ‖d c * valueAt x₀ (mortonSum 2 b (2 * c + 1)) + valueAt x₀ (twistedCoeff t N c) *
          (deriv (fun x => valueAt x (mortonSum 2 b (2 * c + 1))) x₀ -
            companionPhase b N c * V)‖ := by congr 1; ring
      _ ≤ (21 + 4 * |(t : ℝ)|) * (N ^ 2 * log N) * (N * claspWeight N (N - 1 - c)) *
            (C₁ * q / N) + N * claspWeight N (N - 1 - c) * (C₁ * N * q) := by
          refine norm_add_le_of_le ?_ ?_ <;> rw [norm_mul]
          · exact mul_le_mul (hdle c hc') h1 (norm_nonneg _) (by positivity)
          · rw [hval c hc']
            exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = C₁ * (claspWeight N (N - 1 - c) * q) *
            ((21 + 4 * |(t : ℝ)|) * (N ^ 2 * log N) + N ^ 2 * 1) := by field_simp
      _ ≤ C₁ * (claspWeight N (N - 1 - c) * q) *
            ((21 + 4 * |(t : ℝ)|) * (N ^ 2 * log N) + N ^ 2 * log N) := by gcongr
      _ = _ := by ring
  rw [hD.deriv] at hnP
  have h := (abs_norm_sub_norm_le _ _).trans (hdiff.trans (mul_le_mul_of_nonneg_left hsum
    (by positivity)))
  rw [hnP, norm_mul, norm_mul, norm_mul, hK, one_mul, Complex.norm_natCast, hnR,
    show 4 * (N : ℝ) * ‖valueAt x₀ P‖ - N * ‖chirpSum t b N‖ * (4 * N * ‖valueAt x₀ R‖) =
      4 * N * (‖valueAt x₀ P‖ - N * ‖chirpSum t b N‖ * ‖valueAt x₀ R‖) by ring, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 4 * N)] at h
  refine le_of_mul_le_mul_left (le_trans ?_ (h.trans_eq ?_)) hN'
  · have := abs_nonneg (‖valueAt x₀ P‖ - N * ‖chirpSum t b N‖ * ‖valueAt x₀ R‖)
    nlinarith
  · ring

/-- Logarithms of natural numbers are small against the numbers. -/
theorem tendsto_log_div_natCast : Tendsto (fun N : ℕ => log N / N) atTop (𝓝 0) :=
  (isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop

/-- The largest weight in colour `N` grows at the rate `4 Λ(π/4) / π`. -/
theorem tendsto_centreLog_div : Tendsto (fun N : ℕ => centreLog N / N) atTop (𝓝 topRate) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun N : ℕ => 5 * (log N / N + 4 / N)) atTop (𝓝 0) := by
    simpa using (tendsto_log_div_natCast.add
      (tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ))).const_mul 5
  refine squeeze_zero' (.of_forall fun N => norm_nonneg _) ?_ h0
  filter_upwards [eventually_ge_atTop 6] with N hN
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  rw [show centreLog N / N - topRate = (centreLog N - N * topRate) / N by field_simp, norm_div,
    norm_of_nonneg hN'.le, ← add_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (abs_centreLog_sub_le hN) hN'.le

variable {t b : ℤ} {P R : ℕ → ℤ[T;T⁻¹]}

/-- Against the largest weight and the value of the companion, the values of a twisted double have
a limit other than zero. -/
theorem exists_tendsto_ratio (t : ℤ) (hb : Odd b) (hb' : 3 ≤ |b|)
    (hP : ∀ N : ℕ, 0 < N → (T (2 * (N : ℤ)) - T (-(2 * (N : ℤ)))) * P N =
      ∑ c ∈ range N, twistedCoeff t N c * mortonSum 2 b (2 * c + 1))
    (hR : ∀ N : ℕ, 0 < N → (T (2 * (N : ℤ)) - T (-(2 * (N : ℤ)))) * R N = mortonSum 2 b N) :
    ∃ l : ℝ, 0 < l ∧ Tendsto (fun N : ℕ => ‖valueAt (rootArg N) (P N)‖ /
      (exp (centreLog N) * N ^ 2 * ‖valueAt (rootArg N) (R N)‖)) atTop (𝓝 l) := by
  obtain ⟨C, hC⟩ := exists_abs_norm_sub_le t b
  obtain ⟨L, hL, hlim⟩ := tendsto_sum_claspWeight_mul_chirp (π / 2 - 4 * π * b + 2 * π * t)
  obtain ⟨κ, _, hκ, hbounds⟩ := exists_norm_valueAt_two_bounds hb hb' hR
  refine ⟨‖L‖, norm_pos_iff.2 hL, ?_⟩
  have hS : Tendsto (fun N : ℕ => ‖chirpSum t b N‖ / (exp (centreLog N) * N)) atTop (𝓝 ‖L‖) := by
    refine hlim.norm.congr fun N => ?_
    rw [norm_div, Complex.norm_real, norm_of_nonneg (by positivity)]
    rfl
  have hlog : Tendsto (fun N : ℕ => |C| / κ * (log N ^ 4 / √N)) atTop (𝓝 0) := by
    have h := ((isLittleO_pow_log_id_atTop (n := 8)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).sqrt
    rw [sqrt_zero] at h
    simpa using (h.congr fun N => by
      rw [Function.comp_apply, sqrt_div (by positivity), show log (N : ℝ) ^ 8 = (log N ^ 4) ^ 2 by
        ring, sqrt_sq (by positivity)]; rfl).const_mul (|C| / κ)
  refine (tendsto_iff_of_dist (squeeze_zero' (.of_forall fun N => dist_nonneg) ?_ hlog)).1 hS
  filter_upwards [hC, hbounds, eventually_gt_atTop 0] with N hN hRN hN0
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  have hs : 0 < √(N : ℝ) := sqrt_pos.2 hN'
  have h := hN _ _ (hP N hN0) (hR N hN0)
  set r := ‖valueAt (rootArg N) (R N)‖
  have hr : 0 < r := lt_of_lt_of_le (by positivity) hRN.1
  have hE := exp_pos (centreLog N)
  rw [dist_comm, Real.dist_eq, show ‖valueAt (rootArg N) (P N)‖ / (exp (centreLog N) * N ^ 2 * r) -
    ‖chirpSum t b N‖ / (exp (centreLog N) * N) = (‖valueAt (rootArg N) (P N)‖ -
      N * ‖chirpSum t b N‖ * r) / (exp (centreLog N) * N ^ 2 * r) by field_simp, abs_div,
    abs_of_pos (by positivity : 0 < exp (centreLog N) * N ^ 2 * r), div_le_iff₀ (by positivity)]
  calc _ ≤ |C| * (exp (centreLog N) * N ^ 3 * log N ^ 4) :=
        h.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    _ = |C| / κ * (log N ^ 4 / √N) * (exp (centreLog N) * N ^ 2 * (κ * N * √N)) := by field_simp
    _ ≤ _ := by gcongr; exact hRN.1

/-- **Growth of twisted doubles.** For odd `b` other than `± 1` the quotient by `A^(2N) - A^(-2N)`
of the combination of Morton's sums with the coefficients of a double with `t` full twists is
eventually nonzero at the root of unity, and `2 π / N` times the logarithm of its modulus tends to
`8 Λ(π/4)`, whatever `t` is. -/
theorem eventually_ne_zero_and_tendsto_log (t : ℤ) (hb : Odd b) (hb' : 3 ≤ |b|)
    (hP : ∀ N : ℕ, 0 < N → (T (2 * (N : ℤ)) - T (-(2 * (N : ℤ)))) * P N =
      ∑ c ∈ range N, twistedCoeff t N c * mortonSum 2 b (2 * c + 1))
    (hR : ∀ N : ℕ, 0 < N → (T (2 * (N : ℤ)) - T (-(2 * (N : ℤ)))) * R N = mortonSum 2 b N) :
    (∀ᶠ N : ℕ in atTop, valueAt (rootArg N) (P N) ≠ 0) ∧
      Tendsto (fun N : ℕ => 2 * π / N * log ‖valueAt (rootArg N) (P N)‖) atTop
        (𝓝 (8 * Canon.lobachevsky (π / 4))) := by
  obtain ⟨l, hl, hlim⟩ := exists_tendsto_ratio t hb hb' hP hR
  obtain ⟨κ, C, hκ, hbounds⟩ := exists_norm_valueAt_two_bounds hb hb' hR
  have hpos : ∀ᶠ N : ℕ in atTop, valueAt (rootArg N) (P N) ≠ 0 :=
    (hlim.eventually_ne hl.ne').mono fun N h h0 => h (by rw [h0, norm_zero, zero_div])
  refine ⟨hpos, ?_⟩
  -- the value of the companion grows like a power of the colour
  have hcomp : Tendsto (fun N : ℕ => log ‖valueAt (rootArg N) (R N)‖ / N) atTop (𝓝 0) := by
    have hup : Tendsto (fun N : ℕ => log (|C| + 1) / N + 2 * (log N / N)) atTop (𝓝 0) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (log (|C| + 1))).add
        (tendsto_log_div_natCast.const_mul 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_div_atTop_nhds_zero_nat (log κ)) hup ?_ ?_ <;>
    filter_upwards [hbounds, eventually_gt_atTop 0] with N hN hN0 <;>
    have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN0
    · refine div_le_div_of_nonneg_right (log_le_log hκ (le_trans ?_ hN.1)) (by positivity)
      rw [mul_assoc]
      exact le_mul_of_one_le_right hκ.le (one_le_mul_of_one_le_of_one_le hN1 (one_le_sqrt.2 hN1))
    · rw [← mul_div_assoc, ← add_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [show 2 * log (N : ℝ) = log (N ^ 2) by rw [log_pow]; norm_num,
        ← log_mul (by positivity) (by positivity)]
      refine log_le_log (lt_of_lt_of_le (by positivity) hN.1) (hN.2.trans ?_)
      gcongr
      linarith [le_abs_self C]
  have hratio := (hlim.log hl.ne').mul (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  have h := (((hratio.add tendsto_centreLog_div).add (tendsto_log_div_natCast.const_mul 2)).add
    hcomp).const_mul (2 * π)
  rw [show 2 * π * (log l * 0 + topRate + 2 * 0 + 0) = 8 * Canon.lobachevsky (π / 4) by
    rw [topRate]; field_simp; ring] at h
  refine h.congr' ?_
  filter_upwards [hpos, hbounds, eventually_gt_atTop 0] with N hN hRN hN0
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  have hr : ‖valueAt (rootArg N) (R N)‖ ≠ 0 := (lt_of_lt_of_le (by positivity) hRN.1).ne'
  rw [log_div (norm_ne_zero_iff.2 hN) (by positivity), log_mul (by positivity) hr,
    log_mul (exp_pos _).ne' (by positivity), log_exp, log_pow]
  push_cast
  ring

end VolumeConjecture.TwistedDouble
