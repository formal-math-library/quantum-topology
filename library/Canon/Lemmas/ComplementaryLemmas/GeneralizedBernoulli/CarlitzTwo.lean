import Canon.Lemmas.ComplementaryLemmas.GeneralizedBernoulli.Carlitz

/-!
# Carlitz's theorem for conductors divisible by four

Let `χ` be a primitive Dirichlet character modulo `N`, where `N` is divisible by four. The numbers
`2 B_{n,χ} / n`, for positive integers `n`, are algebraic integers. If `N` is divisible by eight and
`χ(-1) = (-1) ^ n`, then `B_{n,χ} / n` is an algebraic integer.

The proof uses that the hyperbolic secant has integral derivatives at zero.

## Main results

* `ComplementaryLemmas.GeneralizedBernoulli.isIntegral_two_mul_bernoulli_div`: the first statement.
* `ComplementaryLemmas.GeneralizedBernoulli.isIntegral_bernoulli_div_of_even`: the second one.
-/

open Finset PowerSeries

open scoped Nat

namespace ComplementaryLemmas.GeneralizedBernoulli

/-- The exponential series `e ^ (-x)`. -/
noncomputable def expNeg : ℂ⟦X⟧ := rescale (-1) (exp ℂ)

/-- The series `e ^ x` and `e ^ (-x)` are inverse to each other. -/
theorem exp_mul_expNeg : exp ℂ * expNeg = 1 := by
  have := exp_mul_exp_eq_exp_add (1 : ℂ) (-1)
  simpa [expNeg] using this

/-- The hyperbolic cosine `(e ^ (m x) + e ^ (-m x)) / 2`. -/
noncomputable def coshSeries (m : ℕ) : ℂ⟦X⟧ := C 2⁻¹ * (exp ℂ ^ m + expNeg ^ m)

/-- The derivatives of the hyperbolic cosine at zero are integers. -/
theorem coshSeries_mem (S : Subring ℂ) (m : ℕ) : coshSeries m ∈ taylorSubring S := by
  intro n
  have hn : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  rw [coshSeries, expNeg, ← map_pow, exp_pow_eq_rescale_exp, rescale_rescale, coeff_C_mul, map_add,
    coeff_rescale, coeff_rescale, coeff_exp, one_div, map_inv₀, map_natCast]
  have hcalc : ∀ a b : ℂ, (n ! : ℂ) * (2⁻¹ * (a * (n ! : ℂ)⁻¹ + b * (n ! : ℂ)⁻¹)) = (a + b) / 2 :=
    fun a b => by field_simp
  rw [hcalc, mul_neg_one]
  rcases n.even_or_odd with h | h
  · rw [h.neg_pow, add_self_div_two, ← Nat.cast_pow]
    exact natCast_mem S _
  · rw [h.neg_pow, add_neg_cancel, zero_div]
    exact zero_mem S

/-- The hyperbolic cosine has the constant term one. -/
theorem constantCoeff_coshSeries (m : ℕ) : constantCoeff (coshSeries m) = 1 := by
  have h : constantCoeff expNeg = 1 := by
    rw [expNeg, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_exp]
    simp
  rw [coshSeries, map_mul, map_add, map_pow, map_pow, h, constantCoeff_exp, constantCoeff_C]
  norm_num

/-- The hyperbolic cosine is even. -/
theorem rescale_neg_one_coshSeries (m : ℕ) : rescale (-1) (coshSeries m) = coshSeries m := by
  have h : rescale (-1) expNeg = exp ℂ := by
    rw [expNeg, rescale_rescale, neg_one_mul, neg_neg, rescale_one, RingHom.id_apply]
  rw [coshSeries, map_mul, rescale_C, map_add, map_pow, map_pow, h, add_comm, expNeg]

/-- The reciprocal of the hyperbolic cosine is even. -/
theorem rescale_neg_one_inv_coshSeries (m : ℕ) :
    rescale (-1) (coshSeries m)⁻¹ = (coshSeries m)⁻¹ := by
  have h0 : constantCoeff (coshSeries m) ≠ 0 := by
    rw [constantCoeff_coshSeries]
    exact one_ne_zero
  have h := congrArg (rescale (-1)) (PowerSeries.inv_mul_cancel _ h0)
  rw [map_mul, rescale_neg_one_coshSeries, map_one] at h
  exact (PowerSeries.eq_inv_iff_mul_eq_one h0).2 h

/-- The numbers `2 B_{n,χ} / n` for a modulus `4 m`, if the numerator is `p (e ^ (2 m x) - 1)`. -/
theorem two_mul_bernoulli_div_eq_coeff {m : ℕ} (hm : m ≠ 0) {χ : DirichletCharacter ℂ (4 * m)}
    {p : ℂ⟦X⟧} (hp : p * (exp ℂ ^ (2 * m) - 1) = charSum χ) (k : ℕ) :
    2 * (χ.bernoulli (k + 1) / (k + 1 : ℕ)) =
      k ! * coeff k (p * expNeg ^ m * (coshSeries m)⁻¹) := by
  have h0 : constantCoeff (coshSeries m) ≠ 0 := by
    rw [constantCoeff_coshSeries]
    exact one_ne_zero
  have h1 : exp ℂ ^ m * expNeg ^ m = 1 := by rw [← mul_pow, exp_mul_expNeg, one_pow]
  have hQ : ∑ i ∈ range 2, (exp ℂ ^ (2 * m)) ^ i = C 2 * exp ℂ ^ m * coshSeries m := by
    have h2 : (C 2 : ℂ⟦X⟧) * C 2⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]
    rw [sum_range_succ, sum_range_one, pow_zero, pow_one, coshSeries]
    linear_combination -(exp ℂ ^ m * exp ℂ ^ m) * h2 - C 2 * C 2⁻¹ * h1 - h2
  have hQ0 : constantCoeff (∑ i ∈ range 2, (exp ℂ ^ (2 * m)) ^ i) ≠ 0 := by
    rw [map_sum]
    simp
  have h2 : p * expNeg ^ m * (coshSeries m)⁻¹ =
      C 2 * p * (∑ i ∈ range 2, (exp ℂ ^ (2 * m)) ^ i)⁻¹ := by
    rw [PowerSeries.eq_mul_inv_iff_mul_eq hQ0, hQ]
    linear_combination C 2 * p * (coshSeries m)⁻¹ * coshSeries m * h1 +
      C 2 * p * PowerSeries.inv_mul_cancel _ h0
  rw [h2, bernoulli_div_eq_coeff (q := 2) (by ring) (by lia) hp, mul_assoc (C 2), coeff_C_mul]
  ring

/-- The ring of algebraic integers. -/
abbrev algInt : Subring ℂ := (integralClosure ℤ ℂ).toSubring

/-- **Carlitz's theorem** for a modulus `N` divisible by four: the numbers `2 B_{n,χ} / n` are
algebraic integers. -/
theorem isIntegral_two_mul_bernoulli_div {m : ℕ} (hm : m ≠ 0) {χ : DirichletCharacter ℂ (4 * m)}
    (hχ : χ.IsPrimitive) {n : ℕ} (hn : n ≠ 0) : IsIntegral ℤ (2 * (χ.bernoulli n / n)) := by
  have : NeZero (4 * m) := ⟨by lia⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by lia⟩
  have hS : ∀ j, χ j ∈ algInt := fun j => isIntegral_apply χ j
  obtain ⟨p, hp, hp'⟩ := mem_multiples.1 (charSum_mem_multiples (M := 2 * m) hχ hS
    ⟨2, by ring⟩ (by lia))
  rw [two_mul_bernoulli_div_eq_coeff hm hp']
  have hneg : expNeg ∈ taylorSubring algInt := fun n => by
    rw [expNeg, coeff_rescale, mul_left_comm]
    exact mul_mem (pow_mem (neg_mem (one_mem _)) n) (exp_mem_taylorSubring _ n)
  exact mul_mem (mul_mem hp (pow_mem hneg m)) (inv_mem_taylorSubring (coshSeries_mem _ m) (by
    rw [constantCoeff_coshSeries, inv_one]
    exact one_mem _)) k

/-- The values of a primitive character modulo `2 M` at two classes that differ by `M` are
opposite. -/
theorem apply_add_half {N M : ℕ} (hN : N = 2 * M) (hM : M ≠ 0) {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (a : ZMod N) : χ (a + M) = -χ a := by
  subst hN
  have : NeZero (2 * M) := ⟨by lia⟩
  have hdvd : M ∣ 2 * M := dvd_mul_left M 2
  have hM0 : (M : ZMod (2 * M)) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => by have := Nat.le_of_dvd (Nat.pos_of_ne_zero hM) h; lia
  have h := sum_fiber_eq_zero hχ hdvd (by lia) (ZMod.castHom hdvd (ZMod M) a)
  have hset : ({j | ZMod.castHom hdvd (ZMod M) j = ZMod.castHom hdvd (ZMod M) a} :
      Finset (ZMod (2 * M))) = {a, a + M} := by
    ext j
    rw [mem_filter, mem_insert, mem_singleton, and_iff_right (mem_univ j), ← sub_eq_zero, ← map_sub]
    constructor
    · intro hj
      rw [← ZMod.natCast_zmod_val (j - a), map_natCast, ZMod.natCast_eq_zero_iff] at hj
      obtain ⟨c, hc⟩ := hj
      have hlt := hc ▸ (j - a).val_lt
      rw [mul_comm 2] at hlt
      have hc2 := lt_of_mul_lt_mul_left' hlt
      have hja : j - a = (M * c : ℕ) := by rw [← hc, ZMod.natCast_zmod_val]
      interval_cases c
      · exact Or.inl (sub_eq_zero.1 (by simpa using hja))
      · exact Or.inr (by rw [mul_one] at hja; rw [← hja, add_sub_cancel])
    · rintro (rfl | rfl)
      · rw [sub_self, map_zero]
      · rw [add_sub_cancel_left, map_natCast, ZMod.natCast_self]
  rw [hset, sum_pair (fun h' => hM0 (by simpa using h'.symm))] at h
  linear_combination h

/-- The numerator of a primitive character modulo `2 M`. -/
theorem charSum_eq_of_half {N M : ℕ} (hN : N = 2 * M) (hM : M ≠ 0) {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) :
    -(∑ a ∈ range M, C (χ (a : ℕ)) * exp ℂ ^ a) * (exp ℂ ^ M - 1) = charSum χ := by
  have : NeZero N := ⟨by lia⟩
  have hs : ∀ f : ℕ → ℂ⟦X⟧, ∑ a ∈ range N, f a =
      ∑ a ∈ range M, f a + ∑ a ∈ range M, f (M + a) := fun f => by rw [hN, two_mul, sum_range_add]
  rw [charSum_eq_sum (by lia), sum_zmod_eq_sum_range (fun j a => C (χ j) * exp ℂ ^ a), hs,
    ← sum_add_distrib, ← sum_neg_distrib, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [add_comm M, Nat.cast_add, apply_add_half hN hM hχ, map_neg, pow_add]
  ring

/-- A power series and its image under `x ↦ -x`, with the sign `(-1) ^ k`, have the same
coefficient of `x ^ k`. -/
theorem coeff_add_rescale_neg_one (f : ℂ⟦X⟧) (k : ℕ) :
    coeff k (f + C ((-1) ^ k) * rescale (-1) f) = 2 * coeff k f := by
  rw [map_add, coeff_C_mul, coeff_rescale, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow,
    one_mul, two_mul]

/-- Half of the sum `∑ χ(a) e ^ ((a - m) x)` over `0 ≤ a < 2 m`. -/
noncomputable def halfSum {N : ℕ} (χ : DirichletCharacter ℂ N) (m : ℕ) : ℂ⟦X⟧ :=
  ∑ i ∈ range m, C (χ (m + i : ℕ)) * exp ℂ ^ i

/-- The sum `∑ χ(a) e ^ ((a - m) x)` over `0 ≤ a < 2 m`, for an even number `m` and a primitive
character `χ` modulo `4 m`, is the sum of one half and of its image under `x ↦ -x`, up to sign. -/
theorem sum_mul_expNeg_eq {m : ℕ} (hm : m ≠ 0) (hm2 : Even m) {χ : DirichletCharacter ℂ (4 * m)}
    (hχ : χ.IsPrimitive) {k : ℕ} (hpar : χ (-1) = (-1) ^ (k + 1)) :
    (∑ a ∈ range (2 * m), C (χ (a : ℕ)) * exp ℂ ^ a) * expNeg ^ m =
      halfSum χ m + C ((-1) ^ k) * rescale (-1) (halfSum χ m) := by
  have h1 : exp ℂ ^ m * expNeg ^ m = 1 := by rw [← mul_pow, exp_mul_expNeg, one_pow]
  have h0 : χ 0 = 0 := χ.map_zero' (by lia)
  have hχm : χ (m : ℕ) = 0 := by
    refine χ.map_nonunit fun h => ?_
    rw [ZMod.isUnit_iff_coprime] at h
    have := Nat.Coprime.eq_one_of_dvd h (dvd_mul_left m 4)
    exact absurd hm2 (by rw [this]; exact Nat.not_even_one)
  have hval : ∀ i ≤ m, (-1) ^ k * χ (m + i : ℕ) = χ (m - i : ℕ) := fun i hi => by
    have e : ((m - i : ℕ) : ZMod (4 * m)) = -1 * (m + i : ℕ) + (2 * m : ℕ) := by
      rw [Nat.cast_sub hi]
      push_cast
      ring
    rw [e, apply_add_half (by ring) (by lia) hχ, map_mul, hpar]
    ring
  have hsecond : ∑ i ∈ range m, C (χ (m + i : ℕ)) * exp ℂ ^ (m + i) * expNeg ^ m = halfSum χ m :=
    sum_congr rfl fun i _ => by
      rw [pow_add]
      linear_combination C (χ (m + i : ℕ)) * exp ℂ ^ i * h1
  have hfirst : ∑ a ∈ range m, C (χ (a : ℕ)) * exp ℂ ^ a * expNeg ^ m =
      C ((-1) ^ k) * rescale (-1) (halfSum χ m) := by
    set f : ℕ → ℂ⟦X⟧ := fun i => C (χ (m - i : ℕ)) * expNeg ^ i with hf
    have hl : ∑ a ∈ range m, C (χ (a : ℕ)) * exp ℂ ^ a * expNeg ^ m = ∑ a ∈ range m, f (m - a) :=
      sum_congr rfl fun a ha => by
        have ham := (mem_range.1 ha).le
        have h2 : exp ℂ ^ a * expNeg ^ a = 1 := by rw [← mul_pow, exp_mul_expNeg, one_pow]
        have h3 : expNeg ^ m = expNeg ^ a * expNeg ^ (m - a) := by
          rw [← pow_add, Nat.add_sub_cancel' ham]
        simp only [hf]
        rw [Nat.sub_sub_self ham, h3]
        linear_combination C (χ (a : ℕ)) * expNeg ^ (m - a) * h2
    have hr : C ((-1) ^ k) * rescale (-1) (halfSum χ m) = ∑ i ∈ range m, f i := by
      rw [halfSum, map_sum, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      simp only [hf]
      rw [map_mul, rescale_C, map_pow (rescale (-1 : ℂ)),
        show rescale (-1) (exp ℂ) = expNeg from rfl, ← mul_assoc, ← map_mul,
        hval i (mem_range.1 hi).le]
    have hrefl := sum_range_reflect f (m + 1)
    rw [sum_range_succ, sum_range_succ] at hrefl
    have hf0 : f (m + 1 - 1 - m) = 0 := by simp [hf, hχm]
    have hfm : f m = 0 := by simp [hf, h0]
    rw [hf0, hfm, add_zero, add_zero] at hrefl
    rw [hl, hr, ← hrefl]
    rfl
  rw [two_mul, sum_range_add, add_mul, sum_mul, sum_mul, hfirst, hsecond, add_comm]

/-- **Carlitz's theorem** for a modulus `N` divisible by eight and `χ(-1) = (-1) ^ n`: the numbers
`B_{n,χ} / n` are algebraic integers. -/
theorem isIntegral_bernoulli_div_of_even {m : ℕ} (hm : m ≠ 0) (hm2 : Even m)
    {χ : DirichletCharacter ℂ (4 * m)} (hχ : χ.IsPrimitive) {n : ℕ} (hn : n ≠ 0)
    (hpar : χ (-1) = (-1) ^ n) : IsIntegral ℤ (χ.bernoulli n / n) := by
  have : NeZero (4 * m) := ⟨by lia⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by lia⟩
  have h := two_mul_bernoulli_div_eq_coeff hm
    (charSum_eq_of_half (M := 2 * m) (by ring) (by lia) hχ) k
  rw [neg_mul, sum_mul_expNeg_eq hm hm2 hχ hpar] at h
  have e : -(halfSum χ m + C ((-1) ^ k) * rescale (-1) (halfSum χ m)) * (coshSeries m)⁻¹ =
      -(halfSum χ m * (coshSeries m)⁻¹ +
        C ((-1) ^ k) * rescale (-1) (halfSum χ m * (coshSeries m)⁻¹)) := by
    rw [map_mul, rescale_neg_one_inv_coshSeries]
    ring
  rw [e, map_neg, coeff_add_rescale_neg_one, ← mul_neg, mul_left_comm] at h
  rw [mul_left_cancel₀ two_ne_zero h, mul_neg]
  refine IsIntegral.neg ((mul_mem (sum_mem fun i _ => ?_) ?_ : _ ∈ taylorSubring algInt) k)
  · exact mul_mem (C_mem_taylorSubring (isIntegral_apply χ _))
      (pow_mem (exp_mem_taylorSubring _) i)
  · exact inv_mem_taylorSubring (coshSeries_mem _ m) (by
      rw [constantCoeff_coshSeries, inv_one]
      exact one_mem _)

end ComplementaryLemmas.GeneralizedBernoulli
