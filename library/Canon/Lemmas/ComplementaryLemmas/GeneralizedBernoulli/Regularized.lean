import Canon.Lemmas.ComplementaryLemmas.GeneralizedBernoulli.PolynomialForm
import Canon.Lemmas.ComplementaryLemmas.GeneralizedBernoulli.TaylorIntegral

/-!
# Denominators of generalised Bernoulli numbers

Let `χ` be a primitive Dirichlet character modulo `N`, with values in a subring `S` of the complex
numbers. The numbers `B_{n,χ} / n` lie in `S` as soon as `S` contains the inverse of a prime divisor
of `N`. The numbers `(1 - χ(c) c ^ n) B_{n,χ} / n` lie in `S` as soon as `S` contains the inverse of
the positive integer `c` prime to `N`.

## Main results

* `ComplementaryLemmas.GeneralizedBernoulli.bernoulli_div_mem`: the first of these statements.
* `ComplementaryLemmas.GeneralizedBernoulli.one_sub_mul_bernoulli_div_mem`: the second one.
-/

open Finset PowerSeries

open scoped Nat

namespace ComplementaryLemmas.GeneralizedBernoulli

variable {N : ℕ} {S : Subring ℂ}

/-- The multiples of a power series by power series with derivatives in a subring. -/
noncomputable abbrev multiples (S : Subring ℂ) (f : ℂ⟦X⟧) : Submodule (taylorSubring S) ℂ⟦X⟧ :=
  Submodule.span (taylorSubring S) {f}

/-- The multiples of a power series, written as products. -/
theorem mem_multiples {f g : ℂ⟦X⟧} : g ∈ multiples S f ↔ ∃ p ∈ taylorSubring S, p * f = g := by
  rw [Submodule.mem_span_singleton]
  exact ⟨fun ⟨p, hp⟩ => ⟨p, p.2, hp⟩, fun ⟨p, hp, h⟩ => ⟨⟨p, hp⟩, h⟩⟩

/-- Multiples of multiples are multiples. -/
theorem mul_mem_multiples {f g p : ℂ⟦X⟧} (hp : p ∈ taylorSubring S) (hg : g ∈ multiples S f) :
    p * g ∈ multiples S f :=
  Submodule.smul_mem _ (⟨p, hp⟩ : taylorSubring S) hg

/-- The powers of `e ^ x` whose exponents are multiples of `M` are one modulo `e ^ (M x) - 1`. -/
theorem exp_pow_mul_sub_one_mem (S : Subring ℂ) (M k : ℕ) :
    exp ℂ ^ (M * k) - 1 ∈ multiples S (exp ℂ ^ M - 1) :=
  mem_multiples.2 ⟨_, sum_mem fun i _ => pow_mem (pow_mem (exp_mem_taylorSubring S) M) i, by
    rw [pow_mul, geom_sum_mul]⟩

/-- Modulo `e ^ (M x) - 1`, the exponent of a power of `e ^ x` may be reduced modulo `M`. -/
theorem exp_pow_sub_exp_pow_mod_mem (S : Subring ℂ) (M m : ℕ) :
    exp ℂ ^ m - exp ℂ ^ (m % M) ∈ multiples S (exp ℂ ^ M - 1) := by
  have h := mul_mem_multiples (pow_mem (exp_mem_taylorSubring S) (m % M))
    (exp_pow_mul_sub_one_mem S M (m / M))
  rwa [mul_sub, mul_one, ← pow_add, Nat.mod_add_div] at h

/-- The numerator `∑ χ(a) e ^ (a x)` of the generating function. -/
noncomputable def charSum (χ : DirichletCharacter ℂ N) : ℂ⟦X⟧ :=
  ∑ a ∈ range N, C (χ ((a + 1 : ℕ) : ZMod N)) * exp ℂ ^ (a + 1)

/-- The generalised Bernoulli numbers as derivatives at zero. -/
theorem bernoulli_eq_coeff (χ : DirichletCharacter ℂ N) (n : ℕ) :
    χ.bernoulli n = n ! * coeff n (charSum χ * (expSubOneDivX N)⁻¹) := by
  have e : χ.bernoulli n = n ! * coeff n ((∑ a ∈ range N, χ ((a + 1 : ℕ) : ZMod N) •
      rescale ((a + 1 : ℕ) : ℂ) (exp ℂ)) * (expSubOneDivX N)⁻¹) := rfl
  rw [e, charSum]
  congr 4
  ext1 a
  rw [exp_pow_eq_rescale_exp, smul_eq_C_mul]

/-- The numerator as a sum over the classes modulo `N`, for `N` different from one. -/
theorem charSum_eq_sum [NeZero N] (hN : N ≠ 1) (χ : DirichletCharacter ℂ N) :
    charSum χ = ∑ j : ZMod N, C (χ j) * exp ℂ ^ j.val := by
  have h0 : χ 0 = 0 := χ.map_zero' hN
  exact sum_range_eq_sum_zmod (fun j a => C (χ j) * exp ℂ ^ a) fun a => by
    rw [h0, map_zero, zero_mul]

/-- The numbers `B_{n,χ} / n` as derivatives at zero, if the numerator is `p (e ^ (M x) - 1)` with a
divisor `M` of `N`. -/
theorem bernoulli_div_eq_coeff {χ : DirichletCharacter ℂ N} {M q : ℕ} (hN : M * q = N) (hN0 : N ≠ 0)
    {p : ℂ⟦X⟧} (hp : p * (exp ℂ ^ M - 1) = charSum χ) (m : ℕ) :
    χ.bernoulli (m + 1) / (m + 1 : ℕ) =
      m ! * coeff m (p * (∑ i ∈ range q, (exp ℂ ^ M) ^ i)⁻¹) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hN ▸ hN0))
  set Q : ℂ⟦X⟧ := ∑ i ∈ range q, (exp ℂ ^ M) ^ i with hQ
  have hQc : constantCoeff Q = q := by simp [hQ]
  have hE0 : constantCoeff (expSubOneDivX N) ≠ 0 := by
    rw [constantCoeff_expSubOneDivX]
    exact Nat.cast_ne_zero.2 hN0
  have hXE : X * expSubOneDivX N = Q * (exp ℂ ^ M - 1) := by
    rw [X_mul_expSubOneDivX, ← exp_pow_eq_rescale_exp, hQ, geom_sum_mul, ← pow_mul, hN]
  have hK : charSum χ * (expSubOneDivX N)⁻¹ = X * (p * Q⁻¹) := by
    symm
    rw [PowerSeries.eq_mul_inv_iff_mul_eq hE0, mul_right_comm, hXE, ← hp]
    have : Q * Q⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rwa [hQc])
    linear_combination p * (exp ℂ ^ M - 1) * this
  have hm : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m.succ_ne_zero
  rw [bernoulli_eq_coeff, hK, coeff_succ_X_mul, Nat.factorial_succ, Nat.cast_mul, mul_assoc,
    mul_div_cancel_left₀ _ hm]

/-- The numbers `B_{n,χ} / n` lie in `S` if the numerator is divisible by `e ^ (M x) - 1` and
`N / M` is invertible in `S`. -/
theorem bernoulli_div_mem_of_mem_multiples {χ : DirichletCharacter ℂ N} {M q : ℕ} (hN : M * q = N)
    (hN0 : N ≠ 0) (hq : (q : ℂ)⁻¹ ∈ S) (h : charSum χ ∈ multiples S (exp ℂ ^ M - 1)) {n : ℕ}
    (hn : n ≠ 0) : χ.bernoulli n / n ∈ S := by
  obtain ⟨p, hp, hp'⟩ := mem_multiples.1 h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  rw [bernoulli_div_eq_coeff hN hN0 hp']
  refine mul_mem hp (inv_mem_taylorSubring (sum_mem fun i _ => ?_) ?_) m
  · exact pow_mem (pow_mem (exp_mem_taylorSubring S) M) i
  · simpa using hq

/-- The values of a primitive character modulo `N` on a class modulo a proper divisor of `N` have
the sum zero. -/
theorem sum_fiber_eq_zero [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) {M : ℕ}
    (hM : M ∣ N) (hlt : M < N) (b : ZMod M) :
    ∑ j : ZMod N with ZMod.castHom hM (ZMod M) j = b, χ j = 0 := by
  have hf : ¬ χ.FactorsThrough M := fun h => by
    have : χ.conductor ≤ M := Nat.sInf_le h
    rw [(DirichletCharacter.isPrimitive_def χ).1 hχ] at this
    exact this.not_gt hlt
  rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hM, SetLike.not_le_iff_exists] at hf
  obtain ⟨u, hu, hu'⟩ := hf
  have hu1 : ZMod.castHom hM (ZMod M) u = 1 := by
    have := congrArg Units.val (MonoidHom.mem_ker.1 hu)
    simpa [ZMod.unitsMap_def] using this
  have hχu : χ u ≠ 1 := fun h => hu' (MonoidHom.mem_ker.2 (Units.ext (by simpa using h)))
  have hu2 : ZMod.castHom hM (ZMod M) (u⁻¹ : (ZMod N)ˣ) = 1 := by
    have := congrArg (ZMod.castHom hM (ZMod M)) u.inv_mul
    rwa [map_mul, hu1, mul_one, map_one] at this
  have h : χ u * ∑ j : ZMod N with ZMod.castHom hM (ZMod M) j = b, χ j =
      ∑ j : ZMod N with ZMod.castHom hM (ZMod M) j = b, χ j := by
    rw [mul_sum]
    refine sum_bij (fun j _ => u * j) (fun j hj => ?_) (fun i _ j _ h => u.mul_right_inj.1 h)
      (fun j hj => ⟨(u⁻¹ : (ZMod N)ˣ) * j, ?_, u.mul_inv_cancel_left j⟩)
      fun j _ => (map_mul χ _ _).symm
    · rw [mem_filter] at hj ⊢
      exact ⟨mem_univ _, by rw [map_mul, hu1, one_mul, hj.2]⟩
    · rw [mem_filter] at hj ⊢
      exact ⟨mem_univ _, by rw [map_mul, hu2, one_mul, hj.2]⟩
  exact (mul_left_eq_self₀.1 h).resolve_left hχu

/-- The numerator of a primitive character modulo `N` is divisible by `e ^ (M x) - 1`, for every
proper divisor `M` of `N`. -/
theorem charSum_mem_multiples [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (hS : ∀ j, χ j ∈ S) {M : ℕ} (hM : M ∣ N) (hlt : M < N) :
    charSum χ ∈ multiples S (exp ℂ ^ M - 1) := by
  have hM0 : M ≠ 0 := fun h => NeZero.ne N (Nat.eq_zero_of_zero_dvd (h ▸ hM))
  have : NeZero M := ⟨hM0⟩
  have hN1 : N ≠ 1 := by lia
  have h0 : ∑ j : ZMod N, C (χ j) * exp ℂ ^ (j.val % M) = 0 := by
    rw [← sum_fiberwise _ (fun j => ZMod.castHom hM (ZMod M) j)]
    refine sum_eq_zero fun b _ => ?_
    have h1 : ∑ j : ZMod N with ZMod.castHom hM (ZMod M) j = b, C (χ j) * exp ℂ ^ (j.val % M) =
        ∑ j : ZMod N with ZMod.castHom hM (ZMod M) j = b, C (χ j) * exp ℂ ^ b.val := by
      refine sum_congr rfl fun j hj => ?_
      rw [← (mem_filter.1 hj).2, ← ZMod.val_natCast, ZMod.natCast_val, ZMod.castHom_apply]
    rw [h1, ← sum_mul, ← map_sum, sum_fiber_eq_zero hχ hM hlt, map_zero, zero_mul]
  rw [charSum_eq_sum hN1, ← sub_zero (∑ j : ZMod N, C (χ j) * exp ℂ ^ j.val), ← h0,
    ← sum_sub_distrib]
  refine sum_mem fun j _ => ?_
  rw [← mul_sub]
  exact mul_mem_multiples (C_mem_taylorSubring (hS j)) (exp_pow_sub_exp_pow_mod_mem S M _)

/-- **The numbers `B_{n,χ} / n`**, for a primitive character `χ` modulo `N`, lie in every subring
that contains the values of `χ` and the inverse of a divisor `q ≠ 1` of `N`. -/
theorem bernoulli_div_mem [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (hS : ∀ j, χ j ∈ S) {q : ℕ} (hq : q ∣ N) (hq1 : q ≠ 1) (hqS : (q : ℂ)⁻¹ ∈ S) {n : ℕ}
    (hn : n ≠ 0) : χ.bernoulli n / n ∈ S := by
  obtain ⟨M, hM⟩ := hq
  have hN0 := NeZero.ne N
  have hM0 : M ≠ 0 := fun h => hN0 (by rw [hM, h, mul_zero])
  have hq0 : q ≠ 0 := fun h => hN0 (by rw [hM, h, zero_mul])
  refine bernoulli_div_mem_of_mem_multiples ((mul_comm M q).trans hM.symm) hN0 hqS
    (charSum_mem_multiples hχ hS ⟨q, by rw [hM, mul_comm]⟩ ?_) hn
  rw [hM]
  exact lt_mul_left (Nat.pos_of_ne_zero hM0) (by lia)

/-- Substituting a multiple of the variable does not change a constant. -/
theorem rescale_C (c a : ℂ) : rescale c (C a) = C a := by
  ext n
  rw [coeff_rescale, coeff_C]
  split_ifs with h
  · rw [h, pow_zero, one_mul]
  · rw [mul_zero]

/-- The numerator and its image under `x ↦ c x`, times `χ(c)`, agree modulo `e ^ (N x) - 1`. -/
theorem charSum_sub_rescale_mem [NeZero N] (hN1 : N ≠ 1) {χ : DirichletCharacter ℂ N}
    (hS : ∀ j, χ j ∈ S) {c : ℕ} (hc : c.Coprime N) :
    charSum χ - C (χ c) * rescale (c : ℂ) (charSum χ) ∈ multiples S (exp ℂ ^ N - 1) := by
  set u : (ZMod N)ˣ := ZMod.unitOfCoprime c hc with hu
  have hcu : (u : ZMod N) = c := ZMod.coe_unitOfCoprime c hc
  have h1 : charSum χ = ∑ j : ZMod N, C (χ (c * j)) * exp ℂ ^ (c * j : ZMod N).val := by
    rw [charSum_eq_sum hN1, ← hcu]
    exact (Equiv.sum_comp (Units.mulLeft u) fun j => C (χ j) * exp ℂ ^ j.val).symm
  have h2 : C (χ c) * rescale (c : ℂ) (charSum χ) =
      ∑ j : ZMod N, C (χ (c * j)) * exp ℂ ^ (c * j.val) := by
    rw [charSum_eq_sum hN1, map_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, ← exp_pow_eq_rescale_exp, ← pow_mul, map_mul χ, map_mul C, mul_assoc,
      rescale_C]
  rw [h2, h1, ← sum_sub_distrib]
  refine sum_mem fun j _ => ?_
  have hval : (c * j : ZMod N).val = (c * j.val) % N := by
    rw [← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [← mul_sub, hval, ← neg_sub (exp ℂ ^ (c * j.val)), mul_neg]
  exact neg_mem (mul_mem_multiples (C_mem_taylorSubring (hS _))
    (exp_pow_sub_exp_pow_mod_mem S N _))

/-- **The numbers `(1 - χ(c) c ^ n) B_{n,χ} / n`**, for a character `χ` modulo `N ≠ 1` and `c` prime
to `N`, lie in every subring that contains the values of `χ` and the inverse of `c`. -/
theorem one_sub_mul_bernoulli_div_mem [NeZero N] (hN1 : N ≠ 1) {χ : DirichletCharacter ℂ N}
    (hS : ∀ j, χ j ∈ S) {c : ℕ} (hc0 : c ≠ 0) (hc : c.Coprime N) (hcS : (c : ℂ)⁻¹ ∈ S) {n : ℕ}
    (hn : n ≠ 0) : (1 - χ c * c ^ n) * (χ.bernoulli n / n) ∈ S := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  have hc0' : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hc0
  set Q : ℂ⟦X⟧ := ∑ i ∈ range c, exp ℂ ^ (N * i) with hQ
  have hQmem : Q ∈ taylorSubring S :=
    sum_mem fun i _ => pow_mem (exp_mem_taylorSubring S) _
  have hQc : constantCoeff Q = c := by simp [hQ]
  have hQ0 : constantCoeff Q ≠ 0 := by rwa [hQc]
  have hE0 : constantCoeff (expSubOneDivX N) ≠ 0 := by
    rw [constantCoeff_expSubOneDivX]
    exact Nat.cast_ne_zero.2 (NeZero.ne N)
  have hE : expSubOneDivX N ≠ 0 := fun h => hE0 (by rw [h, map_zero])
  have hXE : X * expSubOneDivX N = exp ℂ ^ N - 1 := by
    rw [X_mul_expSubOneDivX, ← exp_pow_eq_rescale_exp]
  set K := charSum χ * (expSubOneDivX N)⁻¹ with hK
  have hKE : K * expSubOneDivX N = charSum χ := by
    rw [hK, mul_assoc, PowerSeries.inv_mul_cancel _ hE0, mul_one]
  have hcE : C (c : ℂ) * rescale (c : ℂ) (expSubOneDivX N) = Q * expSubOneDivX N := by
    have h := congrArg (rescale (c : ℂ)) hXE
    rw [map_mul, rescale_X, map_sub, map_one, map_pow, ← exp_pow_eq_rescale_exp] at h
    have h' : (exp ℂ ^ c) ^ N - 1 = Q * (exp ℂ ^ N - 1) := by
      simp only [hQ, pow_mul]
      rw [geom_sum_mul, pow_right_comm]
    rw [h', ← hXE, mul_left_comm Q, mul_comm (C (c : ℂ)), mul_assoc] at h
    exact mul_left_cancel₀ X_ne_zero h
  obtain ⟨p, hp, hp'⟩ : ∃ p ∈ taylorSubring S, p * (exp ℂ ^ N - 1) =
      charSum χ * Q - C (c * χ c) * rescale (c : ℂ) (charSum χ) := by
    refine mem_multiples.1 ?_
    have h1 : Q - C (c : ℂ) ∈ multiples S (exp ℂ ^ N - 1) := by
      have : Q - C (c : ℂ) = ∑ i ∈ range c, (exp ℂ ^ (N * i) - 1) := by
        rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, map_natCast]
      rw [this]
      exact sum_mem fun i _ => exp_pow_mul_sub_one_mem S N i
    have hF : charSum χ ∈ taylorSubring S := sum_mem fun a _ =>
      mul_mem (C_mem_taylorSubring (hS _)) (pow_mem (exp_mem_taylorSubring S) _)
    have h2 := add_mem (mul_mem_multiples hF h1) (mul_mem_multiples
      (C_mem_taylorSubring (natCast_mem S c)) (charSum_sub_rescale_mem hN1 hS hc))
    convert h2 using 1
    rw [map_mul]
    ring
  have hKE' := congrArg (rescale (c : ℂ)) hKE
  rw [map_mul] at hKE'
  have hmul : (K - C (χ c) * rescale (c : ℂ) K) * Q = X * p := by
    refine mul_right_cancel₀ hE ?_
    rw [map_mul] at hp'
    linear_combination Q * hKE - C (c : ℂ) * C (χ c) * hKE' - hp' +
      C (χ c) * rescale (c : ℂ) K * hcE - p * hXE
  have hfin : K - C (χ c) * rescale (c : ℂ) K = X * (p * Q⁻¹) := by
    rw [← mul_assoc, PowerSeries.eq_mul_inv_iff_mul_eq hQ0, hmul]
  have hcoeff := congrArg (coeff (m + 1)) hfin
  rw [map_sub, coeff_C_mul, coeff_rescale, coeff_succ_X_mul] at hcoeff
  have hmem := mul_mem hp (inv_mem_taylorSubring hQmem (by rwa [hQc])) m
  rw [← hcoeff] at hmem
  have hm : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m.succ_ne_zero
  rw [bernoulli_eq_coeff, ← hK, Nat.factorial_succ, Nat.cast_mul, mul_assoc ((m + 1 : ℕ) : ℂ),
    mul_div_cancel_left₀ _ hm]
  convert hmem using 1
  ring

end ComplementaryLemmas.GeneralizedBernoulli
