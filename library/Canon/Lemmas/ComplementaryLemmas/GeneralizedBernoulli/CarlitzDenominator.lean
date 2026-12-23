import Canon.Lemmas.ComplementaryLemmas.GeneralizedBernoulli.CarlitzTwo
import Canon.NumberTheory.LSeries.DirichletValue

/-!
# Carlitz's denominators

For a primitive Dirichlet character `χ ≠ 1` and a positive integer `n` with `χ(-1) = (-1) ^ n`, the
product of Carlitz's denominator `d` and of `B_{n,χ} / n` is an algebraic integer.

See more: Stein, *Modular Forms: A Computational Approach*, Theorem 5.7.

## Main results

* `ComplementaryLemmas.GeneralizedBernoulli.isIntegral_carlitzDenominator_div_mul`: this statement.
-/

namespace ComplementaryLemmas.GeneralizedBernoulli

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} {n : ℕ}

omit [NeZero N] in
/-- A positive integer with at most one prime divisor is one or a power of a prime. -/
theorem exists_eq_prime_pow (h0 : N ≠ 0) (h1 : N ≠ 1) (h : ¬ 2 ≤ N.primeFactors.card) :
    ∃ p k : ℕ, p.Prime ∧ N = p ^ (k + 1) := by
  have hcard : N.primeFactors.card = 1 := by
    have : N.primeFactors.card ≠ 0 := by
      rw [Finset.card_ne_zero, Nat.nonempty_primeFactors]
      lia
    lia
  obtain ⟨p, k, hp, hk, hN⟩ := (isPrimePow_nat_iff N).1
    (isPrimePow_iff_card_primeFactors_eq_one.2 hcard)
  exact ⟨p, k - 1, hp, by rw [Nat.sub_add_cancel hk, hN]⟩

/-- The value at `1 + p`, for the least prime divisor `p` of a prime power `N`, of the primitive
character that induces a primitive character modulo `N`. -/
theorem primitiveCharacter_one_add_minFac (hχ : χ.IsPrimitive) (h1 : N ≠ 1)
    (h : ¬ 2 ≤ N.primeFactors.card) :
    χ.primitiveCharacter (1 + χ.conductor.minFac) = χ (1 + N.minFac) := by
  obtain ⟨p, k, hp, hN⟩ := exists_eq_prime_pow (NeZero.ne N) h1 h
  have hmin : N.minFac = p := by rw [hN, hp.pow_minFac k.succ_ne_zero]
  have hcop : IsCoprime (1 + p : ℤ) N := by
    have : (1 + p).Coprime N := hN ▸ Nat.Coprime.pow_right (k + 1) (by simp)
    exact_mod_cast Nat.isCoprime_iff_coprime.2 this
  have hval := DirichletCharacter.primitiveCharacter_apply_of_isCoprime χ hcop
  push_cast at hval
  have hmin' : χ.conductor.minFac = p := by rw [(DirichletCharacter.isPrimitive_def χ).1 hχ, hmin]
  rw [hmin', hmin, hval]

/-- **Carlitz's theorem**: the number `d B_{n,χ} / n` is an algebraic integer. -/
theorem isIntegral_carlitzDenominator_div_mul (h : IsPrimitiveOfParity χ n) :
    IsIntegral ℤ (χ.carlitzDenominator n / n * χ.bernoulli n) := by
  have hn : n ≠ 0 := h.pos.ne'
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hc : χ.conductor = N := (DirichletCharacter.isPrimitive_def χ).1 h.isPrimitive
  have hN1 : N ≠ 1 := by
    rintro rfl
    exact h.ne_one (DirichletCharacter.level_one χ)
  rw [div_mul_eq_mul_div, mul_div_assoc, DirichletCharacter.carlitzDenominator]
  split_ifs with h1 h2 h3 h4
  · obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 h1
    rw [hc, Nat.mem_primeFactors] at hp hq
    rw [one_mul]
    exact isIntegral_bernoulli_div h.isPrimitive hp.1 hq.1 hpq hp.2.1 hq.2.1 hn
  · rw [hc] at h2
    subst h2
    exact isIntegral_two_mul_bernoulli_div (m := 1) one_ne_zero h.isPrimitive hn
  · rw [hc] at h1 h2 h3
    obtain ⟨p, k, hp, hN⟩ := exists_eq_prime_pow (NeZero.ne N) hN1 h1
    have hp2 : p = 2 := by
      have := h3.resolve_right hN1
      rwa [hN, hp.pow_minFac k.succ_ne_zero] at this
    subst hp2
    rw [one_mul]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := by
      rcases k with _ | _ | m
      · have hsub : Subsingleton (ZMod N)ˣ := by
          rw [hN]
          exact inferInstanceAs (Subsingleton (ZMod 2)ˣ)
        refine absurd (MulChar.ext fun u => ?_) h.ne_one
        rw [Subsingleton.elim u 1, Units.val_one, map_one, map_one]
      · exact absurd hN h2
      · exact ⟨m, rfl⟩
    obtain rfl : N = 4 * (2 * 2 ^ m) := by rw [hN]; ring
    exact isIntegral_bernoulli_div_of_even (by positivity) (even_two_mul _) h.isPrimitive hn
      h.map_neg_one
  · rw [hc] at h3 h4 ⊢
    have e : (n : ℂ) * N * (χ.bernoulli n / n) = N * χ.bernoulli n := by field_simp
    rw [e]
    refine isIntegral_prime_mul_bernoulli h.isPrimitive h4 (fun h2 => h3 (Or.inl ?_)) hn
    rw [h2]
    exact Nat.minFac_two
  · rw [hc] at h1 h3 h4
    obtain ⟨p, k, hp, hN⟩ := exists_eq_prime_pow (NeZero.ne N) hN1 h1
    have hmin : N.minFac = p := by rw [hN, hp.pow_minFac k.succ_ne_zero]
    rw [primitiveCharacter_one_add_minFac h.isPrimitive hN1 h1, hmin]
    exact isIntegral_one_sub_mul_bernoulli_div h.isPrimitive hp
      (fun h' => h3 (Or.inl (hmin.trans h'))) hN hn

omit [NeZero N] in
/-- Carlitz's denominators of the primitive characters modulo `N` are values of one polynomial with
rational coefficients at `χ(1 + p)`, for the least prime divisor `p` of `N`. -/
theorem exists_carlitzDenominator_eq (N n : ℕ) [NeZero N] (h1 : N ≠ 1) :
    ∃ a b : ℚ, ∀ χ : DirichletCharacter ℂ N, χ.IsPrimitive →
      χ.carlitzDenominator n = a + b * χ (1 + N.minFac) := by
  by_cases h2 : 2 ≤ N.primeFactors.card
  · refine ⟨1, 0, fun χ hχ => ?_⟩
    rw [DirichletCharacter.carlitzDenominator, if_pos (by rwa [hχ])]
    simp
  by_cases h3 : N = 4
  · refine ⟨2, 0, fun χ hχ => ?_⟩
    rw [DirichletCharacter.carlitzDenominator, if_neg (by rwa [hχ]), if_pos (by rwa [hχ])]
    simp
  by_cases h4 : N.minFac = 2 ∨ N = 1
  · refine ⟨1, 0, fun χ hχ => ?_⟩
    rw [DirichletCharacter.carlitzDenominator, if_neg (by rwa [hχ]), if_neg (by rwa [hχ]),
      if_pos (by rwa [hχ])]
    simp
  by_cases h5 : N.Prime
  · refine ⟨n * N, 0, fun χ hχ => ?_⟩
    rw [DirichletCharacter.carlitzDenominator, if_neg (by rwa [hχ]), if_neg (by rwa [hχ]),
      if_neg (by rwa [hχ]), if_pos (by rwa [hχ]), hχ]
    simp
  · refine ⟨1, -1, fun χ hχ => ?_⟩
    rw [DirichletCharacter.carlitzDenominator, if_neg (by rwa [hχ]), if_neg (by rwa [hχ]),
      if_neg (by rwa [hχ]), if_neg (by rwa [hχ]), primitiveCharacter_one_add_minFac hχ h1 h2]
    push_cast
    ring

end ComplementaryLemmas.GeneralizedBernoulli
