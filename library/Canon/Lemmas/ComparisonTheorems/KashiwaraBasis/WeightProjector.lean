/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.QuantumGroup.QuantumSlTwo.UpperGlobalBasis
import Canon.Lemmas.QuantumGroup.KBinomial

/-!
# Weight projectors in the integral form of `U_q(sl₂)`

The integral form `U_Z` of the quantum group of `sl₂` contains the binomial elements
`[K; c choose t]`. They act on the vectors of weight `N` by Gaussian binomial coefficients, so for a
finite set of weights some element of `U_Z` acts by `1` in one of them and by `0` in the others. A
linear form on the quantum group that takes values in `ℤ[q, q⁻¹]` on `U_Z` therefore has integral
components for the left and the right weights, and its coefficients in a family of linear forms that
is dual to elements of `U_Z` in each pair of weights are integral.

## Main results

* `ComparisonTheorems.KashiwaraBasis.kBinom_mem_integralForm`: the binomial elements lie in `U_Z`.
* `ComparisonTheorems.KashiwaraBasis.exists_projector`: the weight projectors.
* `ComparisonTheorems.KashiwaraBasis.coeff_mem_laurentSubalgebra`: the coefficients of an integral linear
  form are integral.
-/

open QuantumGroup QuantumSlTwo

noncomputable section

namespace ComparisonTheorems.KashiwaraBasis

/-- The indeterminate of `ℚ(q)` is not a root of unity. -/
theorem genericParameter_pow_ne_one (n : ℕ) (hn : n ≠ 0) : genericParameter ℚ ^ n ≠ 1 := fun h =>
  hn (by exact_mod_cast genericParameter_rat_zpow_eq_one n (by rw [zpow_natCast, h]))

/-- The binomial elements `[K; c choose t]` lie in the integral form `U_Z` of the quantum group of
`sl₂`. -/
theorem kBinom_mem_integralForm (c : ℤ) (t : ℕ) :
    kBinom (genericParameter ℚ) (K (genericParameter ℚ)) (Kinv (genericParameter ℚ)) c t ∈
      integralForm := by
  have hsmul : ∀ a ∈ laurentSubalgebra ℤ ℚ, ∀ x ∈ integralForm, a • x ∈ integralForm :=
    fun a ha x hx => integralForm.smul_mem hx ⟨a, ha⟩
  have h := KBinomial.kBinom_mem (v := genericParameter ℚ) (E := E (genericParameter ℚ))
    (F := F (genericParameter ℚ)) genericParameter_pow_ne_one (K_mul_Kinv _) (Kinv_mul_K _)
    (K_mul_E _) (K_mul_F _) (E_mul_F_sub_F_mul_E _) integralForm.toSubring
    (fun n => Algebra.subset_adjoin (Or.inl (Or.inl ⟨n, rfl⟩)))
    (fun n => Algebra.subset_adjoin (Or.inl (Or.inr ⟨n, rfl⟩)))
    (Algebra.subset_adjoin (Or.inr (Or.inr rfl)))
    (hsmul _ genericParameter_mem_laurentSubalgebra)
    (hsmul _ (by simpa using genericParameter_inv_mem_laurentSubalgebra)) c t
  exact h

variable {φ : Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ))} {N : ℤ}

/-- If left multiplication of the argument by `K` multiplies a linear form on the quantum group by
`q ^ N`, then left multiplication by `K⁻¹` multiplies it by `q ^ (-N)`. -/
theorem apply_Kinv_mul (h : ∀ x, φ (K (genericParameter ℚ) * x) = RatFunc.X ^ N * φ x)
    (x : QuantumSlTwo (genericParameter ℚ)) :
    φ (Kinv (genericParameter ℚ) * x) = RatFunc.X ^ (-N) * φ x := by
  have h1 := h (Kinv (genericParameter ℚ) * x)
  rw [← mul_assoc, K_mul_Kinv, one_mul] at h1
  rw [h1, ← mul_assoc, ← zpow_add₀ RatFunc.X_ne_zero, neg_add_cancel, zpow_zero, one_mul]

/-- If right multiplication of the argument by `K` multiplies a linear form on the quantum group by
`q ^ N`, then right multiplication by `K⁻¹` multiplies it by `q ^ (-N)`. -/
theorem apply_mul_Kinv (h : ∀ x, φ (x * K (genericParameter ℚ)) = RatFunc.X ^ N * φ x)
    (x : QuantumSlTwo (genericParameter ℚ)) :
    φ (x * Kinv (genericParameter ℚ)) = RatFunc.X ^ (-N) * φ x := by
  have h1 := h (x * Kinv (genericParameter ℚ))
  rw [mul_assoc, Kinv_mul_K, mul_one] at h1
  rw [h1, ← mul_assoc, ← zpow_add₀ RatFunc.X_ne_zero, neg_add_cancel, zpow_zero, one_mul]

/-- The scalar by which the binomial element `[K; c choose t]` acts in the weight `N`: the same
expression in `q ^ N` and `q ^ (-N)` in place of `K` and `K⁻¹`. -/
def kBinomValue (c : ℤ) (t : ℕ) (N : ℤ) : RatFunc ℚ :=
  kBinom (genericParameter ℚ) (RatFunc.X ^ N : RatFunc ℚ) (RatFunc.X ^ (-N)) c t

/-- On a linear form of weight `N` for the left multiplication by `K`, the left multiplication by
`[K; c choose t]` is a scalar. -/
theorem apply_kBinom_mul (h : ∀ x, φ (K (genericParameter ℚ) * x) = RatFunc.X ^ N * φ x) (c : ℤ)
    (t : ℕ) (x : QuantumSlTwo (genericParameter ℚ)) :
    φ (kBinom (genericParameter ℚ) (K (genericParameter ℚ)) (Kinv (genericParameter ℚ)) c t * x) =
      kBinomValue c t N * φ x := by
  rw [kBinomValue]
  induction t generalizing x with
  | zero => simp [kBinom]
  | succ t ih =>
    rw [kBinom, mul_assoc, ih, kBinom, mul_assoc]
    congr 1
    simp only [kBracket, smul_mul_assoc, sub_mul, map_smul, map_sub, h, apply_Kinv_mul h,
      smul_eq_mul]
    ring

/-- On a linear form of weight `N` for the right multiplication by `K`, the right multiplication by
`[K; c choose t]` is a scalar. -/
theorem apply_mul_kBinom (h : ∀ x, φ (x * K (genericParameter ℚ)) = RatFunc.X ^ N * φ x) (c : ℤ)
    (t : ℕ) (x : QuantumSlTwo (genericParameter ℚ)) :
    φ (x * kBinom (genericParameter ℚ) (K (genericParameter ℚ)) (Kinv (genericParameter ℚ)) c t) =
      kBinomValue c t N * φ x := by
  rw [kBinomValue]
  induction t generalizing x with
  | zero => simp [kBinom]
  | succ t ih =>
    rw [kBinom, ← mul_assoc, kBinom]
    simp only [kBracket, mul_smul_comm, mul_sub, map_smul, map_sub, h, apply_mul_Kinv h,
      smul_eq_mul, ih]
    ring

/-- In the weight `n - c` with `n ≥ 0` the scalar of `[K; c choose t]` is the Gaussian binomial
coefficient `n` over `t`. -/
theorem kBinomValue_eq_qBinomial (c : ℤ) (t n : ℕ) :
    kBinomValue c t (n - c) = qBinomial (genericParameter ℚ) n t := by
  have h := KBinomial.kBinom_smul_eq (k := RatFunc ℚ) (U := RatFunc ℚ) (M := RatFunc ℚ)
    (K := (RatFunc.X : RatFunc ℚ) ^ ((n : ℤ) - c))
    (K' := (RatFunc.X : RatFunc ℚ) ^ (-((n : ℤ) - c)))
    (x := 1) genericParameter_pow_ne_one ((n : ℤ) - c) rfl rfl c t
  rw [smul_eq_mul, mul_one, smul_eq_mul, mul_one, sub_add_cancel] at h
  rw [kBinomValue, h, KBinomial.prod_qInt_eq_qBinomial genericParameter_pow_ne_one]

/-- The element `h` of the quantum group acts in the weight `N` by the scalar `s N`: it multiplies
by `s N` the linear forms of weight `N` for the left multiplication, and those of weight `N` for the
right multiplication of the argument. -/
def ActsByWeight (h : QuantumSlTwo (genericParameter ℚ)) (s : ℤ → RatFunc ℚ) : Prop :=
  ∀ (φ : Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ))) (N : ℤ),
    ((∀ x, φ (K (genericParameter ℚ) * x) = RatFunc.X ^ N * φ x) → ∀ x, φ (h * x) = s N * φ x) ∧
      ((∀ x, φ (x * K (genericParameter ℚ)) = RatFunc.X ^ N * φ x) → ∀ x, φ (x * h) = s N * φ x)

/-- **Interpolation on the weights.** For a weight `N₀`, a natural number `T` and a sequence `g` of
Laurent polynomials with integer coefficients, some element of the integral form `U_Z` acts in the
weight `N₀ + t` by `g t`, for all `t < T`. -/
theorem exists_actsByWeight (N₀ : ℤ) (g : ℕ → RatFunc ℚ) (hg : ∀ t, g t ∈ laurentSubalgebra ℤ ℚ)
    (T : ℕ) : ∃ h ∈ integralForm, ∃ s : ℤ → RatFunc ℚ, ActsByWeight h s ∧
      (∀ n : ℕ, s (N₀ + n) ∈ laurentSubalgebra ℤ ℚ) ∧ ∀ t < T, s (N₀ + t) = g t := by
  induction T with
  | zero =>
    exact ⟨0, zero_mem _, fun _ => 0, fun φ N => ⟨fun _ x => by simp, fun _ x => by simp⟩,
      fun _ => zero_mem _, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  | succ T ih =>
    obtain ⟨h, hh, s, hs, hsA, hsg⟩ := ih
    have hval : ∀ n : ℕ, kBinomValue (-N₀) T (N₀ + n) = qBinomial (genericParameter ℚ) n T :=
      fun n => by rw [← kBinomValue_eq_qBinomial (-N₀) T n, sub_neg_eq_add, add_comm]
    have hmem : ∀ n : ℕ, qBinomial (genericParameter ℚ) n T ∈ laurentSubalgebra ℤ ℚ := fun n =>
      qBinomial_mem (laurentSubalgebra ℤ ℚ) _ genericParameter_mem_laurentSubalgebra
        genericParameter_inv_mem_laurentSubalgebra n T
    have ha : g T - s (N₀ + T) ∈ laurentSubalgebra ℤ ℚ := sub_mem (hg T) (hsA T)
    refine ⟨h + (g T - s (N₀ + T)) • kBinom (genericParameter ℚ) (K (genericParameter ℚ))
        (Kinv (genericParameter ℚ)) (-N₀) T,
      add_mem hh (integralForm.smul_mem (kBinom_mem_integralForm _ _) ⟨_, ha⟩),
      fun N => s N + (g T - s (N₀ + T)) * kBinomValue (-N₀) T N, fun φ N => ⟨fun hφ x => ?_,
        fun hφ x => ?_⟩, fun n => ?_, fun t ht => ?_⟩
    · rw [add_mul, map_add, (hs φ N).1 hφ, smul_mul_assoc, map_smul, apply_kBinom_mul hφ,
        smul_eq_mul]
      ring
    · rw [mul_add, map_add, (hs φ N).2 hφ, mul_smul_comm, map_smul, apply_mul_kBinom hφ,
        smul_eq_mul]
      ring
    · beta_reduce
      rw [hval]
      exact add_mem (hsA n) (mul_mem ha (hmem n))
    · beta_reduce
      rw [hval]
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h1 | rfl
      · rw [qBinomial_eq_zero_of_lt _ h1, mul_zero, add_zero, hsg t h1]
      · rw [qBinomial_self, mul_one, add_sub_cancel]

/-- **Weight projectors.** For a finite set `W` of weights and a weight `p`, some element of the
integral form `U_Z` acts by `1` in the weight `p` and by `0` in the other weights in `W`. -/
theorem exists_projector (W : Finset ℤ) (p : ℤ) : ∃ h ∈ integralForm, ∃ s : ℤ → RatFunc ℚ,
    ActsByWeight h s ∧ ∀ N ∈ W, s N = if N = p then 1 else 0 := by
  obtain ⟨N₀, hN₀⟩ := W.bddBelow
  obtain ⟨N₁, hN₁⟩ := W.bddAbove
  obtain ⟨h, hh, s, hs, -, hsg⟩ := exists_actsByWeight N₀ (fun t => if N₀ + t = p then 1 else 0)
    (fun t => by split_ifs; exacts [one_mem _, zero_mem _]) ((N₁ - N₀).toNat + 1)
  refine ⟨h, hh, s, hs, fun N hN => ?_⟩
  have h0 := hN₀ hN
  have h1 := hN₁ hN
  obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr h0)
  have h2 : N = N₀ + t := by omega
  rw [h2, hsg t (by omega)]

/-- **Integral coefficients.** Let `φ i` be linear forms on the quantum group of the weights `P i`
and `Q i` for the left and for the right multiplication of the argument, and let `y i` be elements
of the integral form `U_Z` with `φ j (y i) = δ i j` for all `i`, `j` of the same two weights. If a
combination of the `φ i` takes values in `ℤ[q, q⁻¹]` on `U_Z`, then its coefficients lie in
`ℤ[q, q⁻¹]`. -/
theorem coeff_mem_laurentSubalgebra {ι : Type*} [DecidableEq ι]
    (φ : ι → Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ))) (P Q : ι → ℤ)
    (hP : ∀ i x, φ i (K (genericParameter ℚ) * x) = RatFunc.X ^ P i * φ i x)
    (hQ : ∀ i x, φ i (x * K (genericParameter ℚ)) = RatFunc.X ^ Q i * φ i x)
    (y : ι → QuantumSlTwo (genericParameter ℚ)) (hy : ∀ i, y i ∈ integralForm)
    (hφ : ∀ i j, P j = P i → Q j = Q i → φ j (y i) = if j = i then 1 else 0) (g : ι →₀ RatFunc ℚ)
    (hg : ∀ x ∈ integralForm, Finsupp.linearCombination (RatFunc ℚ) φ g x ∈ laurentSubalgebra ℤ ℚ)
    (i : ι) : g i ∈ laurentSubalgebra ℤ ℚ := by
  obtain ⟨h, hh, s, hs, hsW⟩ := exists_projector (g.support.image P) (P i)
  obtain ⟨h', hh', s', hs', hsW'⟩ := exists_projector (g.support.image Q) (Q i)
  have h1 := hg _ (mul_mem (mul_mem hh (hy i)) hh')
  have h2 : Finsupp.linearCombination (RatFunc ℚ) φ g (h * y i * h') = g i := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply]
    have h3 : ∀ j ∈ g.support, (g j • φ j) (h * y i * h') = if j = i then g i else 0 := by
      intro j hj
      rw [LinearMap.smul_apply, (hs' (φ j) (Q j)).2 (hQ j), (hs (φ j) (P j)).1 (hP j),
        hsW' _ (Finset.mem_image_of_mem Q hj), hsW _ (Finset.mem_image_of_mem P hj), smul_eq_mul]
      by_cases h4 : P j = P i
      · by_cases h5 : Q j = Q i
        · rw [if_pos h4, if_pos h5, hφ i j h4 h5]
          split_ifs with h6
          · rw [h6, one_mul, one_mul, mul_one]
          · rw [mul_zero, mul_zero, mul_zero]
        · rw [if_neg h5, zero_mul, mul_zero, if_neg fun h6 => h5 (by rw [h6])]
      · rw [if_neg h4, zero_mul, mul_zero, mul_zero, if_neg fun h6 => h4 (by rw [h6])]
    rw [Finset.sum_congr rfl h3, Finset.sum_ite_eq' g.support i]
    split_ifs with h4
    · rfl
    · exact (Finsupp.notMem_support_iff.mp h4).symm
  rwa [h2] at h1

end ComparisonTheorems.KashiwaraBasis
