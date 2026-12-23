/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.Values
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.WeightProjector

/-!
# The integral linear forms are the integral combinations of the monomials

Let `U` be the quantum group of `sl₂` over `ℚ(q)`, with its integral form `U_Z` over `ℤ[q, q⁻¹]`,
and let the linear forms on `U` be multiplied through Kashiwara's coproduct. If a linear form that
comes from `O_{q⁻¹}(SL₂)` takes values in `ℤ[q, q⁻¹]` on `U_Z`, then its coefficients in the basis
of the monomials `c ^ l a ^ m b ^ n` and `c ^ l d ^ m b ^ n`, `m ≥ 1`, lie in `ℤ[q, q⁻¹]`.

The monomials are weight vectors for the two multiplications by `K`, and among those of the same two
weights the elements `F^(l) E^(n)`, respectively `E^(n) F^(l)`, of `U_Z` are dual to them.

## Main results

* `ComparisonTheorems.KashiwaraBasis.IsPairing.repr_mem_laurentSubalgebra`: the coefficients are integral.
-/

open scoped TensorProduct

noncomputable section

namespace ComparisonTheorems.KashiwaraBasis

open QuantumGroup QuantumSlTwo OqSL2

/-- The weight of the monomials for the left multiplication of the argument by `K`. -/
def leftWeight : (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ) → ℤ :=
  Sum.elim (fun p => p.2.1 + p.2.2 - p.1) fun p => p.2.2 - p.1 - (p.2.1 + 1)

/-- The weight of the monomials for the right multiplication of the argument by `K`. -/
def rightWeight : (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ) → ℤ :=
  Sum.elim (fun p => p.1 + p.2.1 - p.2.2) fun p => p.1 - (p.2.1 + 1) - p.2.2

/-- The element of the integral form `U_Z` that is dual to a monomial among the monomials of the
same weights: `F^(l) E^(n)` for `c ^ l a ^ m b ^ n` and `E^(n) F^(l)` for `c ^ l d ^ m b ^ n`. -/
def dualWord : (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ) → QuantumSlTwo (genericParameter ℚ) :=
  Sum.elim
    (fun p => dividedPowerB (genericParameter ℚ) (F (genericParameter ℚ)) p.1 *
      dividedPowerB (genericParameter ℚ) (E (genericParameter ℚ)) p.2.2)
    fun p => dividedPowerB (genericParameter ℚ) (E (genericParameter ℚ)) p.2.2 *
      dividedPowerB (genericParameter ℚ) (F (genericParameter ℚ)) p.1

/-- The dual elements lie in the integral form `U_Z`. -/
theorem dualWord_mem_integralForm (i : (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)) : dualWord i ∈ integralForm := by
  have hE : ∀ n, dividedPowerB (genericParameter ℚ) (E (genericParameter ℚ)) n ∈ integralForm :=
    fun n => Algebra.subset_adjoin (Or.inl (Or.inl ⟨n, rfl⟩))
  have hF : ∀ n, dividedPowerB (genericParameter ℚ) (F (genericParameter ℚ)) n ∈ integralForm :=
    fun n => Algebra.subset_adjoin (Or.inl (Or.inr ⟨n, rfl⟩))
  rcases i with p | p
  · exact mul_mem (hF _) (hE _)
  · exact mul_mem (hE _) (hF _)

namespace IsPairing

variable {D : QuantumSlTwo (genericParameter ℚ) →ₐ[RatFunc ℚ]
    QuantumSlTwo (genericParameter ℚ) ⊗[RatFunc ℚ] QuantumSlTwo (genericParameter ℚ)}
  {ρ : QuantumSlTwo (genericParameter ℚ) →ₐ[RatFunc ℚ] Matrix (Fin 2) (Fin 2) (RatFunc ℚ)}
  {Ψ : OqSL2 (RatFunc ℚ) (genericParameter ℚ)⁻¹ →ₗ[RatFunc ℚ]
    Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ))}
  (h : IsPairing D ρ Ψ)

include h

/-- The monomials are weight vectors for the left multiplication of the argument by `K`. -/
theorem apply_K_mul_monomial (i : (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ))
    (u : QuantumSlTwo (genericParameter ℚ)) :
    Ψ (monomial _ _ i) (K (genericParameter ℚ) * u) =
      RatFunc.X ^ leftWeight i * Ψ (monomial _ _ i) u := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hq : ((genericParameter ℚ : (RatFunc ℚ)ˣ) : RatFunc ℚ) = RatFunc.X := rfl
  rcases i with ⟨l, m, n⟩ | ⟨l, m, n⟩
  · have h1 := h.left_K_mul (h.left_K_mul (h.left_K_pow h.left_c.1 l) (h.left_K_pow h.left_a.1 m))
      (h.left_K_pow h.left_b.1 n) u
    rw [smul_mul_smul_comm, smul_mul_smul_comm, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hq] at h1
    refine h1.trans ?_
    congr 1
    simp only [leftWeight, Sum.elim_inl]
    rw [sub_eq_neg_add, zpow_add₀ hX, zpow_add₀ hX, zpow_neg, zpow_natCast, zpow_natCast,
      zpow_natCast, inv_pow, mul_assoc]
  · have h1 := h.left_K_mul (h.left_K_mul (h.left_K_pow h.left_c.1 l)
      (h.left_K_pow h.left_d.1 (m + 1))) (h.left_K_pow h.left_b.1 n) u
    rw [smul_mul_smul_comm, smul_mul_smul_comm, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hq] at h1
    refine h1.trans ?_
    congr 1
    simp only [leftWeight, Sum.elim_inr]
    rw [sub_eq_add_neg, sub_eq_add_neg, zpow_add₀ hX, zpow_add₀ hX, zpow_neg, zpow_neg,
      zpow_natCast, zpow_natCast, ← Nat.cast_succ, zpow_natCast, inv_pow, inv_pow, mul_comm,
      ← mul_assoc]

/-- The monomials are weight vectors for the right multiplication of the argument by `K`. -/
theorem apply_monomial_mul_K (i : (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ))
    (u : QuantumSlTwo (genericParameter ℚ)) :
    Ψ (monomial _ _ i) (u * K (genericParameter ℚ)) =
      RatFunc.X ^ rightWeight i * Ψ (monomial _ _ i) u := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hq : ((genericParameter ℚ : (RatFunc ℚ)ˣ) : RatFunc ℚ) = RatFunc.X := rfl
  rcases i with ⟨l, m, n⟩ | ⟨l, m, n⟩
  · have h1 := h.right_K_mul (h.right_K_mul (h.right_K_pow h.right_c.1 l)
      (h.right_K_pow h.right_a.1 m)) (h.right_K_pow h.right_b.1 n) u
    rw [smul_mul_smul_comm, smul_mul_smul_comm, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hq] at h1
    refine h1.trans ?_
    congr 1
    simp only [rightWeight, Sum.elim_inl]
    rw [sub_eq_add_neg, zpow_add₀ hX, zpow_add₀ hX, zpow_neg, zpow_natCast, zpow_natCast,
      zpow_natCast, inv_pow]
  · have h1 := h.right_K_mul (h.right_K_mul (h.right_K_pow h.right_c.1 l)
      (h.right_K_pow h.right_d.1 (m + 1))) (h.right_K_pow h.right_b.1 n) u
    rw [smul_mul_smul_comm, smul_mul_smul_comm, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hq] at h1
    refine h1.trans ?_
    congr 1
    simp only [rightWeight, Sum.elim_inr]
    rw [sub_eq_add_neg, sub_eq_add_neg, zpow_add₀ hX, zpow_add₀ hX, zpow_neg, zpow_neg,
      zpow_natCast, zpow_natCast, ← Nat.cast_succ, zpow_natCast, inv_pow, inv_pow]

/-- Among the monomials of the same weights, the dual elements are dual to the monomials. -/
theorem apply_monomial_dualWord (i j : (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)) (hP : leftWeight j = leftWeight i)
    (hQ : rightWeight j = rightWeight i) :
    Ψ (monomial _ _ j) (dualWord i) = if j = i then 1 else 0 := by
  have hn : ∀ n, qFactorial (genericParameter ℚ) n ≠ 0 := fun n =>
    qFactorial_ne_zero _ genericParameter_rat_zpow_eq_one n
  rcases i with ⟨l, m, n⟩ | ⟨l, m, n⟩ <;> rcases j with ⟨l', m', n'⟩ | ⟨l', m', n'⟩ <;>
    simp only [leftWeight, rightWeight, Sum.elim_inl, Sum.elim_inr] at hP hQ
  · have h1 := h.monomial_a_wordFE l' m' n' l 0 0 n
    rw [wordFE, torus, pow_zero, pow_zero, mul_one, mul_one, Nat.cast_zero, sub_zero, mul_zero,
      zpow_zero, Units.val_one, mul_one] at h1
    change Ψ (c ^ l' * a ^ m' * b ^ n') (dividedPowerB _ _ l * dividedPowerB _ _ n) = _
    rw [dividedPower_eq_inv_smul, dividedPower_eq_inv_smul, smul_mul_smul_comm, map_smul, h1,
      smul_eq_mul]
    by_cases h2 : l = l' ∧ n = n'
    · obtain ⟨rfl, rfl⟩ := h2
      have h3 : m' = m := by omega
      rw [if_pos ⟨rfl, rfl⟩, if_pos (by rw [h3]), ← mul_inv,
        inv_mul_cancel₀ (mul_ne_zero (hn l) (hn n))]
    · rw [if_neg h2, mul_zero, if_neg]
      rintro h3
      obtain ⟨rfl, -, rfl⟩ := by simpa using h3
      exact h2 ⟨rfl, rfl⟩
  · exact absurd hP (by omega)
  · exact absurd hP (by omega)
  · have h1 := h.monomial_d_wordEF l' (m' + 1) n' n 0 0 l
    rw [wordEF, torus, pow_zero, pow_zero, mul_one, mul_one, Nat.cast_zero, sub_zero, mul_zero,
      zpow_zero, Units.val_one, mul_one] at h1
    change Ψ (c ^ l' * d ^ (m' + 1) * b ^ n') (dividedPowerB _ _ n * dividedPowerB _ _ l) = _
    rw [dividedPower_eq_inv_smul, dividedPower_eq_inv_smul, smul_mul_smul_comm, map_smul, h1,
      smul_eq_mul]
    by_cases h2 : l = l' ∧ n = n'
    · obtain ⟨rfl, rfl⟩ := h2
      have h3 : m' = m := by omega
      rw [if_pos ⟨rfl, rfl⟩, if_pos (by rw [h3]), ← mul_inv, mul_comm (qFactorial _ l),
        inv_mul_cancel₀ (mul_ne_zero (hn n) (hn l))]
    · rw [if_neg h2, mul_zero, if_neg]
      rintro h3
      obtain ⟨rfl, -, rfl⟩ := by simpa using h3
      exact h2 ⟨rfl, rfl⟩

/-- **The integral linear forms are the integral combinations of the monomials**: if the linear
form of an element of `O_{q⁻¹}(SL₂)` takes values in `ℤ[q, q⁻¹]` on the integral form `U_Z`, then
the coefficients of the element in the basis of monomials lie in `ℤ[q, q⁻¹]`. -/
theorem repr_mem_laurentSubalgebra {x : OqSL2 (RatFunc ℚ) (genericParameter ℚ)⁻¹}
    (hx : ∀ u ∈ integralForm, Ψ x u ∈ laurentSubalgebra ℤ ℚ) (i : (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)) :
    (monomialBasis _ _).repr x i ∈ laurentSubalgebra ℤ ℚ := by
  refine coeff_mem_laurentSubalgebra (fun i => Ψ (monomial _ _ i)) leftWeight rightWeight
    h.apply_K_mul_monomial h.apply_monomial_mul_K dualWord dualWord_mem_integralForm
    h.apply_monomial_dualWord _ (fun u hu => ?_) i
  have h1 : Finsupp.linearCombination (RatFunc ℚ) (fun i => Ψ (monomial _ _ i))
      ((monomialBasis _ _).repr x) = Ψ x := by
    conv_rhs => rw [← (monomialBasis _ _).linearCombination_repr x]
    rw [coe_monomialBasis, Finsupp.apply_linearCombination]
    rfl
  rw [h1]
  exact hx u hu

end IsPairing

end ComparisonTheorems.KashiwaraBasis
