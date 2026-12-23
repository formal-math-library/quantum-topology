/-
The monomials of `O_q(SL₂)` are fixed by the bar involution of linear forms.
-/
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.Values
import Canon.Lemmas.QuantumGroup.QuantumSlTwo.WeylCoeff

/-!
# The bar involution of linear forms fixes the monomials of `O_q(SL₂)`

The bar involution `φ ↦ φ̄` of the linear forms on the quantum group `U` of `sl₂` over `ℚ(q)` is
given by `φ̄ (x) = bar (φ (bar x))`.  It fixes the linear forms of the monomials `c ^ l a ^ m b ^ n`
and `c ^ l d ^ m b ^ n`: their values at the elements `F ^ i K ^ s E ^ j`, respectively
`E ^ j K ^ s F ^ i`, are fixed when `q` and `K` are replaced by their inverses.

## Main results

* `IsPairing.barForm_monomial`: the bar involution fixes the linear forms of the monomials.
-/

open scoped TensorProduct

namespace ComparisonTheorems.KashiwaraBasis

open QuantumGroup QuantumSlTwo OqSL2

/-- The linear form `x ↦ bar (φ (bar x))` on the quantum group of `sl₂` over `ℚ(q)`. -/
noncomputable def barForm (φ : Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ))) :
    Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ)) where
  toFun x := ratFuncBar (φ (barInvolution x))
  map_add' x y := by rw [map_add, map_add, map_add]
  map_smul' r x := by
    rw [barInvolution_smul, map_smul, smul_eq_mul, map_mul, ratFuncBar_ratFuncBar, RingHom.id_apply,
      smul_eq_mul]

/-- The bar involution on the elements `K ^ s K⁻¹ ^ r`. -/
theorem barInvolution_torus (s r : ℕ) :
    barInvolution (torus (genericParameter ℚ) s r) = torus (genericParameter ℚ) r s := by
  have hc : Commute (Kinv (genericParameter ℚ)) (K (genericParameter ℚ)) :=
    (Kinv_mul_K _).trans (K_mul_Kinv _).symm
  have hK : barInvolution (K (genericParameter ℚ)) = Kinv (genericParameter ℚ) := by
    simp [barInvolution, barHom]
  have hKinv : barInvolution (Kinv (genericParameter ℚ)) = K (genericParameter ℚ) := by
    simp [barInvolution, barHom]
  rw [torus, torus, map_mul, map_pow, map_pow, hK, hKinv, (hc.pow_pow s r).eq]

/-- The bar involution fixes `E` and `F`. -/
theorem barInvolution_E_F :
    barInvolution (E (genericParameter ℚ)) = E (genericParameter ℚ) ∧
      barInvolution (F (genericParameter ℚ)) = F (genericParameter ℚ) := by
  simp [barInvolution, barHom]

/-- The bar involution of `ℚ(q)` fixes the quantum factorials at the indeterminate. -/
theorem ratFuncBar_qFactorial_generic (n : ℕ) :
    ratFuncBar (qFactorial (genericParameter ℚ) n) = qFactorial (genericParameter ℚ) n := by
  rw [map_qFactorial, units_map_ratFuncBar_genericParameter, qFactorial_inv]

/-- The bar involution of `ℚ(q)` on the powers of the indeterminate. -/
theorem ratFuncBar_genericParameter_zpow (m : ℤ) :
    ratFuncBar ((genericParameter ℚ ^ m : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
      ((genericParameter ℚ ^ (-m) : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
  rw [map_val_zpow, units_map_ratFuncBar_genericParameter, inv_zpow, zpow_neg]

variable {D : QuantumSlTwo (genericParameter ℚ) →ₐ[RatFunc ℚ]
    QuantumSlTwo (genericParameter ℚ) ⊗[RatFunc ℚ] QuantumSlTwo (genericParameter ℚ)}
  {ρ : QuantumSlTwo (genericParameter ℚ) →ₐ[RatFunc ℚ] Matrix (Fin 2) (Fin 2) (RatFunc ℚ)}
  {Ψ : OqSL2 (RatFunc ℚ) (genericParameter ℚ)⁻¹ →ₗ[RatFunc ℚ]
    Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ))}

/-- The bar involution fixes the linear form of the monomial `c ^ l a ^ m b ^ n`. -/
theorem IsPairing.barForm_monomial_a (h : IsPairing D ρ Ψ) (l m n : ℕ) :
    barForm (Ψ (c ^ l * a ^ m * b ^ n)) = Ψ (c ^ l * a ^ m * b ^ n) := by
  refine dual_ext_F_K_E fun i s r j => ?_
  have h1 : barInvolution (wordFE (genericParameter ℚ) i s r j) =
      wordFE (genericParameter ℚ) i r s j := by
    rw [wordFE, wordFE, map_mul, map_mul, map_pow, map_pow, barInvolution_E_F.1,
      barInvolution_E_F.2, barInvolution_torus]
  change ratFuncBar (Ψ _ (barInvolution _)) = _
  rw [h1, h.monomial_a_wordFE, h.monomial_a_wordFE]
  split_ifs
  · rw [map_mul, map_mul, ratFuncBar_qFactorial_generic, ratFuncBar_qFactorial_generic,
      ratFuncBar_genericParameter_zpow, ← mul_neg, neg_sub]
  · exact map_zero _

/-- The bar involution fixes the linear form of the monomial `c ^ l d ^ m b ^ n`. -/
theorem IsPairing.barForm_monomial_d (h : IsPairing D ρ Ψ) (l m n : ℕ) :
    barForm (Ψ (c ^ l * d ^ m * b ^ n)) = Ψ (c ^ l * d ^ m * b ^ n) := by
  refine dual_ext_E_K_F fun j s r i => ?_
  have h1 : barInvolution (wordEF (genericParameter ℚ) j s r i) =
      wordEF (genericParameter ℚ) j r s i := by
    rw [wordEF, wordEF, map_mul, map_mul, map_pow, map_pow, barInvolution_E_F.1,
      barInvolution_E_F.2, barInvolution_torus]
  change ratFuncBar (Ψ _ (barInvolution _)) = _
  rw [h1, h.monomial_d_wordEF, h.monomial_d_wordEF]
  split_ifs
  · rw [map_mul, map_mul, ratFuncBar_qFactorial_generic, ratFuncBar_qFactorial_generic,
      ratFuncBar_genericParameter_zpow, ← mul_neg, neg_sub]
  · exact map_zero _

/-- The bar involution fixes the linear forms of the monomials of `O_{q⁻¹}(SL₂)`. -/
theorem IsPairing.barForm_monomial (h : IsPairing D ρ Ψ) (s : (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)) :
    barForm (Ψ (monomial _ _ s)) = Ψ (monomial _ _ s) := by
  rcases s with p | p
  · exact h.barForm_monomial_a _ _ _
  · exact h.barForm_monomial_d _ _ _

end ComparisonTheorems.KashiwaraBasis
