/-
The integral form of the coordinate ring of `SL₂` is spanned by the monomials.
-/
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.IntegralCoefficients
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.IntegralProduct

/-!
# The monomials span the integral linear forms

Let `U` be the quantum group of `sl₂` over `ℚ(q)`, with its integral form `U_Z` over `ℤ[q, q⁻¹]`,
and let the linear forms on `U` be multiplied through Kashiwara's coproduct.  The linear form of an
element of `O_{q⁻¹}(SL₂)` takes values in `ℤ[q, q⁻¹]` on `U_Z` if and only if the coefficients of
the element in the basis of the monomials `c ^ l a ^ m b ^ n` and `c ^ l d ^ m b ^ n`, `m ≥ 1`, lie
in `ℤ[q, q⁻¹]`.

## Main results

* `ComparisonTheorems.KashiwaraBasis.IsPairing.forall_apply_mem_iff`: the integral linear forms are the
  integral combinations of the monomials.
-/

open scoped TensorProduct

noncomputable section

namespace ComparisonTheorems.KashiwaraBasis

open QuantumGroup QuantumSlTwo OqSL2

/-- The linear form of an element of `O_{q⁻¹}(SL₂)` in terms of its coefficients in the basis of
monomials. -/
theorem apply_eq_linearCombination
    (Ψ : OqSL2 (RatFunc ℚ) (genericParameter ℚ)⁻¹ →ₗ[RatFunc ℚ]
      Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ)))
    (x : OqSL2 (RatFunc ℚ) (genericParameter ℚ)⁻¹) :
    Ψ x = Finsupp.linearCombination (RatFunc ℚ) (fun i => Ψ (monomial _ _ i))
      ((monomialBasis _ _).repr x) := by
  conv_lhs => rw [← (monomialBasis _ _).linearCombination_repr x]
  rw [coe_monomialBasis, Finsupp.apply_linearCombination]
  rfl

namespace IsPairing

variable {D : QuantumSlTwo (genericParameter ℚ) →ₐ[RatFunc ℚ]
    QuantumSlTwo (genericParameter ℚ) ⊗[RatFunc ℚ] QuantumSlTwo (genericParameter ℚ)}
  {ρ : QuantumSlTwo (genericParameter ℚ) →ₐ[RatFunc ℚ] Matrix (Fin 2) (Fin 2) (RatFunc ℚ)}
  {Ψ : OqSL2 (RatFunc ℚ) (genericParameter ℚ)⁻¹ →ₗ[RatFunc ℚ]
    Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ))}
  (h : IsPairing D ρ Ψ)

include h

/-- The two-dimensional representation is the Weyl module of highest weight `1`. -/
theorem ρ_eq_genericWeylRep : ρ = genericWeylRep 1 := by
  refine algHom_ext ?_ ?_ ?_
  · rw [h.ρ_E, weylRep_E]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Sl2Weyl.E_apply]
  · rw [h.ρ_F, weylRep_F]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Sl2Weyl.F_apply]
  · rw [h.ρ_K, weylRep_K]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Sl2Weyl.K]

/-- The linear forms of the monomials are integral. -/
theorem apply_monomial_mem (i : (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ))
    {u : QuantumSlTwo (genericParameter ℚ)} (hu : u ∈ integralForm) :
    Ψ (monomial _ _ i) u ∈ laurentSubalgebra ℤ ℚ := by
  let P : OqSL2 (RatFunc ℚ) (genericParameter ℚ)⁻¹ → Prop := fun x =>
    ∀ u ∈ integralForm, Ψ x u ∈ laurentSubalgebra ℤ ℚ
  have hmul : ∀ x y, P x → P y → P (x * y) := fun x y hx hy u hu => by
    rw [h.apply_mul]
    exact mul_apply_mem_laurentSubalgebra h.D_E h.D_F h.D_K hx hy hu
  have hρ : ∀ i j, ∀ u ∈ integralForm, ρ u i j ∈ laurentSubalgebra ℤ ℚ := fun i j u hu => by
    rw [h.ρ_eq_genericWeylRep]
    exact genericWeylRep_apply_mem 1 hu i j
  have ha : P a := fun u hu => by rw [h.apply_a]; exact hρ _ _ u hu
  have hb : P b := fun u hu => by rw [h.apply_b]; exact hρ _ _ u hu
  have hc : P c := fun u hu => by rw [h.apply_c]; exact hρ _ _ u hu
  have hd : P d := fun u hu => by rw [h.apply_d]; exact hρ _ _ u hu
  have h1 : P 1 := fun u hu => by
    rw [← d_mul_a_sub, Units.smul_def, map_sub, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul]
    exact sub_mem (hmul _ _ hd ha u hu)
      (mul_mem genericParameter_inv_mem_laurentSubalgebra (hmul _ _ hc hb u hu))
  have hpow : ∀ x, P x → ∀ n, P (x ^ n) := fun x hx n => by
    induction n with
    | zero => rwa [pow_zero]
    | succ n ih => rw [pow_succ]; exact hmul _ _ ih hx
  rcases i with ⟨l, m, n⟩ | ⟨l, m, n⟩
  · exact hmul _ _ (hmul _ _ (hpow c hc l) (hpow a ha m)) (hpow b hb n) u hu
  · exact hmul _ _ (hmul _ _ (hpow c hc l) (hpow d hd (m + 1))) (hpow b hb n) u hu

/-- **The integral linear forms are the integral combinations of the monomials**: the linear form
of an element of `O_{q⁻¹}(SL₂)` takes values in `ℤ[q, q⁻¹]` on the integral form `U_Z` if and only
if the coefficients of the element in the basis of monomials lie in `ℤ[q, q⁻¹]`. -/
theorem forall_apply_mem_iff (x : OqSL2 (RatFunc ℚ) (genericParameter ℚ)⁻¹) :
    (∀ u ∈ integralForm, Ψ x u ∈ laurentSubalgebra ℤ ℚ) ↔
      ∀ i, (monomialBasis _ _).repr x i ∈ laurentSubalgebra ℤ ℚ := by
  refine ⟨h.repr_mem_laurentSubalgebra, fun hx u hu => ?_⟩
  rw [apply_eq_linearCombination, Finsupp.linearCombination_apply, Finsupp.sum,
    LinearMap.sum_apply]
  exact sum_mem fun i _ => mul_mem (hx i) (h.apply_monomial_mem i hu)

end IsPairing

end ComparisonTheorems.KashiwaraBasis
