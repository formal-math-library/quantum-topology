/-
The matrix coefficients of the simple modules of quantum `sl₂` in monomials of `O_q(SL₂)`.
-/
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.Expansion
import Canon.Lemmas.QuantumGroup.QuantumSlTwo.WeylCoeff

/-!
# Matrix coefficients of the modules `V(n)` as combinations of monomials

The matrix coefficient `x ↦ (x F^(k) u_n)_p` of the simple module `V(n)` of the quantum group of
`sl₂` over `ℚ(q)` is a combination of monomials in the matrix coefficients `a`, `b`, `c`, `d` of
`V(1)`, with coefficients that are products of two Gaussian binomial coefficients.

## Main results

* `IsPairing.weylCoeff_eq_sum_a`: for `p + k ≤ n` it is
  `∑ r, [p choose p - r] [n - r choose k - r] c ^ (p - r) a ^ (n - p - k) b ^ (k - r)`.
* `IsPairing.weylCoeff_eq_sum_d`: for `n ≤ p + k` it is
  `∑ r, [n - p choose n - p - r] [n - r choose n - k - r] c ^ (n - k - r) d ^ (p + k - n)
  b ^ (n - p - r)`.
-/

open scoped TensorProduct

namespace ComparisonTheorems.KashiwaraBasis

open QuantumGroup QuantumSlTwo OqSL2

variable {N : ℕ} (p k : Fin (N + 1))

/-- The matrix coefficient `x ↦ (x e_k)_p` of the Weyl module of highest weight `N` has right weight
`N - 2 k`. -/
theorem weylCoeff_mul_K (x : QuantumSlTwo (genericParameter ℚ)) :
    weylCoeff ⟨N, p, k⟩ (x * K (genericParameter ℚ)) =
      ((genericParameter ℚ ^ ((N : ℤ) - 2 * (k : ℕ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
        weylCoeff ⟨N, p, k⟩ x := by
  rw [weylCoeff_apply, weylCoeff_apply, map_mul, weylRep_K, Sl2Weyl.K, Matrix.mul_diagonal,
    mul_comm]

/-- The values of the matrix coefficients of the Weyl modules at the elements `F ^ i E ^ j`. -/
theorem weylCoeff_F_pow_mul_E_pow (i j : ℕ) :
    weylCoeff ⟨N, p, k⟩ (F (genericParameter ℚ) ^ i * E (genericParameter ℚ) ^ j) =
      ∑ r ∈ Finset.range (min (p : ℕ) k + 1),
        if i = p - r ∧ j = k - r then
          qBinomial (genericParameter ℚ) p (p - r) *
            qBinomial (genericParameter ℚ) (N - r) (k - r) *
            (qFactorial (genericParameter ℚ) (p - r) * qFactorial (genericParameter ℚ) (k - r))
        else 0 := by
  have hp := p.isLt
  have hk := k.isLt
  have h1 : ∀ r : Fin (N + 1), (qFactorial (genericParameter ℚ) i •
        Sl2Weyl.FDiv (genericParameter ℚ) N i) p r *
      (qFactorial (genericParameter ℚ) j • Sl2Weyl.EDiv (genericParameter ℚ) N j) r k =
      if (p : ℕ) = r + i ∧ r + j = (k : ℕ) then
        qBinomial (genericParameter ℚ) p i * qBinomial (genericParameter ℚ) (N - r) j *
          (qFactorial (genericParameter ℚ) i * qFactorial (genericParameter ℚ) j) else 0 := by
    intro r
    rw [Matrix.smul_apply, Matrix.smul_apply, Sl2Weyl.FDiv_apply, Sl2Weyl.EDiv_apply, smul_eq_mul,
      smul_eq_mul, ite_and]
    split_ifs <;> ring
  change genericWeylRep N _ p k = _
  rw [map_mul, map_pow, map_pow, weylRep_E, weylRep_F, Sl2Weyl.E_pow, Sl2Weyl.F_pow,
    Matrix.mul_apply, Finset.sum_congr rfl fun r _ => h1 r,
    ← Finset.sum_range (fun r : ℕ => if (p : ℕ) = r + i ∧ r + j = (k : ℕ) then
        qBinomial (genericParameter ℚ) p i * qBinomial (genericParameter ℚ) (N - r) j *
          (qFactorial (genericParameter ℚ) i * qFactorial (genericParameter ℚ) j) else 0)]
  symm
  refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega)) ?_ ?_
  · intro r hr
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hr
    rw [if_neg (by omega)]
  · intro r hr
    rw [Finset.mem_range] at hr
    by_cases h2 : i = p - r ∧ j = k - r
    · rw [if_pos h2, if_pos (by omega), h2.1, h2.2]
    · rw [if_neg h2, if_neg (by omega)]

/-- The values of the matrix coefficients of the Weyl modules at the elements `E ^ j F ^ i`. -/
theorem weylCoeff_E_pow_mul_F_pow (j i : ℕ) :
    weylCoeff ⟨N, p, k⟩ (E (genericParameter ℚ) ^ j * F (genericParameter ℚ) ^ i) =
      ∑ r ∈ Finset.range (min (N - p) (N - k) + 1),
        if i = N - k - r ∧ j = N - p - r then
          qBinomial (genericParameter ℚ) (N - p) (N - p - r) *
            qBinomial (genericParameter ℚ) (N - r) (N - k - r) *
            (qFactorial (genericParameter ℚ) (N - k - r) *
              qFactorial (genericParameter ℚ) (N - p - r))
        else 0 := by
  have hp := p.isLt
  have hk := k.isLt
  have h1 : ∀ r : Fin (N + 1), (qFactorial (genericParameter ℚ) j •
        Sl2Weyl.EDiv (genericParameter ℚ) N j) p r *
      (qFactorial (genericParameter ℚ) i • Sl2Weyl.FDiv (genericParameter ℚ) N i) r k =
      if (p : ℕ) + j = r ∧ (r : ℕ) = k + i then
        qBinomial (genericParameter ℚ) (N - p) j * qBinomial (genericParameter ℚ) r i *
          (qFactorial (genericParameter ℚ) i * qFactorial (genericParameter ℚ) j) else 0 := by
    intro r
    rw [Matrix.smul_apply, Matrix.smul_apply, Sl2Weyl.FDiv_apply, Sl2Weyl.EDiv_apply, smul_eq_mul,
      smul_eq_mul, ite_and]
    split_ifs <;> ring
  change genericWeylRep N _ p k = _
  rw [map_mul, map_pow, map_pow, weylRep_E, weylRep_F, Sl2Weyl.E_pow, Sl2Weyl.F_pow,
    Matrix.mul_apply, Finset.sum_congr rfl fun r _ => h1 r,
    ← Finset.sum_range (fun r : ℕ => if (p : ℕ) + j = r ∧ (r : ℕ) = k + i then
        qBinomial (genericParameter ℚ) (N - p) j * qBinomial (genericParameter ℚ) r i *
          (qFactorial (genericParameter ℚ) i * qFactorial (genericParameter ℚ) j) else 0),
    ← Finset.sum_range_reflect]
  symm
  refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega)) ?_ ?_
  · intro r hr
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hr
    rw [if_neg (by omega)]
  · intro r hr
    rw [Finset.mem_range] at hr
    by_cases h2 : i = N - k - r ∧ j = N - p - r
    · rw [if_pos h2, if_pos (by omega), h2.1, h2.2, show N + 1 - 1 - r = N - r by omega]
    · rw [if_neg h2, if_neg (by omega)]

variable {p k}
  {D : QuantumSlTwo (genericParameter ℚ) →ₐ[RatFunc ℚ]
    QuantumSlTwo (genericParameter ℚ) ⊗[RatFunc ℚ] QuantumSlTwo (genericParameter ℚ)}
  {ρ : QuantumSlTwo (genericParameter ℚ) →ₐ[RatFunc ℚ] Matrix (Fin 2) (Fin 2) (RatFunc ℚ)}
  {Ψ : OqSL2 (RatFunc ℚ) (genericParameter ℚ)⁻¹ →ₗ[RatFunc ℚ]
    Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ))}

/-- For `p + k ≤ N` the matrix coefficient `x ↦ (x e_k)_p` of the Weyl module of highest weight `N`
is a combination of monomials `c ^ (p - r) a ^ (N - p - k) b ^ (k - r)`. -/
theorem IsPairing.weylCoeff_eq_sum_a (h : IsPairing D ρ Ψ) (hpk : (p : ℕ) + k ≤ N) :
    weylCoeff ⟨N, p, k⟩ = ∑ r ∈ Finset.range (min (p : ℕ) k + 1),
      (qBinomial (genericParameter ℚ) p (p - r) * qBinomial (genericParameter ℚ) (N - r) (k - r)) •
        Ψ (c ^ ((p : ℕ) - r) * a ^ (N - p - k) * b ^ ((k : ℕ) - r)) :=
  h.eq_sum_monomial_a (weylCoeff_mul_K p k) _ (fun r => p - r) (fun _ => N - p - k)
    (fun r => k - r) _ (fun r hr => by rw [Finset.mem_range] at hr; omega)
    (weylCoeff_F_pow_mul_E_pow p k)

/-- For `N ≤ p + k` the matrix coefficient `x ↦ (x e_k)_p` of the Weyl module of highest weight `N`
is a combination of monomials `c ^ (N - k - r) d ^ (p + k - N) b ^ (N - p - r)`. -/
theorem IsPairing.weylCoeff_eq_sum_d (h : IsPairing D ρ Ψ) (hpk : N ≤ (p : ℕ) + k) :
    weylCoeff ⟨N, p, k⟩ = ∑ r ∈ Finset.range (min (N - p) (N - k) + 1),
      (qBinomial (genericParameter ℚ) (N - p) (N - p - r) *
        qBinomial (genericParameter ℚ) (N - r) (N - k - r)) •
        Ψ (c ^ (N - k - r) * d ^ ((p : ℕ) + k - N) * b ^ (N - p - r)) := by
  have hp := p.isLt
  have hk := k.isLt
  exact h.eq_sum_monomial_d (weylCoeff_mul_K p k) _ (fun r => N - k - r) (fun _ => p + k - N)
    (fun r => N - p - r) _ (fun r hr => by rw [Finset.mem_range] at hr; omega)
    (weylCoeff_E_pow_mul_F_pow p k)

end ComparisonTheorems.KashiwaraBasis
