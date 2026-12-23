import Canon.Lemmas.DAHA.GenusTwo.MacdonaldUnique
import Canon.Lemmas.DAHA.GenusTwo.TwistFamily

/-!
# The values of the adjoint actions `a_k` on the generators of the genus two spherical DAHA

Conjugation by the Gaussian operator `A_k` and its inverse fix the operators of the three `A`
loops and of the `B` loop that is disjoint from `A_k`; they send the operator of a `B` loop that
crosses `A_k` to a combination of its two products with the operator of `A_k`.

## Main results

* `Checks.GenusTwoGaussian.apply_A`, `Checks.GenusTwoGaussian.apply_B`,
  `Checks.GenusTwoGaussian.apply_B_of_ne`: the values, for both signs of the exponent.
-/

noncomputable section

open GenusTwoDAHA

namespace Checks.GenusTwoGaussian

variable {K : Type*} [Field K] [CharZero K] {u w : Kˣ}
  {Ψ : (Fin 3 → ℤ) → symmetricPolynomials K} {k : Fin 3}
  {α : Module.End K (symmetricPolynomials K) ≃ₐ[K] Module.End K (symmetricPolynomials K)}

/-- `a_k` and its inverse fix the operators of the `A` loops. -/
theorem apply_A (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2))
    (h₂ : qtBracket ((u : K) ^ 2) ((w : K) ^ 2) (-1) 2 ≠ 0) (hα : IsAAutomorphism u w Ψ k α)
    (i : Fin 3) : α (restrictedOperator h (.A i)) = restrictedOperator h (.A i) ∧
      α.symm (restrictedOperator h (.A i)) = restrictedOperator h (.A i) := by
  rw [AlgEquiv.symm_apply_eq, hα.unique (isAAutomorphism_gaussianConj h h₂ k)]
  exact ⟨(gaussianConj_restricted h k).1 i, ((gaussianConj_restricted h k).1 i).symm⟩

/-- `a_k` and its inverse fix the operator of the `B` loop disjoint from `A_k`. -/
theorem apply_B (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2))
    (h₂ : qtBracket ((u : K) ^ 2) ((w : K) ^ 2) (-1) 2 ≠ 0) (hα : IsAAutomorphism u w Ψ k α) :
    α (restrictedOperator h (.B k)) = restrictedOperator h (.B k) ∧
      α.symm (restrictedOperator h (.B k)) = restrictedOperator h (.B k) := by
  rw [AlgEquiv.symm_apply_eq, hα.unique (isAAutomorphism_gaussianConj h h₂ k)]
  exact ⟨(gaussianConj_restricted h k).2.1, (gaussianConj_restricted h k).2.1.symm⟩

/-- **The values of `a_k` and `a_k⁻¹` on a `B` loop that crosses `A_k`**, for `q^{1/4} = u`. -/
theorem apply_B_of_ne (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2))
    (h₂ : qtBracket ((u : K) ^ 2) ((w : K) ^ 2) (-1) 2 ≠ 0) (hα : IsAAutomorphism u w Ψ k α)
    {i : Fin 3} (hi : i ≠ k) :
    α (restrictedOperator h (.B i)) =
        ((u : K) / ((u : K) ^ 2 - (u : K)⁻¹ ^ 2)) •
            (restrictedOperator h (.B i) * restrictedOperator h (.A k)) -
          ((u : K)⁻¹ / ((u : K) ^ 2 - (u : K)⁻¹ ^ 2)) •
            (restrictedOperator h (.A k) * restrictedOperator h (.B i)) ∧
      α.symm (restrictedOperator h (.B i)) =
        ((u : K) / ((u : K) ^ 2 - (u : K)⁻¹ ^ 2)) •
            (restrictedOperator h (.A k) * restrictedOperator h (.B i)) -
          ((u : K)⁻¹ / ((u : K) ^ 2 - (u : K)⁻¹ ^ 2)) •
            (restrictedOperator h (.B i) * restrictedOperator h (.A k)) := by
  obtain ⟨hA, -, hB⟩ := gaussianConj_restricted h k
  rw [hα.unique (isAAutomorphism_gaussianConj h h₂ k)]
  have h1 : (gaussianConj h k).symm (restrictedOperator h (.B i)) =
      qBracket (u : K) (restrictedOperator h (.A k)) (restrictedOperator h (.B i)) := by
    rw [AlgEquiv.symm_apply_eq, map_qBracket, hA, hB i hi, serre_restricted_A h hi.symm]
  rw [h1, hB i hi]
  constructor <;> simp only [qBracket, smul_sub, smul_smul, div_eq_inv_mul]

end Checks.GenusTwoGaussian
