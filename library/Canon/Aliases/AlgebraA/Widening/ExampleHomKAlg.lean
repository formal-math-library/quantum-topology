import Mathlib.Algebra.Polynomial.AlgebraMap

namespace Aliases.AlgebraA

/-- Mathlib's `Polynomial.aeval 2`, an element of `Hom_{ℚ-Alg}(ℚ[X], ℚ)` (an `AlgHom`
`ℚ[X] →ₐ[ℚ] ℚ`), sends the variable `X` to `2`.
Catalogue: qt-not-hom-k-alg-r-k-notation. -/
theorem homKAlg_aeval_two_X :
    (Polynomial.aeval (2:ℚ) : Polynomial ℚ →ₐ[ℚ] ℚ) Polynomial.X = 2 := by
  simp

/-- The source (fkl-unicity, §2.2, p. 6) introduces notation for the set of `k`-algebra
homomorphisms `R → k`. At `k = ℚ`, `R = ℚ[X]`, Mathlib's element
`Polynomial.aeval 2 : ℚ[X] →ₐ[ℚ] ℚ` of that set is unital, multiplicative, additive and
`ℚ`-linear, it is evaluation at `2`, and it sends `X ^ 2 + 1` to `5`.
Catalogue: qt-not-hom-k-alg-r-k-notation. -/
theorem homKAlg_aeval_two :
    (Polynomial.aeval (2:ℚ) : Polynomial ℚ →ₐ[ℚ] ℚ) 1 = 1 ∧
      (∀ p q : Polynomial ℚ, Polynomial.aeval (2:ℚ) (p * q) =
        Polynomial.aeval (2:ℚ) p * Polynomial.aeval (2:ℚ) q) ∧
      (∀ p q : Polynomial ℚ, Polynomial.aeval (2:ℚ) (p + q) =
        Polynomial.aeval (2:ℚ) p + Polynomial.aeval (2:ℚ) q) ∧
      (∀ (c : ℚ) (p : Polynomial ℚ), Polynomial.aeval (2:ℚ) (c • p) =
        c * Polynomial.aeval (2:ℚ) p) ∧
      (∀ p : Polynomial ℚ, Polynomial.aeval (2:ℚ) p = p.eval 2) ∧
      Polynomial.aeval (2:ℚ) (Polynomial.X ^ 2 + 1 : Polynomial ℚ) = 5 := by
  refine ⟨map_one _, map_mul _, map_add _, fun c p => by rw [map_smul, smul_eq_mul],
    fun p => by rw [Polynomial.coe_aeval_eq_eval], ?_⟩
  norm_num

end Aliases.AlgebraA
