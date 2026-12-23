import Canon.RingTheory.Poisson.DeformationQuantization
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Poisson brackets of three commuting derivations

Three commuting derivations `H`, `P`, `N` of a commutative algebra and three coefficients give a
bracket, the combination of the wedge products of the derivations.  It satisfies the Jacobi
identity if one expression in the coefficients and their derivatives is zero.

## Main results

* `ComplementaryLemmas.exists_poissonAlgebra_of_derivations`.
-/

namespace ComplementaryLemmas

/-- **The Poisson bracket of three commuting derivations.** -/
theorem exists_poissonAlgebra_of_derivations {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (H P N : Derivation R A A) (hHP : ∀ x, P (H x) = H (P x)) (hHN : ∀ x, N (H x) = H (N x))
    (hPN : ∀ x, N (P x) = P (N x)) (α β γ : A)
    (h : α * P γ + β * N γ + α * H β - γ * N β - β * H α - γ * P α = 0) :
    ∃ B : PoissonAlgebra R A, ∀ f g, B.bracket f g = α * (H f * P g - P f * H g) +
      β * (H f * N g - N f * H g) + γ * (P f * N g - N f * P g) := by
  let W : Derivation R A A → Derivation R A A → A →ₗ[R] A →ₗ[R] A := fun D E =>
    (LinearMap.mul R A).compl₁₂ D.toLinearMap E.toLinearMap -
      (LinearMap.mul R A).compl₁₂ E.toLinearMap D.toLinearMap
  let B : A →ₗ[R] A →ₗ[R] A := α • W H P + β • W H N + γ • W P N
  have hB : ∀ f g, B f g = α * (H f * P g - P f * H g) + β * (H f * N g - N f * H g) +
      γ * (P f * N g - N f * P g) := fun f g => by
    simp [B, W]
  refine ⟨⟨B, fun f => ?_, fun f g k => ?_, fun f g k => ?_⟩, hB⟩
  · rw [hB]
    ring
  · simp only [hB]
    simp only [map_add, map_sub, Derivation.leibniz, smul_eq_mul, hHP, hHN, hPN]
    linear_combination (H f * (P g * N k - N g * P k) - P f * (H g * N k - N g * H k) +
      N f * (H g * P k - P g * H k)) * h
  · simp only [hB, Derivation.leibniz, smul_eq_mul]
    ring

end ComplementaryLemmas
