import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.RingTheory.Coalgebra.Basic

/-!
# Frobenius algebras

A Frobenius algebra over a commutative (semi)ring `R` is an `R`-module `A` that is at once an
associative unital `R`-algebra `(A, μ, η)` and a coassociative counital `R`-coalgebra `(A, Δ, ε)`,
the two being tied by the Frobenius law
`(μ ⊗ 1) ∘ (1 ⊗ Δ) = Δ ∘ μ = (1 ⊗ μ) ∘ (Δ ⊗ 1)`.

The algebra and the coalgebra structure are Mathlib's `Algebra R A` and `Coalgebra R A`;
`FrobeniusAlgebra R A` is the proposition that they satisfy the Frobenius law.  A *commutative*
Frobenius algebra is one whose ring `A` is commutative.  Homomorphisms of Frobenius algebras are
the linear maps that preserve product, unit, coproduct and counit, that is Mathlib's
`A →ₐc[R] B`.

## Main definitions

* `FrobeniusAlgebra R A`: the Frobenius law for an algebra with a coalgebra structure.
* `FrobeniusAlgebra.IsSymmetric R A`: a Frobenius algebra whose counit is a trace,
  `ε (a * b) = ε (b * a)`.
-/

open scoped TensorProduct

universe u v

/-- A **Frobenius algebra** over `R`: an `R`-algebra `A` (product `μ`, unit `η`) carrying an
`R`-coalgebra structure (coproduct `Δ`, counit `ε`) such that
`Δ ∘ μ = (μ ⊗ 1) ∘ (1 ⊗ Δ)` and `Δ ∘ μ = (1 ⊗ μ) ∘ (Δ ⊗ 1)`.
On elements: `Δ (a * b) = (a ⊗ 1) * Δ b = Δ a * (1 ⊗ b)`.

See more: carqueville-runkel-introductory-lectures-tqft p.29 -/
class FrobeniusAlgebra (R : Type u) (A : Type v) [CommSemiring R] [Semiring A] [Algebra R A]
    [Coalgebra R A] : Prop where
  /-- `Δ ∘ μ = (μ ⊗ 1) ∘ (1 ⊗ Δ)`, with the associator `A ⊗ (A ⊗ A) ≃ (A ⊗ A) ⊗ A`. -/
  comul_comp_mul_eq_rTensor :
    (Coalgebra.comul : A →ₗ[R] A ⊗[R] A) ∘ₗ LinearMap.mul' R A =
      (LinearMap.mul' R A).rTensor A ∘ₗ (TensorProduct.assoc R A A A).symm.toLinearMap ∘ₗ
        (Coalgebra.comul : A →ₗ[R] A ⊗[R] A).lTensor A
  /-- `Δ ∘ μ = (1 ⊗ μ) ∘ (Δ ⊗ 1)`, with the associator `(A ⊗ A) ⊗ A ≃ A ⊗ (A ⊗ A)`. -/
  comul_comp_mul_eq_lTensor :
    (Coalgebra.comul : A →ₗ[R] A ⊗[R] A) ∘ₗ LinearMap.mul' R A =
      (LinearMap.mul' R A).lTensor A ∘ₗ (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
        (Coalgebra.comul : A →ₗ[R] A ⊗[R] A).rTensor A

namespace FrobeniusAlgebra

/-- A **symmetric Frobenius algebra**: a Frobenius algebra whose counit is a trace,
`ε (a * b) = ε (b * a)` for all `a`, `b`; in terms of maps, `ε ∘ μ = ε ∘ μ ∘ τ` with `τ` the
flip of `A ⊗ A`.

See more: lauda-pfeiffer-open-closed-strings p.7 -/
class IsSymmetric (R : Type u) (A : Type v) [CommSemiring R] [Semiring A] [Algebra R A]
    [Coalgebra R A] : Prop extends FrobeniusAlgebra R A where
  /-- The counit takes the same value on `a * b` and on `b * a`. -/
  counit_mul_comm : ∀ a b : A,
    (Coalgebra.counit : A →ₗ[R] R) (a * b) = (Coalgebra.counit : A →ₗ[R] R) (b * a)

end FrobeniusAlgebra
