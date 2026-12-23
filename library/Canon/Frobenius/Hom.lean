import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Homomorphisms of Frobenius algebras given by linear structure maps

A Frobenius algebra over `k` is often presented as a `k`-module `A` with four linear maps: a
product `μ : A ⊗ A → A`, a unit `η : k → A`, a coproduct `Δ : A → A ⊗ A` and a counit
`ε : A → k`, subject to the laws of an algebra, of a coalgebra and the Frobenius law.  A
homomorphism between two such Frobenius algebras is a linear map that preserves all four maps.
The value of a two-dimensional topological field theory on the circle carries its Frobenius
algebra structure in exactly this form, before any ring structure is available.

## Main definitions

* `FrobeniusAlgebra.IsStructure μ η Δ ε`: the four linear maps satisfy the laws of a Frobenius
  algebra.
* `FrobeniusAlgebra.IsHom μ η Δ ε μ' η' Δ' ε' ψ`: the two quadruples are Frobenius algebra
  structures on `A` and on `B`, and the linear map `ψ : A → B` preserves the product, the unit,
  the coproduct and the counit.

For the structure maps of Mathlib's `Algebra` and `Coalgebra` classes, `IsStructure` is the
class `FrobeniusAlgebra`, and the linear maps with the property `IsHom` are the homomorphisms
`A →ₐc[k] B` between Frobenius algebras.
-/

open scoped TensorProduct

namespace FrobeniusAlgebra

variable {k A B : Type*} [CommSemiring k] [AddCommMonoid A] [Module k A] [AddCommMonoid B]
  [Module k B]

/-- The linear maps `μ : A ⊗ A → A`, `η : k → A`, `Δ : A → A ⊗ A` and `ε : A → k` make the
module `A` a Frobenius algebra:

* `(A, μ, η)` is an associative unital algebra, `μ ∘ (μ ⊗ 1) = μ ∘ (1 ⊗ μ)` and
  `μ ∘ (η ⊗ 1) = 1 = μ ∘ (1 ⊗ η)`;
* `(A, Δ, ε)` is a coassociative counital coalgebra, `(Δ ⊗ 1) ∘ Δ = (1 ⊗ Δ) ∘ Δ` and
  `(ε ⊗ 1) ∘ Δ = 1 = (1 ⊗ ε) ∘ Δ`;
* `(μ ⊗ 1) ∘ (1 ⊗ Δ) = Δ ∘ μ = (1 ⊗ μ) ∘ (Δ ⊗ 1)`.

The identifications `(A ⊗ A) ⊗ A ≃ A ⊗ (A ⊗ A)`, `k ⊗ A ≃ A` and `A ⊗ k ≃ A` are written out. -/
def IsStructure (μ : A ⊗[k] A →ₗ[k] A) (η : k →ₗ[k] A) (Δ : A →ₗ[k] A ⊗[k] A)
    (ε : A →ₗ[k] k) : Prop :=
  (μ ∘ₗ μ.rTensor A = μ ∘ₗ μ.lTensor A ∘ₗ (TensorProduct.assoc k A A A).toLinearMap ∧
      μ ∘ₗ η.rTensor A = (TensorProduct.lid k A).toLinearMap ∧
      μ ∘ₗ η.lTensor A = (TensorProduct.rid k A).toLinearMap) ∧
    ((TensorProduct.assoc k A A A).toLinearMap ∘ₗ Δ.rTensor A ∘ₗ Δ = Δ.lTensor A ∘ₗ Δ ∧
      ε.rTensor A ∘ₗ Δ = TensorProduct.mk k k A 1 ∧
      ε.lTensor A ∘ₗ Δ = (TensorProduct.mk k A k).flip 1) ∧
    Δ ∘ₗ μ = μ.rTensor A ∘ₗ (TensorProduct.assoc k A A A).symm.toLinearMap ∘ₗ Δ.lTensor A ∧
    Δ ∘ₗ μ = μ.lTensor A ∘ₗ (TensorProduct.assoc k A A A).toLinearMap ∘ₗ Δ.rTensor A

/-- A **homomorphism of Frobenius algebras**, for Frobenius algebras given by linear maps.  Let
`A` be a Frobenius algebra with product `μ : A ⊗ A → A`, unit `η : k → A`, coproduct
`Δ : A → A ⊗ A` and counit `ε : A → k`, and let `B` be one with `μ'`, `η'`, `Δ'`, `ε'`.  A
linear map `ψ : A → B` is a homomorphism when it is at once a map of algebras and a map of
coalgebras: `ψ ∘ μ = μ' ∘ (ψ ⊗ ψ)`, `ψ ∘ η = η'`, `Δ' ∘ ψ = (ψ ⊗ ψ) ∘ Δ` and `ε' ∘ ψ = ε`.

The relation holds exactly when `μ`, `η`, `Δ`, `ε` make `A` a Frobenius algebra, `μ'`, `η'`,
`Δ'`, `ε'` make `B` a Frobenius algebra, and `ψ` satisfies the four equations.

See more: carqueville-runkel-introductory-lectures-tqft p.29
Convention: the two Frobenius algebras are modules over a commutative semiring with four linear maps each; that each quadruple satisfies the laws of a Frobenius algebra (Definition 3.7) is part of the relation. -/
structure IsHom (μ : A ⊗[k] A →ₗ[k] A) (η : k →ₗ[k] A) (Δ : A →ₗ[k] A ⊗[k] A) (ε : A →ₗ[k] k)
    (μ' : B ⊗[k] B →ₗ[k] B) (η' : k →ₗ[k] B) (Δ' : B →ₗ[k] B ⊗[k] B) (ε' : B →ₗ[k] k)
    (ψ : A →ₗ[k] B) : Prop where
  /-- The source is a Frobenius algebra. -/
  isStructure_source : IsStructure μ η Δ ε
  /-- The target is a Frobenius algebra. -/
  isStructure_target : IsStructure μ' η' Δ' ε'
  /-- The map preserves the product: `ψ ∘ μ = μ' ∘ (ψ ⊗ ψ)`. -/
  map_mul : ψ ∘ₗ μ = μ' ∘ₗ TensorProduct.map ψ ψ
  /-- The map preserves the unit: `ψ ∘ η = η'`. -/
  map_unit : ψ ∘ₗ η = η'
  /-- The map preserves the coproduct: `Δ' ∘ ψ = (ψ ⊗ ψ) ∘ Δ`. -/
  map_comul : Δ' ∘ₗ ψ = TensorProduct.map ψ ψ ∘ₗ Δ
  /-- The map preserves the counit: `ε' ∘ ψ = ε`. -/
  map_counit : ε' ∘ₗ ψ = ε

end FrobeniusAlgebra
