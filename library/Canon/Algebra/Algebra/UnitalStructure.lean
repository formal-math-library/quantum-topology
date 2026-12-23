import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Algebras over a field, by a multiplication map and a unit map

`UnitalAlgebraStructure k A` is the structure of an associative unital algebra on a vector space
`A` over a field `k`, in the form used for monoid objects: a linear multiplication
`μ : A ⊗ A → A` and a linear unit `η : k → A`, subject to associativity and the two unit laws.

Mathlib packages the same structure as a `Ring` with an `Algebra k` instance; the tests of this
file pass from either form to the other and back.
-/

open scoped TensorProduct

/-- The structure of a `k`-algebra (associative and unital) on a vector space `A` over a field
`k`: a `k`-linear multiplication `μ : A ⊗ A → A` and a `k`-linear unit `η : k → A` such that
`μ ∘ (μ ⊗ id) = μ ∘ (id ⊗ μ)` as maps `(A ⊗ A) ⊗ A → A`, the second through the associativity
isomorphism `(A ⊗ A) ⊗ A ≅ A ⊗ (A ⊗ A)`, and such that `μ ∘ (η ⊗ id)` and `μ ∘ (id ⊗ η)` are the
canonical isomorphisms `k ⊗ A ≅ A` and `A ⊗ k ≅ A`.

See more: kock-frobenius-algebras-2d-tqft-notes p.19
See more: cdm-vassiliev-book p.472 -/
structure UnitalAlgebraStructure (k : Type*) [Field k] (A : Type*) [AddCommGroup A]
    [Module k A] where
  /-- The multiplication. -/
  μ : A ⊗[k] A →ₗ[k] A
  /-- The unit. -/
  η : k →ₗ[k] A
  /-- Associativity: `μ ∘ (μ ⊗ id) = μ ∘ (id ⊗ μ)`. -/
  assoc : μ ∘ₗ μ.rTensor A = μ ∘ₗ μ.lTensor A ∘ₗ (TensorProduct.assoc k A A A).toLinearMap
  /-- The left unit law: `μ ∘ (η ⊗ id)` is the canonical isomorphism `k ⊗ A ≅ A`. -/
  unit_left : μ ∘ₗ η.rTensor A = (TensorProduct.lid k A).toLinearMap
  /-- The right unit law: `μ ∘ (id ⊗ η)` is the canonical isomorphism `A ⊗ k ≅ A`. -/
  unit_right : μ ∘ₗ η.lTensor A = (TensorProduct.rid k A).toLinearMap
