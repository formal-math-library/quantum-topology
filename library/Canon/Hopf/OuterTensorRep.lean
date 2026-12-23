/-
Representations that are outer tensor products or direct sums of given representations.
-/
import Canon.Hopf.Representation
import Mathlib.Algebra.DirectSum.Module
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Outer tensor products and direct sums of representations

The two conditions by which commuting actions of two algebras `A` and `B` decompose a space into
a sum of products.

## Main definitions

* `Hopf.IsOuterTensorProduct ρ σ π`: the representation `π` of `A ⊗ B` is the outer tensor
  product of `ρ` and `σ`, up to isomorphism;
* `Hopf.IsDirectSumRep π ρ`: the representation `π` is the direct sum of the family `ρ`, up to
  isomorphism.
-/

open scoped TensorProduct DirectSum

namespace Hopf

variable {R A B V W M : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B]
  [Algebra R B] [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W] [AddCommMonoid M]
  [Module R M]

/-- The representation `π` of `A ⊗ B` on `M` is an **outer (external) tensor product** of the
representation `ρ` of `A` on `V` and the representation `σ` of `B` on `W`: some linear
isomorphism `V ⊗ W ≅ M` carries `ρ a ⊗ σ b` to `π (a ⊗ b)` for all `a` and `b`.

See more: standard notion (outer tensor product of representations)
Convention: determined up to isomorphism of representations; the isomorphism is not part of the data. -/
def IsOuterTensorProduct (ρ : A →ₐ[R] Module.End R V) (σ : B →ₐ[R] Module.End R W)
    (π : A ⊗[R] B →ₐ[R] Module.End R M) : Prop :=
  ∃ e : V ⊗[R] W ≃ₗ[R] M, ∀ (a : A) (b : B),
    e.toLinearMap ∘ₗ TensorProduct.map (ρ a) (σ b) = π (a ⊗ₜ[R] b) ∘ₗ e.toLinearMap

/-- The representation `π` of `A` on `M` is a **direct sum** of the family of representations
`ρ i` of `A` on the `U i`: some linear isomorphism `M ≅ ⨁ i, U i` carries `π a` to the map with
components `ρ i a`, for every `a`.

See more: standard notion (direct sum of representations)
Convention: determined up to isomorphism of representations; for an empty family it is the zero space. -/
def IsDirectSumRep {ι : Type*} {U : ι → Type*} [∀ i, AddCommMonoid (U i)] [∀ i, Module R (U i)]
    (π : A →ₐ[R] Module.End R M) (ρ : ∀ i, A →ₐ[R] Module.End R (U i)) : Prop :=
  ∃ e : M ≃ₗ[R] ⨁ i, U i, ∀ (a : A) (x : M) (i : ι), e (π a x) i = ρ i a (e x i)

end Hopf
