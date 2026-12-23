/-
Antipodes of topological Hopf algebras over a power series ring.
-/
import Canon.Hadic.Bialgebra
import Canon.Lemmas.Hadic.Linear

/-!
# Antipodes of topological Hopf algebras

Let `A` be an algebra over the power series ring `k⟦X⟧`, `h = X`, separated and complete for the
`h`-adic topology, with a coproduct `Δ : A → A ⊗̂ A` into the completed tensor square and a
counit `ε : A → k⟦X⟧`.  These make `A` a topological Hopf algebra when they satisfy the
bialgebra axioms and there is an antipode: a bijective `k⟦X⟧`-linear map `S : A → A` with
`∑ S(x₁) x₂ = ε(x) 1 = ∑ x₁ S(x₂)` for all `x`, where `Δ x = ∑ x₁ ⊗ x₂`.

## Main definitions

* `Hadic.mulMap k f g`: the linear map `a ⊗̂ b ↦ f(a) g(b)` from `A ⊗̂ A` to `A`.
* `Hadic.IsAntipode k Δ ε S`: `S` is an antipode making `A`, with the coproduct `Δ` and the
  counit `ε`, a topological Hopf algebra.
-/

open PowerSeries TensorProduct

namespace Hadic

variable (k : Type*) [CommRing k]

variable {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- The `k⟦X⟧`-linear map `A ⊗̂ A → A` that sends `a ⊗̂ b` to `f(a) g(b)`, for two linear maps
`f`, `g : A → A` of an algebra `A` that is separated and complete: the extension to the
completed tensor square of the map `a ⊗ b ↦ f(a) g(b)`.  For `f = g = id` it is the
multiplication of `A`. -/
noncomputable def mulMap [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] (f g : A →ₗ[k⟦X⟧] A) :
    completedTensor k A A →ₗ[k⟦X⟧] A :=
  completionLinearLift k (LinearMap.mul' k⟦X⟧ A ∘ₗ TensorProduct.map f g)

/-- The antipode of a topological Hopf algebra over `k⟦X⟧`.  For an algebra `A` over `k⟦X⟧`,
separated and complete, with a coproduct `Δ : A → A ⊗̂ A` into the completed tensor square and a
counit `ε : A → k⟦X⟧`, a `k⟦X⟧`-linear map `S : A → A` is an antipode when `Δ` and `ε` satisfy
the bialgebra axioms, `∑ S(x₁) x₂ = ε(x) 1 = ∑ x₁ S(x₂)` for all `x`, where
`Δ x = ∑ x₁ ⊗ x₂`, that is, `m ∘ (S ⊗̂ id) ∘ Δ = η ∘ ε = m ∘ (id ⊗̂ S) ∘ Δ` for the
multiplication `m` and the unit `η` of `A`, and `S` is bijective.  Then `A` with `Δ`, `ε` and
`S` is a topological Hopf algebra.

See more: habiro-le-unified-simple-lie p.14
See more: egno-tensor-categories p.111
Convention: the Hopf algebra axioms of the first cited page, which counts invertibility of the antipode among them: tensor products completed, ground ring `k⟦X⟧`; the multiplication and the unit are those of the algebra `A`, and `Δ`, `ε` are unital algebra homomorphisms by type; `A` is any `k⟦X⟧`-algebra that is separated and complete, not assumed topologically free or of countable rank. -/
structure IsAntipode [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
    (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) (ε : A →ₐ[k⟦X⟧] k⟦X⟧) (S : A →ₗ[k⟦X⟧] A) :
    Prop where
  /-- The coproduct and the counit satisfy the bialgebra axioms. -/
  isBialgebra : IsBialgebra k Δ ε
  /-- The antipode axiom: `∑ S(x₁) x₂ = ε(x) 1 = ∑ x₁ S(x₂)`. -/
  mul_comul : ∀ x : A, mulMap k S LinearMap.id (Δ x) = algebraMap k⟦X⟧ A (ε x) ∧
    mulMap k LinearMap.id S (Δ x) = algebraMap k⟦X⟧ A (ε x)
  /-- The antipode is invertible. -/
  bijective : Function.Bijective S

end Hadic
