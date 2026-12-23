import Canon.AlgebraicTopology.Quasicategory.Algebra.Associative.Sanity

universe u

noncomputable section

namespace SSet

open CategoryTheory Limits Simplicial Opposite

variable {C : SSet.{u}}

/-- The operation edge `A(σ)` of an ordering `σ` of `⟨n⟩°` runs from the value of `A` at `⟨n⟩`
to the underlying object `θ(A)`: its source is `A⟨n⟩` and its target is `θ(A)`.
Catalogue: ht-con-forgetful-functor-from-algebra-objects-and-the-induced-multi. -/
theorem assocAlgebraOperation_endpoints (q : C ⟶ assNerve.{u})
    (A : (assocAlgebras q : SSet.{u}) _⦋0⦌) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    C.δ 1 (assocAlgebraOperation A σ) = (relativeFunctorSpace.toHom A.1).app _ (assVertex n) ∧
      C.δ 0 (assocAlgebraOperation A σ) =
        (monoidalι q).app _ ((assocAlgebraForget q).app _ A) := by
  have hnat : ∀ (i : Fin 2) (e : assNerve.{u} _⦋1⦌),
      C.δ i ((relativeFunctorSpace.toHom A.1).app _ e) =
        (relativeFunctorSpace.toHom A.1).app _ (assNerve.δ i e) := fun i e =>
    (ConcreteCategory.congr_hom
      ((relativeFunctorSpace.toHom A.1).naturality (SimplexCategory.δ i).op) e).symm
  refine ⟨?_, ?_⟩
  · rw [assocAlgebraOperation, hnat]
    congr 1
    apply ULift.ext
    exact ComposableArrows.ext₀ rfl
  · rw [assocAlgebraForget_apply, assocAlgebraOperation, hnat]
    congr 1
    apply ULift.ext
    exact ComposableArrows.ext₀ rfl

end SSet
