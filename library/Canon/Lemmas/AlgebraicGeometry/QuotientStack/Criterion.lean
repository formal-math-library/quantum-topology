import Canon.Lemmas.AlgebraicGeometry.QuotientStack.Points
import Canon.Lemmas.CategoryTheory.FiberedCategory.FibresMap

/-!
# A criterion for quotient stacks

Let a smooth group scheme `G` act on a scheme `X`. A stack in groupoids is the quotient stack, if
the prestack of action groupoids has a fully faithful functor to it and, étale locally, its objects
come from points of `X`. Here the stack is given by a fibred category.

## Main results

* `AlgebraicGeometry.isQuotientStack_toFibres`: the criterion.
-/

open CategoryTheory Functor Fiber Pseudofunctor.CoGrothendieck

noncomputable section

universe w u

namespace AlgebraicGeometry

variable {S : Scheme.{u}} {G X : Over S} [GrpObj G] [ModObj G X] {𝒳 : Type (max u w)}
  [Category.{u} 𝒳] {p : 𝒳 ⥤ Over S} {Ψ : ∫ᶜ actionPrestack.{w} G X ⥤ 𝒳}
  (hΨ : Ψ ⋙ p = Pseudofunctor.CoGrothendieck.forget _)

/-- **A criterion for quotient stacks.** A stack in groupoids is the quotient of a scheme `X` by a
smooth group scheme, if the prestack of action groupoids has a fully faithful functor to it and,
étale locally, every object of the stack has a morphism from a point of `X`. -/
theorem isQuotientStack_toFibres (hG : Smooth G.hom)
    [p.IsStackInGroupoids (Scheme.etaleTopology.over S)] [Ψ.Full] [Ψ.Faithful]
    (h : ∀ (T : Over S) (y : Fiber p T), ∃ R ∈ (Scheme.etaleTopology.over S) T,
      ∀ ⦃T' : Over S⦄ (f : T' ⟶ T), R f → ∃ (x : T' ⟶ X)
        (m : Ψ.obj (ActionPoint.total x) ⟶ fiberInclusion.obj y), p.IsHomLift f m) :
    IsQuotientStack (toFibres hΨ) where
  smooth := hG
  isStack := isStack_fibres
  isGroupoid := isGroupoid_fibres
  full T := inferInstanceAs (ofTotal T hΨ).Full
  faithful T := inferInstanceAs (ofTotal T hΨ).Faithful
  locally_exists T y := by
    obtain ⟨R, hR, H⟩ := h T y
    refine ⟨R, hR, fun T' f hf ↦ ?_⟩
    obtain ⟨x, m, hm⟩ := H f hf
    let e : (ofTotal T' hΨ).obj (.of x) ≅ (Fiber.pullback f).obj y := asIso (lift f m hm)
    exact ⟨x, ⟨e⟩⟩

end AlgebraicGeometry
