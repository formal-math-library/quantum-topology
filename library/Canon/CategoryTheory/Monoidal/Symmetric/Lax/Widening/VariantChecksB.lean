import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.BeckChevalley
import Canon.AlgebraicTopology.Reedy.Latching
import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal
import Canon.CategoryTheory.InfinityTwo.Basic
import Canon.CategoryTheory.Monoidal.Symmetric.Lax

universe u

namespace CategoryTheory.SimplicialObject

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

variable {E₁ E₂ : SimplicialObject SSet.{u}}

/-- A *right-lax symmetric monoidal functor* of symmetric monoidal (∞,2)-categories: a functor
`S₁^{⊗,Fin∗} → S₂^{⊗,Fin∗}` over `Fin∗` sending coCartesian 1-morphisms over idle maps to
coCartesian 1-morphisms. The presentations `E₁, E₂` are required to be Joyal–Reedy fibrant, on
which the first-row coCartesian test is the 2-coCartesian one.
Concretely: `E₁` and `E₂` are Joyal–Reedy fibrant, `F` commutes with the projections to `Fin∗`
(`F ≫ p₂ = p₁`), and, on first rows, `F` preserves coCartesian edges over the idle maps of
`Fin∗`. -/
def IsRightLaxSymmetricMonoidalTwoFunctorOld (p₁ : E₁ ⟶ SSet.toInfinityTwo SSet.finPointedNerve)
    (p₂ : E₂ ⟶ SSet.toInfinityTwo SSet.finPointedNerve) (F : E₁ ⟶ E₂) : Prop :=
  E₁.IsJoyalReedyFibrant ∧ E₂.IsJoyalReedyFibrant ∧ F ≫ p₂ = p₁ ∧
    SSet.PreservesCocartesianEdgesOver (finPointedEdges FinPointed.idle)
      (firstRowFunctor.map p₁) (firstRowFunctor.map p₂) (firstRowFunctor.map F)

end CategoryTheory.SimplicialObject
