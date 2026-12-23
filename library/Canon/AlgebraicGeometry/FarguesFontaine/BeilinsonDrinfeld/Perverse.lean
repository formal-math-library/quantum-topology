import Canon.AlgebraicGeometry.FarguesFontaine.BeilinsonDrinfeld.SemiInfinite
import Canon.AlgebraicGeometry.Perfectoid.Diamond.LocalAcyclicity
import Canon.LinearAlgebra.RootSystem.Chamber
import Mathlib.CategoryTheory.Triangulated.TStructure.Basic

universe w u v u₂ v₂

open CategoryTheory Limits Triangulated

namespace AlgebraicGeometry.Perfectoid.PerfdData

variable {C : Type u} [Category.{v} C] {P : PerfdData.{u, v, w} C}
  {sm : CohomologicalSmoothness C} {D : (Cᵒᵖ ⥤ Cat.{v, v}) → Type u₂} [∀ X, Category.{v₂} (D X)]

/-- The bounded objects of `D(X)` for a family `z k : Z k → X` of (finite unions of) closed
substacks: the objects that arise by pushforward `R(z k)_*` from some member of the family.
See more: fargues-scholze-geometrization, p. 204, prose.
Catalogue: nt-def-bounded-object-of-d-t-grg-s-divd. -/
def SheafTheory.boundedObjects (T : P.SheafTheory sm D) {X : Cᵒᵖ ⥤ Cat.{v, v}}
    {κ : Type*} {Z : κ → Cᵒᵖ ⥤ Cat.{v, v}} (z : ∀ k, Z k ⟶ X) : ObjectProperty (D X) :=
  fun A => ∃ k, (T.pushforward (z k)).essImage A

end AlgebraicGeometry.Perfectoid.PerfdData
