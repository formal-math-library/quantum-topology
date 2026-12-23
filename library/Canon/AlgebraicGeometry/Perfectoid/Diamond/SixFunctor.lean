import Canon.AlgebraicGeometry.Perfectoid.Diamond.ArtinStack
import Mathlib.CategoryTheory.Category.Cat.Limit
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

universe w u v u₂ v₂

open CategoryTheory Opposite Limits MonoidalCategory

namespace AlgebraicGeometry.Perfectoid.PerfdData

variable {C : Type u} [Category.{v} C] (P : PerfdData.{u, v, w} C) (sm : CohomologicalSmoothness C)

/-- `g : V → Y` is a smooth chart: `V` is a locally spatial diamond (as the stack `V ⋙ typeToCat`),
and `g` is separated and cohomologically smooth.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, Definition IV.1.13.
Catalogue: nt-def-dualizing-complex-for-a-cohomologically-smooth-map-of-artin. -/
def IsSmoothChart {V : Cᵒᵖ ⥤ Type v} {Y : Cᵒᵖ ⥤ Cat.{v, v}} (g : V ⋙ typeToCat ⟶ Y) : Prop :=
  ComplementaryLemmas.Diamond.IsLocallySpatialDiamond P V ∧
    P.IsSeparatedSmooth sm (Functor.whiskerRight g Cat.objects)

end AlgebraicGeometry.Perfectoid.PerfdData
