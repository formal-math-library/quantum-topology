import Canon.Geometry.Manifold.Bordism.Local.Cut
import Canon.Geometry.Manifold.Bordism.Local.GeometricStructure
import Canon.AlgebraicTopology.SimplicialSpace.SmoothDCategory.Globular
import Mathlib.CategoryTheory.Localization.Construction
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty


open CategoryTheory Limits Opposite Set SimplicialPresheaf Simplicial MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

namespace StructuredManifoldSite

variable {S : StructuredManifoldSite} {d : ℕ}

variable (S d) in
abbrev representableStructure : S.FEmb d ⥤ S.GeometricStructure d :=
  yoneda ⋙ (Functor.whiskeringRight _ _ _).obj (Functor.const SimplexCategoryᵒᵖ)

end StructuredManifoldSite
