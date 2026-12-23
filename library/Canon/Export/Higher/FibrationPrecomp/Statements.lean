import Canon.AlgebraicTopology.SimplicialSet.Smooth
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Precomposition with a monomorphism of diagrams
-/

universe u

open CategoryTheory Limits

namespace Export

/-- For diagrams of simplicial sets on a small category, restriction of the simplicial mapping
space into an injectively fibrant diagram along a monomorphism of diagrams is a Kan fibration: it lifts against the horn inclusions.

Catalogue: qt-thm-w-export-fibration-precomp -/
theorem fibration_mappingSpacePrecomp {J : Type u} [SmallCategory J] {X X' Z : J ⥤ SSet.{u}}
    (f : X ⟶ X') [Mono f]
    (hZ : SimplicialPresheaf.injectiveFibrations J (terminal.from Z)) :
    SSet.modelCategoryQuillen.J.rlp (SimplicialPresheaf.mappingSpacePrecomp f Z) :=
  sorry

end Export
