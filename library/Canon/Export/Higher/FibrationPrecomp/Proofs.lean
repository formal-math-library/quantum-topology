import Canon.Export.Higher.FibrationPrecomp.Statements
import Canon.Bridge.Proofs.Export.Higher.MappingSpace.Invariance

/-!
# Precomposition with a monomorphism of diagrams: proof
-/

universe u

open CategoryTheory HomotopicalAlgebra Limits
open scoped SSet.modelCategoryQuillen

namespace Export

/-- Restriction along a monomorphism of diagrams into an injectively fibrant one is a Kan
fibration.

Route: the older `Canon.mapSpace.fibration_precomp` redone in every universe over the
mapping space, as `Export.Higher.MapSpace.fibration_precomp`: the pushout product with a horn
inclusion is levelwise anodyne, so injective fibrancy gives the lifts. -/
theorem fibration_mappingSpacePrecomp_proved {J : Type u} [SmallCategory J]
    {X X' Z : J ⥤ SSet.{u}} (f : X ⟶ X') [Mono f]
    (hZ : SimplicialPresheaf.injectiveFibrations J (terminal.from Z)) :
    SSet.modelCategoryQuillen.J.rlp (SimplicialPresheaf.mappingSpacePrecomp f Z) :=
  (SSet.modelCategoryQuillen.fibration_iff _).1 (Higher.MapSpace.fibration_precomp f hZ)

end Export
