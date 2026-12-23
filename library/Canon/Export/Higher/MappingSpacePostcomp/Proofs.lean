import Canon.Export.Higher.MappingSpacePostcomp.Statements
import Canon.Bridge.Proofs.Export.Higher.MappingSpace.Invariance

/-!
# Invariance of mapping spaces in the target: proof
-/

universe u

open CategoryTheory Limits

namespace Export

/-- Composition with a levelwise weak equivalence of injectively fibrant diagrams is a weak
equivalence of mapping spaces.

Route: the older `Canon.mapSpace.isWeakEquivalence_postcomp_of_levelwise` generalised to every universe, as `Export.Higher.MapSpace.isWeakEquivalence_postcomp`: invariance
in the source gives an inverse up to homotopy, and homotopic maps give homotopic compositions. -/
theorem weakEquivalences_mappingSpacePostcomp_proved {J : Type u} [SmallCategory J]
    {Y Y' : J ⥤ SSet.{u}} (g : Y ⟶ Y')
    (hY : SimplicialPresheaf.injectiveFibrations J (terminal.from Y))
    (hY' : SimplicialPresheaf.injectiveFibrations J (terminal.from Y'))
    (hg : SimplicialPresheaf.injectiveWeakEquivalences J g) (W : J ⥤ SSet.{u}) :
    SSet.weakEquivalences (mappingSpacePostcomp W g) :=
  (Higher.MapSpace.weakEquivalences_iff _).2
    (Higher.MapSpace.isWeakEquivalence_postcomp
      (fun j ↦ (Higher.MapSpace.weakEquivalences_iff _).1 (hg j)) hY hY' W)

end Export
