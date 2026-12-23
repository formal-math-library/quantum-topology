import Canon.Export.Higher.MappingSpacePrecomp.Statements
import Canon.Bridge.Proofs.Export.Higher.MappingSpace.Invariance

/-!
# Invariance of mapping spaces in the source: proof
-/

universe u

open CategoryTheory Limits

namespace Export

/-- Precomposition with a levelwise weak equivalence is a weak equivalence of mapping spaces into
an injectively fibrant diagram.

Route: in every universe, as `Export.Higher.MapSpace.isWeakEquivalence_precomp`:
factorisation through the mapping cylinder, restriction along an acyclic monomorphism being a
trivial fibration; the two notions of weak equivalence by
`Export.Higher.MapSpace.weakEquivalences_iff`. -/
theorem weakEquivalences_mappingSpacePrecomp_proved {C : Type u} [SmallCategory C]
    {X X' Z : C ⥤ SSet.{u}} (f : X ⟶ X')
    (hf : SimplicialPresheaf.injectiveWeakEquivalences C f)
    (hZ : SimplicialPresheaf.injectiveFibrations C (terminal.from Z)) :
    SSet.weakEquivalences (SimplicialPresheaf.mappingSpacePrecomp f Z) :=
  (Higher.MapSpace.weakEquivalences_iff _).2
    (Higher.MapSpace.isWeakEquivalence_precomp
      (fun j ↦ (Higher.MapSpace.weakEquivalences_iff _).1 (hf j)) hZ)

end Export
