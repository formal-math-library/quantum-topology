import Canon.Export.Higher.MappingSpacePostcomp

/-!
# Invariance of mapping spaces in the target
-/

universe u

open CategoryTheory Limits

namespace Export

/-- For diagrams of simplicial sets on a small category with the injective model structure, a
levelwise weak equivalence `g` between injectively fibrant diagrams gives, by composition with
`g`, a weak homotopy equivalence of the simplicial mapping spaces out of every diagram.

Catalogue: qt-thm-w-export-isweakequivalence-postcomp-of-levelwise -/
theorem weakEquivalences_mappingSpacePostcomp {J : Type u} [SmallCategory J]
    {Y Y' : J ⥤ SSet.{u}} (g : Y ⟶ Y')
    (hY : SimplicialPresheaf.injectiveFibrations J (terminal.from Y))
    (hY' : SimplicialPresheaf.injectiveFibrations J (terminal.from Y'))
    (hg : SimplicialPresheaf.injectiveWeakEquivalences J g) (W : J ⥤ SSet.{u}) :
    SSet.weakEquivalences (mappingSpacePostcomp W g) :=
  sorry

end Export
