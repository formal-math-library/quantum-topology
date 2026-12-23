import Canon.AlgebraicTopology.SimplicialSet.Smooth

/-!
# Invariance of mapping spaces in the source
-/

universe u

open CategoryTheory Limits

namespace Export

/-- For diagrams of simplicial sets on a small category with the injective model structure,
precomposition with a levelwise weak equivalence gives a weak homotopy equivalence of simplicial
mapping spaces into any injectively fibrant diagram.

Catalogue: qt-thm-w-export-isweakequivalence-precomp-of-levelwise -/
theorem weakEquivalences_mappingSpacePrecomp {C : Type u} [SmallCategory C]
    {X X' Z : C ⥤ SSet.{u}} (f : X ⟶ X')
    (hf : SimplicialPresheaf.injectiveWeakEquivalences C f)
    (hZ : SimplicialPresheaf.injectiveFibrations C (terminal.from Z)) :
    SSet.weakEquivalences (SimplicialPresheaf.mappingSpacePrecomp f Z) :=
  sorry

end Export
