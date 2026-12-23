import Canon.AlgebraicTopology.SimplicialSet.Smooth
import Canon.Export.Higher.SegalAlong
import Canon.Export.Higher.StringDiagram

/-!
# Fibrant replacements of spaces of strings
-/

universe u

open CategoryTheory Limits

namespace Export

/-- An injectively fibrant triple simplicial space receiving a levelwise weak equivalence from
a space of strings satisfies, whatever the value of its first index, the Segal condition along
the second and along the third of its directions.

Catalogue: qt-thm-w-export-isstringdiagram-issegalalong-level
Convention: the second simplicial direction is asserted in both readings, the second index of `X` and the second index of `X_m`; both hold for all values of the other indices. -/
theorem isStringDiagram_isSegalAlong_level (P : StringDiagram.{u})
    (X : HigherCat.NUpleSimplicialSpace.{u} 3)
    (hX : SimplicialPresheaf.injectiveFibrations _ (terminal.from X)) (η : P.space ⟶ X)
    (hη : ∀ k, HigherCat.IsWeakEquivalence (η.app k)) :
    IsSegalAlong {1, 2} X :=
  sorry

end Export
