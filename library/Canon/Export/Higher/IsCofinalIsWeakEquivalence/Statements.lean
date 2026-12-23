import Canon.AlgebraicTopology.LoopSpace.Recognition
import Canon.Export.Higher.RightAnodyne
import Canon.HigherCat.WeakEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.AlgebraicTopology.SingularSet

/-!
# Cofinal maps are weak homotopy equivalences
-/

universe u

open CategoryTheory

namespace Export

/-- Cofinality is the same as factoring as a right anodyne map followed by a trivial fibration,
and a cofinal map is a weak homotopy equivalence of simplicial sets, whose geometric
realization is a weak homotopy equivalence of spaces.

Catalogue: qt-thm-w-export-iscofinal-isweakequivalence -/
theorem isCofinal_isWeakEquivalence {S T : SSet.{u}} (p : S ⟶ T) :
    (InfinityCat.IsCofinal p ↔ ∃ (Z : SSet.{u}) (i : S ⟶ Z) (q : Z ⟶ T),
        rightAnodyne i ∧ SSet.modelCategoryQuillen.I.{u}.rlp q ∧ i ≫ q = p) ∧
      (InfinityCat.IsCofinal p → HigherCat.IsWeakEquivalence p ∧
        ContinuousMap.IsWeakHomotopyEquiv (SSet.toTop.map p).hom) :=
  sorry

end Export
