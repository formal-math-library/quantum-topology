/-
The arrows of a strict adjunction are adjoint.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.AdjointPairs
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.AdjunctionReading
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.CounitEdge

/-!
# The arrows of a strict adjunction

In a complete fold Segal space the two arrows of a map out of the walking adjunction, between
named ends, give an adjoint pair of classes.

* `HigherFusion.SplitColimits.isAdjointPair_arrows`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  BraidedDualizability.Reading

noncomputable section

namespace HigherFusion.SplitColimits

open AdjunctionCells (one two left right)

/-- **The left arrow of a strict adjunction has the right arrow as right adjoint.** -/
theorem isAdjointPair_arrows {X : NUpleSimplicialSpace.{0} 3} (hX : IsCompleteNFoldSegal X)
    (a : adjunctionShape ⟶ X) {u z : X.Obj} (hu : objMap a one = u) (hz : objMap a two = z) :
    IsAdjointPair (n := 1) hX (hoCat.homMk (leftArrow a hu hz))
      (hoCat.homMk (rightArrow a hu hz)) := by
  subst hu hz
  refine Exists.elim AdjunctionCells.exists_witness_letterLeft fun t ht => ?_
  refine Exists.elim (exists_adjunction_read hX a ht.2.1 ht.2.2.1 ht.2.2.2 ht.1) fun A _ => ?_
  have el : objMap (homSpaceMap a one two) left = leftArrow a rfl rfl :=
    objMap_segArrow a 0 1 _ rfl rfl _ AdjunctionCells.homCell_left
  have er : objMap (homSpaceMap a two one) right = rightArrow a rfl rfl :=
    (objMap_homSpaceMap_words a).2
  exact ⟨_, _, congrArg hoCat.homMk el, congrArg hoCat.homMk er, ⟨A⟩⟩

end HigherFusion.SplitColimits

end
