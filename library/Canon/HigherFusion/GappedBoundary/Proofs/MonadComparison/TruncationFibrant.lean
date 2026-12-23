import Canon.CobordismLow.Powers.Proofs.Completeness
import Canon.HigherFusion.Condensation.Proofs.Truncation.TruncatedMap
import Canon.HigherFusion.GappedBoundary.Proofs.DualizablePart.Existence
import Canon.HigherFusion.GappedBoundary.Proofs.FusDuals.ComponentNCategory
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.Replacement
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.ShapeTruncation
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.Transfer
import Canon.HigherFusion.Ribbon.Proofs.FramedRestriction

/-!
# Fibrancy and truncatedness of the spaces that monads are compared in

Forgetting the last index of an injectively fibrant space keeps it injectively fibrant, and the
fibrant model of the fully dualizable part of a 3-category is a 3-category.

* `HigherFusion.isInjectivelyFibrant_truncation`
* `HigherFusion.FusEmbedding.isNCategory_fibrantModel_part`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open HigherFusion.Condensation

noncomputable section

namespace HigherFusion

/-- **Forgetting the last index keeps injective fibrancy.** -/
theorem isInjectivelyFibrant_truncation {m : ℕ} {X : NUpleSimplicialSpace.{0} (m + 1)}
    (hX : Canon.IsInjectivelyFibrant X) : Canon.IsInjectivelyFibrant ((truncation m 1).obj X) :=
  isInjectivelyFibrant_comp _
    ((CobordismLow.Slices.initAppendAdjunction m).op.whiskerLeft SSet.{0})
    (fun _ _ i hi => have := (NatTrans.mono_iff_mono_app i).1 hi
      NatTrans.mono_of_mono_app _) (fun _ _ _ hi _ => hi _) hX

/-- The fibrant model of the fully dualizable part of a 3-category is a 3-category. -/
theorem FusEmbedding.isNCategory_fibrantModel_part
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)
    (hN : IsNCategory (C.obj (1 : ℕ))) : IsNCategory (fibrantModel (E.part.obj (1 : ℕ))) := by
  have hP := E.part_complete.2 (1 : ℕ)
  have hX := isCompleteNFoldSegal_fibrantModel hP
  have h := isNCategory_of_componentInclusion (E.partι.app (1 : ℕ))
    (isComponentInclusion_of_isFullyDualizablePart E.isPart (1 : ℕ)) hP
    (E.isPart.1.2 (1 : ℕ)) hN
  exact (isTruncatedMap_id_iff_isNCategory hX).1 (isTruncatedMap_id_map_of_levelwise
    (toFibrantModel _) (fun K => hP.2.1 K.unop) (fun K => hX.2.1 K.unop)
    (isWeakEquivalence_toFibrantModel _) ((isTruncatedMap_id_iff_isNCategory hP).2 h))

end HigherFusion

end
