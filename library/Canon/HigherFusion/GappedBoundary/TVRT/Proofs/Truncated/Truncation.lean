/-
The truncation of a theory of framed 3-manifolds in linear categories.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.DiscReading
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.Inclusion

/-!
# The value of a truncation at the bounding circle

The truncation of a theory of framed 3-manifolds, followed by a fully faithful functor to a
presented `Cat_ℂ`, has at the bounding circle the double loops at the value of the theory at the
point, and the disc gives their unit object.

## Main statements

* `FurtherNotions.isPointedCircleValue_liftedTruncation`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open HigherBord HigherFusion FurtherProofs.TVRT TensorCat

noncomputable section

namespace FurtherNotions

/-- **The truncation of a theory in `Cat_ℂ`** has at the bounding circle the double loops at the
value at the point, with their unit object for the disc; so every semisimple linear category `B`
that is equivalent to these loops is that value. -/
theorem isPointedCircleValue_liftedTruncation {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hA : IsSymmetricMonoidalComplete A) (hd : HasDuals A)
    (F : (symmMonoidalFun (PBordFrGamma 3 3) A).Obj) {B' : Type*} [Category* B']
    [MonoidalCategory B'] [BraidedCategory B']
    (l : GridComparisons (A.obj (1 : ℕ)) ((PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌) F) B')
    {B : Type 1} [Category.{0} B] [Preadditive B] [Linear ℂ B] [IsLocallyFinite ℂ B]
    [IsSemisimple B] (R : B' ⥤ B) [R.IsEquivalence] {b : B} (i : R.obj (𝟙_ B') ≅ b)
    {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2} (P : CatCPresentation K)
    (J : truncationTarget emptyBordBase (liftedTheory F) ⟶ K)
    (hJ : ∀ x y, IsDwyerKanEquivalence (homSpaceMap (J.app (1 : ℕ)) x y)) :
    P.IsPointedCircleValue
      ((symmMonoidalFun.postcomp framedBordLoop.{1} J).app (op ⦋0⦌) (liftedTruncation F)) B b :=
  isPointedCircleValue_postcomp P J hJ (isCompleteNFoldSegal_truncationTarget (hA.2 (1 : ℕ)) F)
    (hasDiscReading_liftedTruncation hA hd l R i)

end FurtherNotions
