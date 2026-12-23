import Canon.DefectTQFT.RTDefect.FoldedProduct
import Canon.Lemmas.DefectTQFT.RTDefect.Constructed.FoldedProduct
import Canon.Lemmas.DefectTQFT.RTDefect.Constructed.GradedPairs
import Canon.Lemmas.DefectTQFT.RTDefect.SplitSemisimple

/-!
# A surface label that is not transparent

The group algebra of the lines graded by `ℤ/3`, paired with the unit, labels a surface between
two copies of their category in the constructed folded product.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj TensorCat
open scoped CategoryTheory.Obj

noncomputable section

namespace DefectTQFT.RTDefect.GradedAlgebra

open TensorCat.CyclicLift

attribute [local instance] frobenius FrobeniusObj.instTensorUnit Functor.obj.instComonObj
  FrobeniusObj.map pairRightRigid TensorCat.matCompletionLinear pairBraided pairAlgebra
  pairingBraided

/-- The folded product of the category with itself. -/
abbrev gradedProduct : FoldedProduct (ZMod 7) gradedTwist gradedTwist :=
  constructedFoldedProduct (k := ZMod 7) (VecG.isTwist_twist cocycle) (VecG.isTwist_twist cocycle)
    (IsSplitSemisimple.vecG _) (IsSplitSemisimple.vecG _)

/-- The group algebra as a surface label. -/
def surface : SurfaceLabel gradedProduct :=
  letI := DeligneProduct.boxMonoidal (ZMod 7) Graded (RevBraided Graded)
  @SurfaceLabel.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ gradedProduct
    ((DeligneProduct.box (ZMod 7) Graded (RevBraided Graded)).obj pairObj)
    (FrobeniusObj.map (DeligneProduct.box (ZMod 7) Graded (RevBraided Graded)) pairObj)
    (isDeltaSeparableSymmetric_image (DeligneProduct.box (ZMod 7) Graded (RevBraided Graded))
      pairsTwist
      (Mat_.isRibbon_twist (isRibbon_pairTwist (VecG.isRibbon_twist cocycle)
        (VecG.isRibbon_twist cocycle)))
      pairObj (isProdTwist_pairTwist gradedTwist gradedTwist all (𝟙_ Graded))
      pair_comul_mul pair_pairing_symm)

end DefectTQFT.RTDefect.GradedAlgebra

end
