/-
Labels of domain walls on which the pairs act from both sides.
-/
import Canon.Lemmas.DefectTQFT.Walls.OppositeLabel
import Canon.Lemmas.DefectTQFT.Walls.SumLabels

/-!
# Walls between two copies of the phase of the pairs

In rational vector spaces with the trivial twist:

* `DefectTQFT.SumLabels.betweenLabel i j`: the field, acted on through the coordinate `i` from the
  left and through the coordinate `j` from the right.
* `DefectTQFT.SumLabels.regularLabel`: the pairs, acted on by themselves from both sides.
-/

noncomputable section

namespace DefectTQFT.SumLabels

open CategoryTheory Limits MonoidalCategory MonObj TensorCat AlgebraOverModels DomainWallModels

attribute [local instance] FrobeniusObj.instTensorUnit pairsFrobenius pairsComm vecTwistPivotal

/-- The field labels a wall between two copies of the phase of the pairs through any two
coordinates. -/
def betweenLabel (i j : Fin 2) : WallLabel pairsObj pairsObj where
  algebra := Walls.overOfElements (𝟙_ (FGModuleCat.{0} ℚ)) (coordinate i) (coordinate j)
    (by
      refine FGModuleCat.hom_ext (TensorProduct.ext' fun a b => ?_)
      exact mul_comm (G := ℚ) _ _)
    (by
      refine FGModuleCat.hom_ext (TensorProduct.ext' fun a b => ?_)
      exact mul_comm (G := ℚ) _ _)
  isDeltaSeparableSymmetric := CharacterLabels.isDeltaSeparableSymmetric_over (coordinate i)

/-- The pairs label the trivial wall of their phase. -/
def regularLabel : WallLabel pairsObj pairsObj where
  algebra := Walls.overOfElements pairsObj (𝟙 pairsObj) (𝟙 pairsObj)
    (by simp [IsCommMonObj.mul_comm]) (by simp [IsCommMonObj.mul_comm])
  isDeltaSeparableSymmetric := pairs_isDeltaSeparableSymmetric

end DefectTQFT.SumLabels

end
