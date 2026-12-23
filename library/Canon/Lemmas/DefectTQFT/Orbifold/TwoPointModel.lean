import Canon.Lemmas.DefectTQFT.Orbifold.GroupModel

/-!
# The data of two points

The direct sum of two trivial data in the category of finite matrices: the algebra and the line
have the basis of the two points and every map keeps the point.

* `DefectTQFT.RelationModel.pointBimodule`, `pointAlpha`: the line and the two equal maps on its
  square.
-/

noncomputable section

namespace DefectTQFT.RelationModel

open CategoryTheory MonoidalCategory MonObj ComonObj

attribute [local instance] RelationModel.braided RelationModel.rightRigid

/-- The functions on two points over themselves, on both sheets by the value at the point. -/
def pointBimodule : BimoduleStructure twoAlg (twoAlg ⊗ twoAlg) twoAlg := by
  refine
    { actLeft := leftRel id
      actRight := rightRel id id
      one_actLeft := ?_
      mul_actLeft := ?_
      actRight_one := ?_
      actRight_mul := ?_
      actLeft_actRight := ?_ }
  all_goals simp only [leftRel, rightRel, MonObj.tensorObj.one_def, MonObj.tensorObj.mul_def,
    one_twoAlg, mul_twoAlg, oneRel, mulRel, tensorμ]
  all_goals apply eq_of_isRel
  all_goals repeat' (first
    | exact isRel_rel _
    | exact isRel_id _
    | exact isRel_associator_hom _ _ _
    | exact isRel_associator_inv _ _ _
    | exact isRel_leftUnitor_hom _
    | exact isRel_leftUnitor_inv _
    | exact isRel_rightUnitor_hom _
    | exact isRel_rightUnitor_inv _
    | exact isRel_braiding_hom _ _
    | exact isRel_braiding_inv _ _
    | exact isRel_coevaluation _
    | exact isRel_evaluation _
    | exact isRel_twist _
    | apply IsRel.comp
    | apply IsRel.whiskerLeft
    | apply IsRel.whiskerRight
    | apply IsRel.tensor)
  all_goals decide +kernel

/-- Equal points are kept and different ones sent to `0`. -/
def pointAlpha : twoAlg ⊗ twoAlg ⟶ twoAlg ⊗ twoAlg :=
  rel fun p : Fin 2 × Fin 2 => if p.1 = p.2 then {p} else 0

end DefectTQFT.RelationModel

end
