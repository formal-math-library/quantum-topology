import Canon.DefectTQFT.Orbifold.CrossingCategory
import Canon.Lemmas.DefectTQFT.Orbifold.GroupDatum
import Canon.Lemmas.DefectTQFT.Orbifold.GroupLines

/-!
# Objects of the category of crossings of the group of order two

* `DefectTQFT.RelationModel.shiftObject c`: the shifted bimodules as objects over the datum of
  `ℤ/2`; the algebra itself for `c = 0`.
-/

noncomputable section

namespace DefectTQFT.RelationModel

open CategoryTheory MonoidalCategory MonObj ComonObj

attribute [local instance] RelationModel.braided RelationModel.rightRigid

-- each axiom is decided on all triples and pairs of basis elements
set_option maxHeartbeats 4000000 in
/-- The shifted bimodule as an object over the datum of `ℤ/2`. -/
def shiftObject (c : Fin 2) : twoDatum.CrossingObject := by
  refine
    { X := twoAlg
      bimodule := shiftBimodule c
      tau := shiftTau c
      tauBar := shiftTauBar c
      contraction_tau := ?_
      tau_contraction := ?_
      contraction_tauBar := ?_
      tauBar_contraction := ?_
      tau_left := ?_
      tau_right := ?_
      tau_right_other := ?_
      tauBar_left := ?_
      tauBar_right := ?_
      tauBar_right_other := ?_
      slide_fst := ?_
      slide_snd := ?_
      slide_third := ?_
      tau_tauBar := ?_
      tauBar_tau := ?_
      bend_tau_tauBar := ?_
      bend_tauBar_tau := ?_ }
  all_goals try intro i
  all_goals try (obtain rfl | rfl : i = 0 ∨ i = 1 := by omega)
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
  all_goals obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
  all_goals dsimp only [twoDatum]
  all_goals decide +kernel

end DefectTQFT.RelationModel

end
