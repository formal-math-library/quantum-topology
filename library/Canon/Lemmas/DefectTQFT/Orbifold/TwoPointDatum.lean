import Canon.DefectTQFT.Orbifold.SpecialDatum
import Canon.Lemmas.DefectTQFT.Orbifold.GroupDatum
import Canon.Lemmas.DefectTQFT.Orbifold.TwoPointModel

/-!
# The special orbifold datum of two points

* `DefectTQFT.RelationModel.pointDatum`: the direct sum of two trivial data.
-/

noncomputable section

namespace DefectTQFT.RelationModel

open CategoryTheory MonoidalCategory MonObj ComonObj

attribute [local instance] RelationModel.braided RelationModel.rightRigid

-- each axiom is decided on all triples of points
set_option maxHeartbeats 1000000 in
/-- The direct sum of two trivial special orbifold data. -/
def pointDatum : SpecialOrbifoldDatum ℂ (Iso.refl (𝟭 HMat)) := by
  have h2 : (((1 : ℂˣ) ^ (-2 : ℤ) : ℂˣ) : ℂ) = 1 := by simp
  have h3 := isRel_counit
  refine
    { exists_mulEquiv_end := FurtherNotions.UnitScalars.exists_mulEquiv_matrix
      isRibbon := isRibbon_refl
      A := twoAlg
      comul_mul := ?_
      symmetric := ?_
      T := twoAlg
      bimodule := pointBimodule
      alpha := pointAlpha
      alphaBar := pointAlpha
      psi := Iso.refl _
      phi := 1
      psi_mul_left := by simp
      psi_mul_right := by simp
      contraction_alpha := ?_
      alpha_contraction := ?_
      contraction_alphaBar := ?_
      alphaBar_contraction := ?_
      alpha_left := ?_
      alpha_right_first := ?_
      alpha_right_second := ?_
      alpha_right_third := ?_
      alphaBar_left := ?_
      alphaBar_right_first := ?_
      alphaBar_right_second := ?_
      alphaBar_right_third := ?_
      pentagon := ?_
      alphaBar_alpha := ?_
      alpha_alphaBar := ?_
      crossed_alpha_alphaBar := ?_
      crossed_alphaBar_alpha := ?_
      bent_alpha_alphaBar := ?_
      bent_alphaBar_alpha := ?_
      loop_fst_snd := Eq.trans ?_ (comp_comp_smul_one _ _ _ _).symm
      loop_zero_fst := Eq.trans ?_ (comp_comp_smul_one _ _ _ _).symm
      loop_zero_snd := Eq.trans ?_ (comp_comp_smul_one _ _ _ _).symm }
  all_goals apply eq_of_isRel
  all_goals repeat' (first
    | exact isRel_rel _
    | assumption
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
    | apply IsRel.tensor
    | (apply IsRel.smul (n := 1); simp))
  all_goals decide +kernel

end DefectTQFT.RelationModel

end
