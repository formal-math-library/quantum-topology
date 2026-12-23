import Canon.DefectTQFT.Orbifold.SpecialDatum
import Canon.Lemmas.DefectTQFT.Orbifold.GroupModel
import Canon.Lemmas.FurtherNotions.SpecialDatum.UnitScalars

/-!
# The special orbifold datum of the group of order two

The data of `GroupModel` satisfy the moves: a special orbifold datum whose algebra has rank two
and whose two sheets act differently on `T`.

* `DefectTQFT.RelationModel.twoDatum`: this datum.
-/

noncomputable section

namespace DefectTQFT.RelationModel

open CategoryTheory MonoidalCategory MonObj ComonObj

attribute [local instance] RelationModel.braided RelationModel.rightRigid

/-- The identity is a ribbon structure of the finite matrices, which are symmetric. -/
theorem isRibbon_refl : TensorCat.IsRibbon (Iso.refl (𝟭 HMat)) := by
  refine ⟨fun X Y => ?_, fun X => ?_⟩
  · simp [monodromy_eq]
  · simp

-- each axiom is decided on up to sixty-four triples of pairs
set_option maxHeartbeats 1000000 in
/-- The special orbifold datum of `ℤ/2`. -/
def twoDatum : SpecialOrbifoldDatum ℂ (Iso.refl (𝟭 HMat)) := by
  have h2 := twoPhi_zpow
  have h3 := isRel_counit
  refine
    { exists_mulEquiv_end := FurtherNotions.UnitScalars.exists_mulEquiv_matrix
      isRibbon := isRibbon_refl
      A := twoAlg
      comul_mul := ?_
      symmetric := ?_
      T := twoLine
      bimodule := twoBimodule
      alpha := twoAlpha
      alphaBar := twoAlphaBar
      psi := Iso.refl _
      phi := twoPhi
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
    | (apply IsRel.smul (n := 2); assumption))
  all_goals decide +kernel

end DefectTQFT.RelationModel

end
