/-
Weighted balls of the patterns `{0, 1}` and `{3, 4}`.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.BendSlides
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.StrandSlides
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.WeightedOneFour
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.TurnedPatterns
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Moves.ThreeFourOpposite
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Moves.ZeroOneOpposite
import Canon.Lemmas.TensorCat.Cyclotomic
import Canon.Lemmas.TensorCat.TwistKink

/-!
# Weighted balls of the patterns `{0, 1}` and `{3, 4}`

With the turned coupons read as maps of three straight lines the identities of the two patterns
are kept when a map is put on an outer line.  The turns are those of the twisted pairing, the left
duality of the pivotal structure of the twist.

## Main results

* `FieldTheoryResults.Orbifold.hasWeightedBall_zeroOne`, `hasWeightedBall_threeFour`: the balls.
-/

open Function Finset
open CategoryTheory MonoidalCategory DefectTQFT TensorCat
open CategoryTheory.PivotalCategoryB (leftDualPairing pivotalIso pivotalIso_naturality)

noncomputable section

universe w v u

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

omit [MonoidalLinear k C] in
/-- Balls for equal twists. -/
theorem hasColouredBall_of_twist_eq {θ' : 𝟭 C ≅ 𝟭 C} (e : θ' = θ) {hθ' : IsRibbon θ'}
    {hθ : IsRibbon θ} {X : C} {σ : Bool} {P : Finset (Fin 5)}
    {g : Fin 5 → (X ⊗ X ⟶ X ⊗ X)} {δ c : k} (h : HasColouredBall hθ' X σ P g δ c) :
    HasColouredBall hθ X σ P g δ c := by
  subst e
  exact h

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The twisted coevaluation is the coevaluation of the twisted pairing. -/
theorem coevaluationTwisted_eq_pairing (hθ : IsRibbon θ) (X : C) :
    TensorCat.coevaluationTwisted θ X =
      @ExactPairing.coevaluation C _ _ (Xᘁ : C) X (twistedPairing θ X) :=
  ModifiedTrace.coevaluation_comp_braiding_comp_twist hθ X

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The turns of the pivotal structure of a twist are those of the twisted pairing. -/
theorem leftDualPairing_twistPivotal (hθ : IsRibbon θ) (X : C) :
    let _ : PivotalCategoryB C := twistPivotal θ hθ.1
    @ExactPairing.evaluation C _ _ (Xᘁ : C) X (leftDualPairing X) = evaluationTwisted θ X ∧
      @ExactPairing.coevaluation C _ _ (Xᘁ : C) X (leftDualPairing X) =
        TensorCat.coevaluationTwisted θ X := by
  intro _
  rw [leftDualPairing_evaluation_eq_twistedPairing, leftDualPairing_coevaluation_eq_twistedPairing,
    hθ.1.pivotalTwist_twistPivotal, evaluationTwisted_eq, coevaluationTwisted_eq_pairing hθ]
  exact ⟨rfl, rfl⟩

variable (D : SpecialOrbifoldDatum k θ) (hθ : TensorCat.IsRibbon θ)

/-- The square of the weight of the first sheet. -/
theorem regionWeight_one_sq : (regionWeight D 1 ^ 2 : End D.T) = D.weightAt 0 := by
  rw [pow_two]; rfl

/-- The square of the weight of the second sheet. -/
theorem regionWeight_two_sq : (regionWeight D 2 ^ 2 : End D.T) = D.weightAt 1 := by
  rw [pow_two]; rfl

set_option maxHeartbeats 1000000 in
/-- **Weighted balls of the pattern `{0, 1}`.** -/
theorem hasWeightedBall_zeroOne (σ : Bool) : HasWeightedBall D hθ σ {0, 1} := by
  classical
  let P : PivotalCategoryB C := twistPivotal θ hθ.1
  have e₀ := hθ.1.pivotalTwist_twistPivotal
  have hθ' : IsRibbon (pivotalTwist C pivotalIso pivotalIso_naturality) := e₀.symm ▸ hθ
  obtain ⟨hev, hcv⟩ := leftDualPairing_twistPivotal hθ D.T
  cases σ
  · refine hasWeightedBall_of_slide D
      (fun g => D.T ◁ crossedCap θ (g 4) ≫ (α_ D.T D.T (D.Tᘁ : C)).inv ≫ g 2 ▷ (D.Tᘁ : C) ≫ (α_ D.T D.T (D.Tᘁ : C)).hom ≫
          D.T ◁ (β_ (D.Tᘁ : C) D.T).inv ≫ (α_ D.T (D.Tᘁ : C) D.T).inv ≫ crossedCup θ (g 3) ▷ D.T ≫ (α_ D.T (D.Tᘁ : C) D.T).hom =
        (α_ D.T D.T (D.Tᘁ : C)).inv ≫ g 1 ▷ (D.Tᘁ : C) ≫ (α_ D.T D.T (D.Tᘁ : C)).hom ≫ D.T ◁ bentLeftBottom θ (g 0))
      (fun g hg => hasColouredBall_of_twist_eq e₀ (hasColouredBall_zeroOne_opposite hθ' g ?_))
      ?_ (by decide) (Pi.single 4 (edgeExponent 0 1 2)) (by decide)
      (by unfold IsBalanced; decide) ?_
    · rw [one_smul, hev, hcv]
      rw [← turnAfter_crossedCup (θ := θ) (g 3)] at hg
      simp only [crossedCap, bentLeftBottom] at hg
      exact Eq.trans (by monoidal) (hg.trans (by monoidal))
    · intro g e l hl x hx h
      fin_cases l <;> simp at hl <;> fin_cases x <;> simp at hx
      all_goals
        simp (decide := true) [slidCoupons, insertOnLeg,
          -comp_whiskerRight, -MonoidalCategory.whiskerRight_tensor,
          -MonoidalCategory.tensor_whiskerLeft, -whiskerLeft_comp]
      all_goals
        try simp only [crossedCap_pre_fst, crossedCap_post_snd, crossedCup_post_fst,
          crossedCup_pre_snd, bentLeftBottom_pre_fst, bentLeftBottom_post_fst,
          bentLeftBottom_post_snd]
      all_goals
        first
          | (simp only [layer_pre_fst_assoc, layer_pre_snd_assoc,
              MonoidalCategory.whiskerLeft_comp, Category.assoc, ← layer_third_assoc,
              ← layer_first_assoc, e]; done)
          | simp only [layer_post_fst, layer_post_fst_assoc, layer_post_snd, layer_post_snd_assoc,
              MonoidalCategory.whiskerLeft_comp, layer_third, layer_first,
              layer_braiding_inv_left_assoc, reassoc_of% e]
    · simp only [show cellPositive false {0, 1} 2 = false from rfl,
        show cellPositive false {0, 1} 0 = true from rfl,
        show cellPositive false {0, 1} 3 = true from rfl,
        show cellPositive false {0, 1} 4 = false from rfl,
        show cellPositive false {0, 1} 1 = false from rfl]
      rw [Pi.single_eq_same, show edgeExponent 0 1 2 =
          edgeExponent (edgeStart 3 (1 : Fin 3)) (edgeEnd 3 (1 : Fin 3)) 2 from rfl,
        datumCoupon_leg]
      simp [insertOnLeg, legTop, legPos, couponSign, datumCoupon_zero, regionWeight_two_sq]
      rw [← turnBefore_crossedCup (θ := θ) D.alphaBar,
        ← turnBefore_crossedCap (θ := θ) (D.T ◁ D.weightAt 1 ≫ D.alpha)]
      simp only [bentLeftBottom]
      refine Eq.trans ?_ ((alpha_threeFour_opposite D).trans (by monoidal))
      calc
        _ = 𝟙 _ ⊗≫ (D.T ⊗ D.T) ◁ ((D.Tᘁ : C) ◁ η_ D.T (D.Tᘁ : C)) ⊗≫
            (D.T ⊗ D.T) ◁ ((β_ D.T (D.Tᘁ : C)).inv ≫ D.weightAt 1 ▷ (D.Tᘁ : C)) ▷ (D.Tᘁ : C) ⊗≫ D.T ◁ D.alpha ▷ ((D.Tᘁ : C) ⊗ (D.Tᘁ : C)) ⊗≫
            (D.T ⊗ D.T) ◁ evaluationTwisted θ D.T ▷ (D.Tᘁ : C) ⊗≫ D.alpha ▷ (D.Tᘁ : C) ⊗≫ D.T ◁ (β_ (D.Tᘁ : C) D.T).inv ⊗≫
            (D.T ⊗ (D.Tᘁ : C)) ◁ η_ D.T (D.Tᘁ : C) ▷ D.T ⊗≫ D.T ◁ (β_ (D.Tᘁ : C) D.T).hom ▷ ((D.Tᘁ : C) ⊗ D.T) ⊗≫
            D.alphaBar ▷ ((D.Tᘁ : C) ⊗ ((D.Tᘁ : C) ⊗ D.T)) ⊗≫ D.T ◁ evaluationTwisted θ D.T ▷ ((D.Tᘁ : C) ⊗ D.T) ⊗≫
            𝟙 (D.T ⊗ ((D.Tᘁ : C) ⊗ D.T)) := by monoidal
        _ = _ := by rw [← BraidedCategory.braiding_inv_naturality_right]; monoidal
  · refine hasWeightedBall_of_slide D
      (fun g => (α_ D.T (D.Tᘁ : C) D.T).inv ≫ crossedCap θ (g 3) ▷ D.T ≫ (α_ D.T (D.Tᘁ : C) D.T).hom ≫
          D.T ◁ (β_ (D.Tᘁ : C) D.T).hom ≫ (α_ D.T D.T (D.Tᘁ : C)).inv ≫ g 2 ▷ (D.Tᘁ : C) ≫ (α_ D.T D.T (D.Tᘁ : C)).hom ≫
          D.T ◁ crossedCup θ (g 4) =
        D.T ◁ bentLeftTop (g 0) ≫ (α_ D.T D.T (D.Tᘁ : C)).inv ≫ g 1 ▷ (D.Tᘁ : C) ≫ (α_ D.T D.T (D.Tᘁ : C)).hom)
      (fun g hg => hasColouredBall_of_twist_eq e₀ (hasColouredBall_zeroOne hθ' g ?_))
      ?_ (by decide) (Pi.single 3 (edgeExponent 0 1 2)) (by decide)
      (by unfold IsBalanced; decide) ?_
    · rw [one_smul, hev]
      rw [← turnBefore_crossedCap (θ := θ) (g 3), ← turnBefore_crossedCup (θ := θ) (g 4)] at hg
      simp only [bentLeftTop] at hg
      exact Eq.trans (by monoidal) (hg.trans (by monoidal))
    · intro g e l hl x hx h
      fin_cases l <;> simp at hl <;> fin_cases x <;> simp at hx
      all_goals
        simp (decide := true) [slidCoupons, insertOnLeg,
          -comp_whiskerRight, -MonoidalCategory.whiskerRight_tensor,
          -MonoidalCategory.tensor_whiskerLeft, -whiskerLeft_comp]
      all_goals
        try simp only [crossedCap_pre_fst, crossedCap_post_snd, crossedCup_post_fst,
          crossedCup_pre_snd, bentLeftTop_pre_fst, bentLeftTop_pre_snd, bentLeftTop_post_fst]
      all_goals
        first
          | (simp only [layer_pre_fst, layer_pre_fst_assoc, layer_pre_snd_assoc,
              MonoidalCategory.whiskerLeft_comp, Category.assoc, ← layer_third_assoc,
              ← layer_first_assoc, ← layer_braiding_right_assoc, e]; done)
          | simp only [layer_post_fst, layer_post_fst_assoc, layer_post_snd,
              MonoidalCategory.whiskerLeft_comp, Category.assoc, layer_third, layer_first,
              reassoc_of% e]
    · simp only [show cellPositive true {0, 1} 2 = true from rfl,
        show cellPositive true {0, 1} 0 = false from rfl,
        show cellPositive true {0, 1} 3 = false from rfl,
        show cellPositive true {0, 1} 4 = true from rfl,
        show cellPositive true {0, 1} 1 = true from rfl]
      rw [Pi.single_eq_same, show edgeExponent 0 1 2 =
          edgeExponent (edgeStart 3 (1 : Fin 3)) (edgeEnd 3 (1 : Fin 3)) 2 from rfl,
        datumCoupon_leg]
      simp [insertOnLeg, legTop, legPos, couponSign, datumCoupon_zero, regionWeight_two_sq]
      rw [← turnAfter_crossedCup (θ := θ) D.alphaBar]
      simp only [crossedCap, bentLeftTop]
      exact Eq.trans (by monoidal)
        ((alpha_threeFour D).trans (by monoidal))

set_option maxHeartbeats 1000000 in
/-- **Weighted balls of the pattern `{3, 4}`.** -/
theorem hasWeightedBall_threeFour (σ : Bool) : HasWeightedBall D hθ σ {3, 4} := by
  classical
  let P : PivotalCategoryB C := twistPivotal θ hθ.1
  have e₀ := hθ.1.pivotalTwist_twistPivotal
  have hθ' : IsRibbon (pivotalTwist C pivotalIso pivotalIso_naturality) := e₀.symm ▸ hθ
  obtain ⟨hev, hcv⟩ := leftDualPairing_twistPivotal hθ D.T
  cases σ
  · refine hasWeightedBall_of_slide D
      (fun g => (α_ D.T (D.Tᘁ : C) D.T).inv ≫ crossedCup θ (g 1) ▷ D.T ≫
          (α_ D.T (D.Tᘁ : C) D.T).hom ≫ D.T ◁ (β_ D.T (D.Tᘁ : C)).inv ≫
          (α_ D.T D.T (D.Tᘁ : C)).inv ≫ g 2 ▷ (D.Tᘁ : C) ≫ (α_ D.T D.T (D.Tᘁ : C)).hom ≫
          D.T ◁ crossedCap θ (g 0) =
        D.T ◁ bentLeftTop (g 4) ≫ (α_ D.T D.T (D.Tᘁ : C)).inv ≫ g 3 ▷ (D.Tᘁ : C) ≫
          (α_ D.T D.T (D.Tᘁ : C)).hom)
      (fun g hg => hasColouredBall_of_twist_eq e₀ (hasColouredBall_threeFour_opposite hθ' g ?_))
      ?_ (by decide) (Pi.single 1 (edgeExponent 2 3 2)) (by decide)
      (by unfold IsBalanced; decide) ?_
    · rw [one_smul, hev]
      rw [← turnAfter_crossedCup (θ := θ) (g 1)] at hg
      simp only [crossedCap, bentLeftTop] at hg
      exact Eq.trans (by monoidal) (hg.trans (by monoidal))
    · intro g e l hl x hx h
      fin_cases l <;> simp at hl <;> fin_cases x <;> simp at hx
      all_goals
        simp (decide := true) [slidCoupons, insertOnLeg,
          -comp_whiskerRight, -MonoidalCategory.whiskerRight_tensor,
          -MonoidalCategory.tensor_whiskerLeft, -whiskerLeft_comp]
      all_goals
        try simp only [crossedCap_post_fst, crossedCap_pre_snd, crossedCup_pre_fst,
          crossedCup_post_snd, bentLeftTop_pre_fst, bentLeftTop_pre_snd, bentLeftTop_post_fst]
      all_goals
        first
          | (simp only [layer_pre_fst, layer_pre_fst_assoc, layer_pre_snd_assoc,
              MonoidalCategory.whiskerLeft_comp, Category.assoc, ← layer_third_assoc,
              ← layer_first_assoc, ← layer_braiding_inv_right_assoc, e]; done)
          | simp only [layer_post_fst, layer_post_fst_assoc, layer_post_snd,
              MonoidalCategory.whiskerLeft_comp, Category.assoc, layer_third, layer_first,
              reassoc_of% e]
    · simp only [show cellPositive false {3, 4} 0 = false from rfl,
        show cellPositive false {3, 4} 1 = true from rfl,
        show cellPositive false {3, 4} 2 = false from rfl,
        show cellPositive false {3, 4} 3 = false from rfl,
        show cellPositive false {3, 4} 4 = true from rfl]
      rw [Pi.single_eq_same, show edgeExponent 2 3 2 =
          edgeExponent (edgeStart 0 (2 : Fin 3)) (edgeEnd 0 (2 : Fin 3)) 2 from rfl,
        datumCoupon_leg]
      simp [insertOnLeg, legTop, legPos, couponSign, datumCoupon_zero, regionWeight_one_sq]
      rw [← turnBefore_crossedCap (θ := θ) D.alpha,
        ← turnBefore_crossedCup (θ := θ) (D.T ◁ D.weightAt 0 ≫ D.alphaBar)]
      simp only [bentLeftTop]
      refine Eq.trans ?_ ((alpha_zeroOne_opposite D).trans (by monoidal))
      calc
        _ = 𝟙 _ ⊗≫ (D.T ⊗ (D.Tᘁ : C)) ◁ η_ D.T (D.Tᘁ : C) ▷ D.T ⊗≫
            D.T ◁ ((β_ (D.Tᘁ : C) D.T).hom ≫ D.weightAt 0 ▷ (D.Tᘁ : C)) ▷
              ((D.Tᘁ : C) ⊗ D.T) ⊗≫
            D.alphaBar ▷ ((D.Tᘁ : C) ⊗ ((D.Tᘁ : C) ⊗ D.T)) ⊗≫
            D.T ◁ evaluationTwisted θ D.T ▷ ((D.Tᘁ : C) ⊗ D.T) ⊗≫
            D.T ◁ (β_ D.T (D.Tᘁ : C)).inv ⊗≫ D.alpha ▷ (D.Tᘁ : C) ⊗≫
            ((D.T ⊗ D.T) ⊗ (D.Tᘁ : C)) ◁ η_ D.T (D.Tᘁ : C) ⊗≫
            (D.T ⊗ D.T) ◁ (β_ D.T (D.Tᘁ : C)).inv ▷ (D.Tᘁ : C) ⊗≫
            D.T ◁ D.alpha ▷ ((D.Tᘁ : C) ⊗ (D.Tᘁ : C)) ⊗≫
            (D.T ⊗ D.T) ◁ evaluationTwisted θ D.T ▷ (D.Tᘁ : C) ⊗≫
            𝟙 (D.T ⊗ (D.T ⊗ (D.Tᘁ : C))) := by monoidal
        _ = _ := by rw [← BraidedCategory.braiding_naturality_right]; monoidal
  · refine hasWeightedBall_of_slide D
      (fun g => D.T ◁ crossedCup θ (g 0) ≫ (α_ D.T D.T (D.Tᘁ : C)).inv ≫ g 2 ▷ (D.Tᘁ : C) ≫
          (α_ D.T D.T (D.Tᘁ : C)).hom ≫ D.T ◁ (β_ D.T (D.Tᘁ : C)).hom ≫
          (α_ D.T (D.Tᘁ : C) D.T).inv ≫ crossedCap θ (g 1) ▷ D.T ≫
          (α_ D.T (D.Tᘁ : C) D.T).hom =
        (α_ D.T D.T (D.Tᘁ : C)).inv ≫ g 3 ▷ (D.Tᘁ : C) ≫ (α_ D.T D.T (D.Tᘁ : C)).hom ≫
          D.T ◁ bentLeftBottom θ (g 4))
      (fun g hg => hasColouredBall_of_twist_eq e₀ (hasColouredBall_threeFour hθ' g ?_))
      ?_ (by decide) (Pi.single 0 (edgeExponent 2 3 2)) (by decide)
      (by unfold IsBalanced; decide) ?_
    · rw [one_smul, hev, hcv]
      rw [← turnBefore_crossedCup (θ := θ) (g 0), ← turnBefore_crossedCap (θ := θ) (g 1)] at hg
      simp only [bentLeftBottom] at hg
      exact Eq.trans (by monoidal) (hg.trans (by monoidal))
    · intro g e l hl x hx h
      fin_cases l <;> simp at hl <;> fin_cases x <;> simp at hx
      all_goals
        simp (decide := true) [slidCoupons, insertOnLeg,
          -comp_whiskerRight, -MonoidalCategory.whiskerRight_tensor,
          -MonoidalCategory.tensor_whiskerLeft, -whiskerLeft_comp]
      all_goals
        try simp only [crossedCap_post_fst, crossedCap_pre_snd, crossedCup_pre_fst,
          crossedCup_post_snd, bentLeftBottom_pre_fst, bentLeftBottom_post_fst,
          bentLeftBottom_post_snd]
      all_goals
        first
          | (simp only [layer_pre_fst_assoc, layer_pre_snd_assoc,
              MonoidalCategory.whiskerLeft_comp, Category.assoc, ← layer_third_assoc,
              ← layer_first_assoc, e]; done)
          | simp only [layer_post_fst, layer_post_fst_assoc, layer_post_snd, layer_post_snd_assoc,
              MonoidalCategory.whiskerLeft_comp, layer_third, layer_first,
              layer_braiding_left_assoc, reassoc_of% e]
    · simp only [show cellPositive true {3, 4} 0 = true from rfl,
        show cellPositive true {3, 4} 1 = false from rfl,
        show cellPositive true {3, 4} 2 = true from rfl,
        show cellPositive true {3, 4} 3 = true from rfl,
        show cellPositive true {3, 4} 4 = false from rfl]
      rw [Pi.single_eq_same, show edgeExponent 2 3 2 =
          edgeExponent (edgeStart 0 (2 : Fin 3)) (edgeEnd 0 (2 : Fin 3)) 2 from rfl,
        datumCoupon_leg]
      simp [insertOnLeg, legTop, legPos, couponSign, datumCoupon_zero, regionWeight_one_sq]
      rw [← turnAfter_crossedCup (θ := θ) (D.T ◁ D.weightAt 0 ≫ D.alphaBar)]
      simp only [crossedCap, bentLeftBottom]
      exact Eq.trans (by monoidal) ((alpha_zeroOne D).trans (by monoidal))

end FieldTheoryResults.Orbifold

end
