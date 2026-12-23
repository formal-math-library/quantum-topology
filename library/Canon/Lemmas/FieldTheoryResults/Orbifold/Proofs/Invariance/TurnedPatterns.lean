/-
The balls of the patterns `{0, 1}` and `{3, 4}` with one colour.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.ThreeFourMirror
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.ZeroOneMirror
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.OneFour

/-!
# The balls of the patterns `{0, 1}` and `{3, 4}` with one colour

For any colour and any five coupons that satisfy the identity of one of the patterns `{0, 1}` and
`{3, 4}`, in either sign, the pattern has its ball.  The duals turned the other way are those of
the pivotal structure whose twist is the twist of the category.

## Main results

* `FieldTheoryResults.Orbifold.hasColouredBall_zeroOne`,
  `FieldTheoryResults.Orbifold.hasColouredBall_zeroOne_opposite`,
  `FieldTheoryResults.Orbifold.hasColouredBall_threeFour`,
  `FieldTheoryResults.Orbifold.hasColouredBall_threeFour_opposite`: the balls.
-/

open Set CategoryTheory MonoidalCategory TensorCat Autonomous RibbonGraphB
open CategoryTheory.PivotalCategoryB (leftDualPairing pivotalIso pivotalIso_naturality)
open DefectTQFT DefectTQFT.MoveBall
open DefectTQFT.MoveBall.PatternPlan (legAt missed_legAt)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Preadditive C]
  [MonoidalPreadditive C] [BraidedCategory C] [PivotalCategoryB C] {k : Type w} [Semiring k]
  [Linear k C]
  (hθ : TensorCat.IsRibbon (pivotalTwist C pivotalIso pivotalIso_naturality))
  {X : C} (g : Fin 5 → (X ⊗ X ⟶ X ⊗ X)) {δ : k}

set_option maxHeartbeats 2000000 in
/-- **The ball of `{0, 1}`** from the identity of its coupons. -/
theorem hasColouredBall_zeroOne
    (hrel : (𝟙 (X ⊗ ((Xᘁ : C) ⊗ X)) ⊗≫
        (X ⊗ (Xᘁ : C)) ◁ η_ X (Xᘁ : C) ▷ X ⊗≫
        X ◁ (β_ X (Xᘁ : C)).inv ▷ ((Xᘁ : C) ⊗ X) ⊗≫
        g 3 ▷ ((Xᘁ : C) ⊗ ((Xᘁ : C) ⊗ X)) ⊗≫
        X ◁ @ExactPairing.evaluation C _ _ (Xᘁ : C) X
            (leftDualPairing X) ▷ ((Xᘁ : C) ⊗ X) ⊗≫
        X ◁ (β_ (Xᘁ : C) X).hom ⊗≫
        g 2 ▷ (Xᘁ : C) ⊗≫
        ((X ⊗ X) ⊗ (Xᘁ : C)) ◁ η_ X (Xᘁ : C) ⊗≫
        (X ⊗ X) ◁ (β_ (Xᘁ : C) X).hom ▷ (Xᘁ : C) ⊗≫
        X ◁ g 4 ▷ ((Xᘁ : C) ⊗ (Xᘁ : C)) ⊗≫
        (X ⊗ X) ◁ @ExactPairing.evaluation C _ _ (Xᘁ : C) X
            (leftDualPairing X) ▷ (Xᘁ : C) ⊗≫
        𝟙 (X ⊗ (X ⊗ (Xᘁ : C)))) = δ • (𝟙 (X ⊗ ((Xᘁ : C) ⊗ X)) ⊗≫
        (X ⊗ ((Xᘁ : C) ⊗ X)) ◁ η_ X (Xᘁ : C) ⊗≫
        (X ⊗ (Xᘁ : C)) ◁ g 0 ▷ (Xᘁ : C) ⊗≫
        X ◁ ε_ X (Xᘁ : C) ▷ (X ⊗ (Xᘁ : C)) ⊗≫
        g 1 ▷ (Xᘁ : C) ⊗≫
        𝟙 (X ⊗ (X ⊗ (Xᘁ : C))))) :
    HasColouredBall hθ X true {0, 1} g δ 1 := by
  have hreg := fun i => isInnerRegular_squeezedCells zeroOnePlan.isTilt_tiltMap zeroOne_places_mem
    true (fun i _ hl w => det3_reslot_zeroOne i hl w) i
  refine hasColouredBall_plan hθ isDrawable_zeroOnePlan zeroOne_places_mem X g
    isOrdered_zeroOnePlan isClear_zeroOnePlan hreg ?_
  rw [one_smul]
  let F := squeezedCells zeroOnePlan.isTilt_tiltMap zeroOne_places_mem
  have h := fun i => isDrawnBy_cellData isDrawable_zeroOnePlan
    zeroOne_places_mem X g isOrdered_zeroOnePlan isClear_zeroOnePlan hreg i
  have hcol : ∀ i a, (cellData F true X g i).obj a =
      triangleColours X X X X X X X X X X (missed {0, 1} i a.1) a.2 :=
    fun i a => (triangleColours_const X _ _).symm
  have hgc : ∀ i l (hl : l ∈ sideSet ({0, 1} : Finset (Fin 5)) i), Arrow.mk (g l) =
      Arrow.mk ((cellData F true X g i).coupon (legAt zeroOne_places_mem true hl 0).1) :=
    fun i l hl => congrArg (fun m => Arrow.mk (g m))
      (missed_legAt zeroOne_places_mem true hl 0).symm
  have w := word_zeroOnePair (h false) (hcol false)
  have w' := word_zeroOneThree (h true) (hcol true)
  refine SurgeryHQFT.zeroOne_presentedVal_opposite hθ _ _
    (A := X) (B := X) (E := X) (F := X) (G := X) (Q := X) (S := X) (T := X) (V := X) (Z := X)
    (isLevelled_zeroOneThree (h true)) (isLevelled_zeroOnePair (h false))
    (isRowChain_zeroOneThree (h true)) (isRowChain_zeroOnePair (h false))
    (t₁ := g 3) (t₂ := g 2) (t₃ := g 4) (u₁ := g 0) (u₂ := g 1)
    (w' 0) (w' 1) (w' 2) (w' 3) (w' 4) (w' 5) (w' 6) (w' 7) (w' 8) (w' 9) (w' 10)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (w 0) (w 1) (w 2) (w 3) (w 4) ?_ ?_ ?_ ?_
    hrel
  · exact hasSlabValue_zeroOneThree1 (h true) (windows_off_zeroOneSlab 0 (by decide)) _ _
  · exact hasSlabValue_zeroOneThree2 (h true) (windows_off_zeroOneSlab 1 (by decide)) _
      (hgc true 3 _)
      rfl rfl rfl rfl _ _
  · exact hasSlabValue_zeroOneThree3 (h true) _ _
  · exact hasSlabValue_zeroOneThree4 (h true) (windows_off_zeroOneSlab 3 (by decide)) _ _
  · exact hasSlabValue_zeroOneThree5 (h true) _ _
  · exact hasSlabValue_zeroOneThree6 (h true) (windows_off_zeroOneSlab 5 (by decide)) _
      (hgc true 2 _)
      rfl rfl rfl rfl _ _
  · exact hasSlabValue_zeroOneThree7 (h true) (windows_off_zeroOneSlab 6 (by decide)) _ _
  · exact hasSlabValue_zeroOneThree8 (h true) _ _
  · exact hasSlabValue_zeroOneThree9 (h true) (windows_off_zeroOneSlab 8 (by decide)) _
      (hgc true 4 _)
      rfl rfl rfl rfl _ _
  · exact hasSlabValue_zeroOneThree10 (h true) (windows_off_zeroOneSlab 9 (by decide)) _ _
  · exact hasSlabValue_zeroOnePair_cup (h false) _ _ _
  · exact hasSlabValue_zeroOnePair_lower (h false) _ _
      (hgc false 0 _)
      rfl rfl rfl rfl _ _
  · exact hasSlabValue_zeroOnePair_cap (h false) _ _ _
  · exact hasSlabValue_zeroOnePair_upper (h false) _ _
      (hgc false 1 _)
      rfl rfl rfl rfl _ _

set_option maxHeartbeats 2000000 in
/-- **The ball of `{0, 1}`** in the opposite sign from the identity of its coupons. -/
theorem hasColouredBall_zeroOne_opposite
    (hrel : (𝟙 (X ⊗ (X ⊗ (Xᘁ : C))) ⊗≫
        (X ⊗ X) ◁ η_ X (Xᘁ : C) ▷ (Xᘁ : C) ⊗≫
        X ◁ g 4 ▷ ((Xᘁ : C) ⊗ (Xᘁ : C)) ⊗≫
        (X ⊗ X) ◁ (β_ (Xᘁ : C) X).inv ▷ (Xᘁ : C) ⊗≫
        ((X ⊗ X) ⊗ (Xᘁ : C)) ◁ @ExactPairing.evaluation C _ _ (Xᘁ : C) X
            (leftDualPairing X) ⊗≫
        g 2 ▷ (Xᘁ : C) ⊗≫
        X ◁ (β_ (Xᘁ : C) X).inv ⊗≫
        X ◁ η_ X (Xᘁ : C) ▷ ((Xᘁ : C) ⊗ X) ⊗≫
        g 3 ▷ ((Xᘁ : C) ⊗ ((Xᘁ : C) ⊗ X)) ⊗≫
        X ◁ (β_ X (Xᘁ : C)).hom ▷ ((Xᘁ : C) ⊗ X) ⊗≫
        (X ⊗ (Xᘁ : C)) ◁ @ExactPairing.evaluation C _ _ (Xᘁ : C) X
            (leftDualPairing X) ▷ X ⊗≫
        𝟙 (X ⊗ ((Xᘁ : C) ⊗ X))) = δ • (𝟙 (X ⊗ (X ⊗ (Xᘁ : C))) ⊗≫
        g 1 ▷ (Xᘁ : C) ⊗≫
        X ◁ @ExactPairing.coevaluation C _ _ (Xᘁ : C) X
            (leftDualPairing X) ▷ (X ⊗ (Xᘁ : C)) ⊗≫
        (X ⊗ (Xᘁ : C)) ◁ g 0 ▷ (Xᘁ : C) ⊗≫
        ((X ⊗ (Xᘁ : C)) ⊗ X) ◁ @ExactPairing.evaluation C _ _ (Xᘁ : C) X
            (leftDualPairing X) ⊗≫
        𝟙 (X ⊗ ((Xᘁ : C) ⊗ X)))) :
    HasColouredBall hθ X false {0, 1} g δ 1 := by
  have hreg := fun i => isInnerRegular_squeezedCells zeroOnePlan.isTilt_tiltMap zeroOne_places_mem
    true (fun i _ hl w => det3_reslot_zeroOne i hl w) i
  have hreg' := isInnerRegular_mirror_squeezedCells zeroOnePlan.isTilt_tiltMap zeroOne_places_mem
    (σ := true) fun i _ hl w => det3_reslot_zeroOne i hl w
  refine hasColouredBall_plan_mirror hθ isDrawable_zeroOnePlan zeroOne_places_mem X g
    isOrdered_zeroOnePlan isClear_zeroOnePlan hreg hreg' ?_
  rw [one_smul]
  let F := squeezedCells zeroOnePlan.isTilt_tiltMap zeroOne_places_mem
  have h := fun i => isDrawnBy_cellData isDrawable_zeroOnePlan
    zeroOne_places_mem X g isOrdered_zeroOnePlan isClear_zeroOnePlan hreg i
  let d' := fun i => cellData F.mirror (!true) X g i
  have hU₂ := isUpsideDown_zeroOnePair (h false) (hreg' false) (d' false) fun _ => rfl
  have hU₃ := isUpsideDown_zeroOneThree (h true) (hreg' true) (d' true) fun _ => rfl
  have hcol : ∀ i a, (cellData F true X g i).obj a =
      triangleColours X X X X X X X X X X (missed {0, 1} i a.1) a.2 :=
    fun i a => (triangleColours_const X _ _).symm
  have hgc : ∀ i l (hl : l ∈ sideSet ({0, 1} : Finset (Fin 5)) i), Arrow.mk (g l) =
      Arrow.mk ((d' i).coupon (legAt zeroOne_places_mem true hl 0).1) :=
    fun i l hl => congrArg (fun m => Arrow.mk (g m))
      (missed_legAt zeroOne_places_mem true hl 0).symm
  have w := fun r => (hU₂.row_word (isRowOf_zeroOnePair (h false) r)).trans
    (word_zeroOnePair (h false) (hcol false) r)
  have w' := fun r => (hU₃.row_word (isRowOf_zeroOneThree (h true) r)).trans
    (word_zeroOneThree (h true) (hcol true) r)
  refine SurgeryHQFT.zeroOne_presentedVal hθ _ _
    (A := X) (B := X) (E := X) (F := X) (G := X) (Q := X) (S := X) (T := X) (V := X) (Z := X)
    (R := zeroOneThreeMirrorRows (h true) (hreg' true) (d' true) fun _ => rfl)
    (R' := zeroOnePairMirrorRows (h false) (hreg' false) (d' false) fun _ => rfl)
    (hU₃.isLevelled (isLevelled_zeroOneThree (h true))
      (TetraSystem.IsDrawnBy.isFrontPicture_drawing _)
      (TetraSystem.IsDrawnBy.isFramedToViewer_drawing _))
    (hU₂.isLevelled (isLevelled_zeroOnePair (h false))
      (TetraSystem.IsDrawnBy.isFrontPicture_drawing _)
      (TetraSystem.IsDrawnBy.isFramedToViewer_drawing _))
    (Diagram.IsUpsideDown.isRowChain (isRowChain_zeroOneThree (h true)) fun _ => rfl)
    (Diagram.IsUpsideDown.isRowChain (isRowChain_zeroOnePair (h false)) fun _ => rfl)
    (t₁ := g 4) (t₂ := g 2) (t₃ := g 3) (u₁ := g 1) (u₂ := g 0)
    (w' 10) (w' 9) (w' 8) (w' 7) (w' 6) (w' 5) (w' 4) (w' 3) (w' 2) (w' 1) (w' 0)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (w 4) (w 3) (w 2) (w 1) (w 0) ?_ ?_ ?_ ?_
    hrel
  · exact hasSlabValue_zeroOneThree_mirror1 (h true) (hreg' true) (d' true) (fun _ => rfl) _ _
  · exact hasSlabValue_zeroOneThree_mirror2 (h true) (hreg' true) (d' true) (fun _ => rfl) _
      (hgc true 4 _)
      rfl rfl rfl rfl _ _
  · exact hasSlabValue_zeroOneThree_mirror3 (h true) (hreg' true) (d' true) (fun _ => rfl) _ _
  · exact hasSlabValue_zeroOneThree_mirror4 (h true) (hreg' true) (d' true) (fun _ => rfl) _ _
  · exact hasSlabValue_zeroOneThree_mirror5 (h true) (hreg' true) (d' true) (fun _ => rfl) _
      (hgc true 2 _)
      rfl rfl rfl rfl _ _
  · exact hasSlabValue_zeroOneThree_mirror6 (h true) (hreg' true) (d' true) (fun _ => rfl) _ _
  · exact hasSlabValue_zeroOneThree_mirror7 (h true) (hreg' true) (d' true) (fun _ => rfl) _ _
  · exact hasSlabValue_zeroOneThree_mirror8 (h true) (hreg' true) (d' true) (fun _ => rfl) _ _
  · exact hasSlabValue_zeroOneThree_mirror9 (h true) (hreg' true) (d' true) (fun _ => rfl) _
      (hgc true 3 _)
      rfl rfl rfl rfl _ _
  · exact hasSlabValue_zeroOneThree_mirror10 (h true) (hreg' true) (d' true) (fun _ => rfl) _ _
  · exact hasSlabValue_zeroOnePair_mirror1 (h false) (hreg' false) (d' false) (fun _ => rfl) _
      (hgc false 1 _)
      rfl rfl rfl rfl _ _
  · exact hasSlabValue_zeroOnePair_mirror2 (h false) (hreg' false) (d' false) (fun _ => rfl) _ _
  · exact hasSlabValue_zeroOnePair_mirror3 (h false) (hreg' false) (d' false) (fun _ => rfl) _
      (hgc false 0 _)
      rfl rfl rfl rfl _ _
  · exact hasSlabValue_zeroOnePair_mirror4 (h false) (hreg' false) (d' false) (fun _ => rfl) _ _

/-- **The ball of `{3, 4}`** from the identity of its coupons. -/
theorem hasColouredBall_threeFour
    (hrel : (𝟙 (X ⊗ (X ⊗ (Xᘁ : C))) ⊗≫
        ((X ⊗ X) ⊗ (Xᘁ : C)) ◁ η_ X (Xᘁ : C) ⊗≫
        (X ⊗ X) ◁ (β_ (Xᘁ : C) X).hom ▷ (Xᘁ : C) ⊗≫
        X ◁ g 0 ▷ ((Xᘁ : C) ⊗ (Xᘁ : C)) ⊗≫
        (X ⊗ X) ◁ @ExactPairing.evaluation C _ _ (Xᘁ : C) X
            (leftDualPairing X) ▷ (Xᘁ : C) ⊗≫
        g 2 ▷ (Xᘁ : C) ⊗≫
        X ◁ (β_ X (Xᘁ : C)).hom ⊗≫
        (X ⊗ (Xᘁ : C)) ◁ η_ X (Xᘁ : C) ▷ X ⊗≫
        X ◁ (β_ X (Xᘁ : C)).inv ▷ ((Xᘁ : C) ⊗ X) ⊗≫
        g 1 ▷ ((Xᘁ : C) ⊗ ((Xᘁ : C) ⊗ X)) ⊗≫
        X ◁ @ExactPairing.evaluation C _ _ (Xᘁ : C) X
            (leftDualPairing X) ▷ ((Xᘁ : C) ⊗ X) ⊗≫
        𝟙 (X ⊗ ((Xᘁ : C) ⊗ X))) = δ • (𝟙 (X ⊗ (X ⊗ (Xᘁ : C))) ⊗≫
        g 3 ▷ (Xᘁ : C) ⊗≫
        X ◁ @ExactPairing.coevaluation C _ _ (Xᘁ : C) X
            (leftDualPairing X) ▷ (X ⊗ (Xᘁ : C)) ⊗≫
        (X ⊗ (Xᘁ : C)) ◁ g 4 ▷ (Xᘁ : C) ⊗≫
        (X ⊗ ((Xᘁ : C) ⊗ X)) ◁ @ExactPairing.evaluation C _ _ (Xᘁ : C) X
            (leftDualPairing X) ⊗≫
        𝟙 (X ⊗ ((Xᘁ : C) ⊗ X)))) :
    HasColouredBall hθ X true {3, 4} g δ 1 := by
  have hd := isDrawable_threeFourPlan
  refine hasColouredBall_plan hθ hd threeFour_places_mem X g isOrdered_threeFourPlan
    isClear_threeFourPlan isInnerRegular_threeFour ?_
  rw [one_smul]
  exact presentedVal_threeFourPlan (t₁ := g 0) (t₂ := g 2) (t₃ := g 1) (u₁ := g 3) (u₂ := g 4)
    (a := X) (b := X) (e := X) (f := X) (g := X) (q := X) (s := X) (t := X) (v := X) (z := X) _ _
    (PatternPlan.isRunning_cuts threeFour_places_mem hd)
    (PatternPlan.isRunning_cuts threeFour_places_mem hd) _ _
    (PatternPlan.seen_cuts threeFour_places_mem hd) (PatternPlan.seen_cuts threeFour_places_mem hd)
    (fun _ => (triangleColours_const X _ _).symm) (fun _ => (triangleColours_const X _ _).symm)
    (fun hk => arrow_coupon_cellData _ _ X g _ hk) (fun hk => arrow_coupon_cellData _ _ X g _ hk)
    (fun hk => arrow_coupon_cellData _ _ X g _ hk) (fun hk => arrow_coupon_cellData _ _ X g _ hk)
    (fun hk => arrow_coupon_cellData _ _ X g _ hk) hrel

set_option maxHeartbeats 1000000 in
/-- **The ball of `{3, 4}`** in the opposite sign from the identity of its coupons. -/
theorem hasColouredBall_threeFour_opposite
    (hrel : (𝟙 (X ⊗ ((Xᘁ : C) ⊗ X)) ⊗≫
        X ◁ η_ X (Xᘁ : C) ▷ ((Xᘁ : C) ⊗ X) ⊗≫
        g 1 ▷ ((Xᘁ : C) ⊗ ((Xᘁ : C) ⊗ X)) ⊗≫
        X ◁ (β_ X (Xᘁ : C)).hom ▷ ((Xᘁ : C) ⊗ X) ⊗≫
        (X ⊗ (Xᘁ : C)) ◁ @ExactPairing.evaluation C _ _ (Xᘁ : C) X
            (leftDualPairing X) ▷ X ⊗≫
        X ◁ (β_ X (Xᘁ : C)).inv ⊗≫
        g 2 ▷ (Xᘁ : C) ⊗≫
        (X ⊗ X) ◁ η_ X (Xᘁ : C) ▷ (Xᘁ : C) ⊗≫
        X ◁ g 0 ▷ ((Xᘁ : C) ⊗ (Xᘁ : C)) ⊗≫
        (X ⊗ X) ◁ (β_ (Xᘁ : C) X).inv ▷ (Xᘁ : C) ⊗≫
        ((X ⊗ X) ⊗ (Xᘁ : C)) ◁ @ExactPairing.evaluation C _ _ (Xᘁ : C) X
            (leftDualPairing X) ⊗≫
        𝟙 (X ⊗ (X ⊗ (Xᘁ : C)))) = δ • (𝟙 (X ⊗ ((Xᘁ : C) ⊗ X)) ⊗≫
        (X ⊗ ((Xᘁ : C) ⊗ X)) ◁ η_ X (Xᘁ : C) ⊗≫
        (X ⊗ (Xᘁ : C)) ◁ g 4 ▷ (Xᘁ : C) ⊗≫
        X ◁ ε_ X (Xᘁ : C) ▷ (X ⊗ (Xᘁ : C)) ⊗≫
        g 3 ▷ (Xᘁ : C) ⊗≫
        𝟙 (X ⊗ (X ⊗ (Xᘁ : C))))) :
    HasColouredBall hθ X false {3, 4} g δ 1 := by
  have hreg := isInnerRegular_threeFour
  have hreg' := isInnerRegular_mirror_squeezedCells (σ := true) threeFourPlan.isTilt_tiltMap
    threeFour_places_mem fun i _ hl w => det3_reslot_threeFour i hl w
  have hdrawn := isDrawnBy_cellData isDrawable_threeFourPlan threeFour_places_mem X g
    isOrdered_threeFourPlan isClear_threeFourPlan hreg
  refine hasColouredBall_plan_mirror hθ isDrawable_threeFourPlan threeFour_places_mem X g
    isOrdered_threeFourPlan isClear_threeFourPlan hreg hreg' ?_
  rw [one_smul]
  refine presentedVal_threeFourPlan_mirror (k := k) _
    (PatternPlan.isRunning_cuts _ isDrawable_threeFourPlan) (hdrawn true)
    (PatternPlan.seen_cuts _ isDrawable_threeFourPlan) (hreg' true) _ (fun _ => rfl)
    (A := X) (B := X) (E := X) (F := X) (G := X) (Q := X) (S := X) (T := X) (V := X) (Z := X)
    (fun _ => (triangleColours_const X _ _).symm)
    (PatternPlan.isRunning_cuts _ isDrawable_threeFourPlan) (hdrawn false)
    (PatternPlan.seen_cuts _ isDrawable_threeFourPlan) (hreg' false) _ (fun _ => rfl)
    (fun _ => (triangleColours_const X _ _).symm)
    _ _ (t₁ := g 1) (t₂ := g 2) (t₃ := g 0) (u₁ := g 4) (u₂ := g 3)
    ?_ ?_ ?_ ?_ ?_ hrel
  all_goals
    refine congrArg (fun m => Arrow.mk (g m)) (Eq.symm ?_)
    first
      | exact missed_threeLeg _ _
      | exact missed_slot _

end FieldTheoryResults.Orbifold

end
