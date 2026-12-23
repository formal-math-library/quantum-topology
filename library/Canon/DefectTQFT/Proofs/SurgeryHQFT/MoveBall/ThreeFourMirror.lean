/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.Coupons
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.MirrorTiltSlabs
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.PlanBallMirror
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.PlanEndData
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.ThreeFour

/-!
# The mirrored ball of the pattern `{3, 4}`

Upside down the two drawings of the plan of `{3, 4}` are those of the opposite sign: the slabs
are those of the original turned over, in the opposite order.  So the values differ by the
dimension of the colour of the edge `34` and the pattern has its ball with that sign.

## Main results

* `DefectTQFT.MoveBall.presentedVal_threeFourPlan_mirror`: the values of the mirrored drawings.
* `DefectTQFT.MoveBall.hasMoveBall_threeFour_opposite`: the ball.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat RibbonGraphB Autonomous
open CategoryTheory.PivotalCategoryB (leftDualPairing pivotalIso pivotalIso_naturality)
open DefectTQFT.MoveBall (Bands EndTurns)
open TangleB.RibbonCat (signedObj)

universe w' w v u

noncomputable section

namespace DefectTQFT.MoveBall

open DualModel (leg)
open PatternPlan (IsRunning)
open SurgeryHQFT (placeColour posCoupon negCoupon HasMoveBall colourDim)

section Values

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [BraidedCategory C]
  [PivotalCategoryB C] (hθ : TensorCat.IsRibbon (pivotalTwist C pivotalIso pivotalIso_naturality))
  {X Y : Boundary C} {A B E F G Q S T V Z : C} {d : k} {EE : EndTurns}
  {cut₃ : Fin ((squeezedCells threeFourPlan.isTilt_tiltMap
    threeFour_places_mem).system true true).card × Fin 4 → ℝ}
  (hrun₃ : IsRunning threeFour_places_mem true true cut₃)
  {d₃ : ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).system true
    true).DualData C}
  (h₃ : ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).system true
    true).IsDrawnBy ((PatternPlan.bands isTurning_threeFourPlan).shape.turnedRead EE) cut₃ d₃
      X Y)
  (hseen₃ : ∀ c, ∀ u ∈ ((squeezedCells threeFourPlan.isTilt_tiltMap
      threeFour_places_mem).system true true).legTimes cut₃ c,
    ((PatternPlan.bands isTurning_threeFourPlan).shape.turnedRead EE
        (threeFourPlan.cellSpace (missed {3, 4} true c.1) (leg c.2 u))).2.1 =
      (PatternPlan.bands isTurning_threeFourPlan).shape.sidePlace
        (threeFourPlan.cellSpace (missed {3, 4} true c.1) (leg c.2 u)))
  (hreg₃ : ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).mirror.system
    false true).IsInnerRegular)
  (d₃' : ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).mirror.system
    false true).DualData C)
  (hobj₃ : ∀ a, d₃'.obj a = d₃.obj a)
  (hcol₃ : ∀ x, d₃.obj x = triangleColours A B E F G Q S T V Z (missed {3, 4} true x.1) x.2)
  {cut₂ : Fin ((squeezedCells threeFourPlan.isTilt_tiltMap
    threeFour_places_mem).system true false).card × Fin 4 → ℝ}
  (hrun₂ : IsRunning threeFour_places_mem true false cut₂)
  {d₂ : ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).system true
    false).DualData C}
  (h₂ : ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).system true
    false).IsDrawnBy ((PatternPlan.bands isTurning_threeFourPlan).shape.turnedRead EE) cut₂ d₂
      X Y)
  (hseen₂ : ∀ c, ∀ u ∈ ((squeezedCells threeFourPlan.isTilt_tiltMap
      threeFour_places_mem).system true false).legTimes cut₂ c,
    ((PatternPlan.bands isTurning_threeFourPlan).shape.turnedRead EE
        (threeFourPlan.cellSpace (missed {3, 4} false c.1) (leg c.2 u))).2.1 =
      (PatternPlan.bands isTurning_threeFourPlan).shape.sidePlace
        (threeFourPlan.cellSpace (missed {3, 4} false c.1) (leg c.2 u)))
  (hreg₂ : ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).mirror.system
    false false).IsInnerRegular)
  (d₂' : ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).mirror.system
    false false).DualData C)
  (hobj₂ : ∀ a, d₂'.obj a = d₂.obj a)
  (hcol₂ : ∀ x, d₂.obj x = triangleColours A B E F G Q S T V Z (missed {3, 4} false x.1) x.2)

include hrun₃ hseen₃ hcol₃ hrun₂ hseen₂ hcol₂

set_option maxHeartbeats 4000000 in
/-- **The values of the two mirrored drawings of `{3, 4}`**: three cells and two. -/
theorem presentedVal_threeFourPlan_mirror (hX : X.IsCentred) (hY : Y.IsCentred)
    {t₁ : E ⊗ V ⟶ A ⊗ B} {t₂ : A ⊗ F ⟶ G ⊗ S} {t₃ : S ⊗ Q ⟶ T ⊗ V}
    {u₁ : F ⊗ Q ⟶ B ⊗ Z} {u₂ : E ⊗ Z ⟶ G ⊗ T}
    (hg₁ : Arrow.mk t₁ = Arrow.mk (d₃'.coupon (threeLeg 1 0).1))
    (hg₂ : Arrow.mk t₂ = Arrow.mk (d₃'.coupon (threeLeg 2 0).1))
    (hg₃ : Arrow.mk t₃ = Arrow.mk (d₃'.coupon (threeLeg 0 0).1))
    (hg₄ : Arrow.mk u₁ =
      Arrow.mk (d₂'.coupon (slot (show (4 : Fin 5) ∈ sideSet {3, 4} false by decide))))
    (hg₅ : Arrow.mk u₂ =
      Arrow.mk (d₂'.coupon (slot (show (3 : Fin 5) ∈ sideSet {3, 4} false by decide))))
    (hrel : (𝟙 (E ⊗ ((Bᘁ : C) ⊗ F)) ⊗≫
        E ◁ η_ V (Vᘁ : C) ▷ ((Bᘁ : C) ⊗ F) ⊗≫
        t₁ ▷ ((Vᘁ : C) ⊗ ((Bᘁ : C) ⊗ F)) ⊗≫
        A ◁ (β_ B (Vᘁ : C)).hom ▷ ((Bᘁ : C) ⊗ F) ⊗≫
        (A ⊗ (Vᘁ : C)) ◁ @ExactPairing.evaluation C _ _ (Bᘁ : C) B
            (leftDualPairing B) ▷ F ⊗≫
        A ◁ (β_ F (Vᘁ : C)).inv ⊗≫
        t₂ ▷ (Vᘁ : C) ⊗≫
        (G ⊗ S) ◁ η_ Q (Qᘁ : C) ▷ (Vᘁ : C) ⊗≫
        G ◁ t₃ ▷ ((Qᘁ : C) ⊗ (Vᘁ : C)) ⊗≫
        (G ⊗ T) ◁ (β_ (Qᘁ : C) V).inv ▷ (Vᘁ : C) ⊗≫
        ((G ⊗ T) ⊗ (Qᘁ : C)) ◁ @ExactPairing.evaluation C _ _ (Vᘁ : C) V
            (leftDualPairing V) ⊗≫
        𝟙 (G ⊗ (T ⊗ (Qᘁ : C)))) =
      d • (𝟙 (E ⊗ ((Bᘁ : C) ⊗ F)) ⊗≫
        (E ⊗ ((Bᘁ : C) ⊗ F)) ◁ η_ Q (Qᘁ : C) ⊗≫
        (E ⊗ (Bᘁ : C)) ◁ u₁ ▷ (Qᘁ : C) ⊗≫
        E ◁ ε_ B (Bᘁ : C) ▷ (Z ⊗ (Qᘁ : C)) ⊗≫
        u₂ ▷ (Qᘁ : C) ⊗≫
        𝟙 (G ⊗ (T ⊗ (Qᘁ : C))))) :
    ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).isDrawnBy_mirror true true
        h₃ hreg₃ d₃' hobj₃).drawing.presentedVal hθ hY hX =
      d • ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).isDrawnBy_mirror true
        false h₂ hreg₂ d₂' hobj₂).drawing.presentedVal hθ hY hX := by
  have hleg₃ : ∀ t j, d₃.obj (threeLeg t j) =
      triangleColours A B E F G Q S T V Z (threeCell t) j := fun t j => by
    rw [hcol₃, missed_threeLeg, threeLeg_snd]
  obtain rfl : d₃.obj (threeLeg 0 0) = V := hleg₃ 0 0
  obtain rfl : d₃.obj (threeLeg 0 1) = S := hleg₃ 0 1
  obtain rfl : d₃.obj (threeLeg 0 2) = T := hleg₃ 0 2
  obtain rfl : d₃.obj (threeLeg 0 3) = Q := hleg₃ 0 3
  obtain rfl : d₃.obj (threeLeg 1 1) = A := hleg₃ 1 1
  obtain rfl : d₃.obj (threeLeg 1 2) = E := hleg₃ 1 2
  obtain rfl : d₃.obj (threeLeg 1 3) = B := hleg₃ 1 3
  obtain rfl : d₃.obj (threeLeg 2 2) = G := hleg₃ 2 2
  obtain rfl : d₃.obj (threeLeg 2 3) = F := hleg₃ 2 3
  have hU₃ := (squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).isUpsideDown_mirror
    true true h₃ hreg₃ d₃' hobj₃
  have hU₂ := (squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).isUpsideDown_mirror
    true false h₂ hreg₂ d₂' hobj₂
  have hM₃ := ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).isDrawnBy_mirror
    true true h₃ hreg₃ d₃' hobj₃)
  have hM₂ := ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).isDrawnBy_mirror
    true false h₂ hreg₂ d₂' hobj₂)
  have hL₃ := hU₃.isLevelled (isLevelled_three hrun₃ h₃ hseen₃) hM₃.isFrontPicture_drawing
    hM₃.isFramedToViewer_drawing
  have hL₂ := hU₂.isLevelled (isLevelled_two hrun₂ h₂ hseen₂) hM₂.isFrontPicture_drawing
    hM₂.isFramedToViewer_drawing
  have hC₃ := Diagram.IsUpsideDown.isRowChain (D' := hM₃.drawing)
    (isRowChain_three hrun₃ h₃ hseen₃) (R' := ![(hU₃.isRowOf (isRowOf_three10 hrun₃ h₃ hseen₃)).row,
      (hU₃.isRowOf (isRowOf_three9 hrun₃ h₃ hseen₃)).row,
      (hU₃.isRowOf (isRowOf_three8 hrun₃ h₃ hseen₃)).row,
      (hU₃.isRowOf (isRowOf_three7 hrun₃ h₃ hseen₃)).row,
      (hU₃.isRowOf (isRowOf_three6 hrun₃ h₃ hseen₃)).row,
      (hU₃.isRowOf (isRowOf_three5 hrun₃ h₃ hseen₃)).row,
      (hU₃.isRowOf (isRowOf_three4 hrun₃ h₃ hseen₃)).row,
      (hU₃.isRowOf (isRowOf_three3 hrun₃ h₃ hseen₃)).row,
      (hU₃.isRowOf (isRowOf_three2 hrun₃ h₃ hseen₃)).row,
      (hU₃.isRowOf (isRowOf_three1 hrun₃ h₃ hseen₃)).row,
      (hU₃.isRowOf (isRowOf_three0 hrun₃ h₃ hseen₃)).row])
    fun j => by fin_cases j <;> rfl
  have hC₂ := Diagram.IsUpsideDown.isRowChain (D' := hM₂.drawing)
    (isRowChain_two hrun₂ h₂ hseen₂) (R' := ![(hU₂.isRowOf (isRowOf_two4 hrun₂ h₂ hseen₂)).row,
      (hU₂.isRowOf (isRowOf_two3 hrun₂ h₂ hseen₂)).row,
      (hU₂.isRowOf (isRowOf_two2 hrun₂ h₂ hseen₂)).row,
      (hU₂.isRowOf (isRowOf_two1 hrun₂ h₂ hseen₂)).row,
      (hU₂.isRowOf (isRowOf_two0 hrun₂ h₂ hseen₂)).row])
    fun j => by fin_cases j <;> rfl
  exact SurgeryHQFT.threeFour_presentedVal hθ hY hX hL₃ hL₂ hC₃ hC₂
    ((hU₃.row_word (isRowOf_three10 hrun₃ h₃ hseen₃)).trans
      (word_three10 hrun₃ h₃ hseen₃))
    ((hU₃.row_word (isRowOf_three9 hrun₃ h₃ hseen₃)).trans
      (word_three9 hrun₃ h₃ hseen₃))
    ((hU₃.row_word (isRowOf_three8 hrun₃ h₃ hseen₃)).trans
      (word_three8 hrun₃ h₃ hseen₃))
    ((hU₃.row_word (isRowOf_three7 hrun₃ h₃ hseen₃)).trans
      (word_three7 hrun₃ h₃ hseen₃))
    ((hU₃.row_word (isRowOf_three6 hrun₃ h₃ hseen₃)).trans
      (word_three6 hrun₃ h₃ hseen₃))
    ((hU₃.row_word (isRowOf_three5 hrun₃ h₃ hseen₃)).trans
      (word_three5 hrun₃ h₃ hseen₃))
    ((hU₃.row_word (isRowOf_three4 hrun₃ h₃ hseen₃)).trans
      (word_three4 hrun₃ h₃ hseen₃))
    ((hU₃.row_word (isRowOf_three3 hrun₃ h₃ hseen₃)).trans
      (word_three3 hrun₃ h₃ hseen₃))
    ((hU₃.row_word (isRowOf_three2 hrun₃ h₃ hseen₃)).trans
      (word_three2 hrun₃ h₃ hseen₃))
    ((hU₃.row_word (isRowOf_three1 hrun₃ h₃ hseen₃)).trans
      (word_three1 hrun₃ h₃ hseen₃))
    ((hU₃.row_word (isRowOf_three0 hrun₃ h₃ hseen₃)).trans
      (word_three0 hrun₃ h₃ hseen₃))
    (PatternPlan.hasSlabValue_cap_tilt_mirror threeFour_places_mem isCoreTilt_threeFourPlan
        isSteep_threeFourPlan hrun₃ h₃ hreg₃ d₃' hobj₃ (isApart_threeFourPlan true)
        (strictMono_threeLevel (show (9 : Fin 11) < 10 by decide))
        (isRowOf_three9 hrun₃ h₃ hseen₃) (isRowOf_three10 hrun₃ h₃ hseen₃)
        (windows_off_slab 9 (by decide)) (bands_notMem_slab 9 (by decide))
        ((isTurned_threeLeg 1 0).2 rfl) (turn_mem_slab hrun₃ (t := 1) (j := 0) rfl)
        (turn_notMem_other hrun₃ (t₀ := 1) (j₀ := 0) rfl)
        (Lc := [(_, true)])
        (Rc := [(_, false), (_, true)]) _ true (word_three9 hrun₃ h₃ hseen₃)
        (word_three10 hrun₃ h₃ hseen₃)
        fun a b ha hb => by
          obtain rfl : a = 1 := Fin.ext ha
          obtain rfl : b = 2 := Fin.ext hb
          exact Or.inl (join_three rfl))
    (PatternPlan.hasSlabValue_coupon_tilt_mirror threeFour_places_mem isCoreTilt_threeFourPlan
        isSteep_threeFourPlan hrun₃ h₃ hreg₃ d₃' hobj₃ (isApart_threeFourPlan true)
        (strictMono_threeLevel (show (8 : Fin 11) < 9 by decide))
        (isRowOf_three8 hrun₃ h₃ hseen₃) (isRowOf_three9 hrun₃ h₃ hseen₃)
        (windows_off_slab 8 (by decide)) (threeLeg 1 0).1
        (by rw [missed_threeLeg, middleLevel_threeFourPlan, abs_threeRate]
            exact (coupon_mem_slab 1).1)
        (by rw [missed_threeLeg, middleLevel_threeFourPlan, abs_threeRate]
            exact (coupon_mem_slab 1).2)
        (coupon_notMem_other 1) (turn_notMem_slab hrun₃ 8 (by decide)) t₁ hg₁
        ((obj_port_three 1 false 0 rfl).trans (hleg₃ _ _))
        ((obj_port_three 1 false 1 rfl).trans (hleg₃ _ _))
        ((obj_port_three 1 true 0 rfl).trans (hleg₃ _ _))
        ((obj_port_three 1 true 1 rfl).trans (hleg₃ _ _))
        (Lc := [])
        (Rc := [(_, false), (_, false), (_, true)]) (word_three8 hrun₃ h₃ hseen₃)
        (word_three9 hrun₃ h₃ hseen₃)
        fun a ha => by
          rcases ha with ha | ha
          · obtain rfl : a = 0 := Fin.ext ha
            exact ⟨0, branch_port_three 1 true 0 rfl⟩
          · obtain rfl : a = 1 := Fin.ext ha
            exact ⟨1, branch_port_three 1 true 1 rfl⟩)
    (PatternPlan.hasSlabValue_crossing_tilt_mirror threeFour_places_mem isCoreTilt_threeFourPlan
        isSteep_threeFourPlan hrun₃ h₃ hreg₃ d₃' hobj₃ (isApart_threeFourPlan true)
        (strictMono_threeLevel (show (7 : Fin 11) < 8 by decide))
        (isRowOf_three7 hrun₃ h₃ hseen₃) (isRowOf_three8 hrun₃ h₃ hseen₃)
        (bands_notMem_slab 7 (by decide)) (turn_notMem_slab hrun₃ 7 (by decide))
        (middle_slab 7 (by decide) (by decide)) true
        (Lc := [(_, true), (_, true)])
        (Rc := [(_, true)])
        (y := (_, false)) (x := (_, false)) (word_three7 hrun₃ h₃ hseen₃)
        (word_three8 hrun₃ h₃ hseen₃)
        (fun a b hab => congrArg threeBranch (swap_three7 a b hab))
        (pair_three hrun₃ h₃ threeRow7 (by decide) (fun a a' => a.1 = 3 ∧ a'.1 = 2)
          (pair_three7 hrun₃)))
    (PatternPlan.hasSlabValue_cup_tilt_mirror threeFour_places_mem isCoreTilt_threeFourPlan
        isSteep_threeFourPlan hrun₃ h₃ hreg₃ d₃' hobj₃ (isApart_threeFourPlan true)
        (strictMono_threeLevel (show (6 : Fin 11) < 7 by decide))
        (isRowOf_three6 hrun₃ h₃ hseen₃) (isRowOf_three7 hrun₃ h₃ hseen₃)
        (windows_off_slab 6 (by decide)) (bands_notMem_slab 6 (by decide))
        ((isTurned_threeLeg 1 3).2 rfl) (turn_mem_slab hrun₃ (t := 1) (j := 3) rfl)
        (turn_notMem_other hrun₃ (t₀ := 1) (j₀ := 3) rfl)
        (Lc := [(_, true)])
        (Rc := [(_, false), (_, true)]) _ false (word_three6 hrun₃ h₃ hseen₃)
        (word_three7 hrun₃ h₃ hseen₃)
        fun a b ha hb => by
          obtain rfl : a = 1 := Fin.ext ha
          obtain rfl : b = 2 := Fin.ext hb
          exact Or.inl (join_three rfl))
    (PatternPlan.hasSlabValue_crossing_tilt_mirror threeFour_places_mem isCoreTilt_threeFourPlan
        isSteep_threeFourPlan hrun₃ h₃ hreg₃ d₃' hobj₃ (isApart_threeFourPlan true)
        (strictMono_threeLevel (show (5 : Fin 11) < 6 by decide))
        (isRowOf_three5 hrun₃ h₃ hseen₃) (isRowOf_three6 hrun₃ h₃ hseen₃)
        (bands_notMem_slab 5 (by decide)) (turn_notMem_slab hrun₃ 5 (by decide))
        (middle_slab 5 (by decide) (by decide)) true
        (Lc := [(_, true)])
        (Rc := [])
        (y := (_, true)) (x := (_, false)) (word_three5 hrun₃ h₃ hseen₃)
        (word_three6 hrun₃ h₃ hseen₃)
        (fun a b hab => congrArg threeBranch (swap_three5 a b hab))
        (pair_three hrun₃ h₃ threeRow5 (by decide) (fun a a' => a.1 = 2 ∧ a'.1 = 1)
          pair_three5))
    (PatternPlan.hasSlabValue_coupon_tilt_mirror threeFour_places_mem isCoreTilt_threeFourPlan
        isSteep_threeFourPlan hrun₃ h₃ hreg₃ d₃' hobj₃ (isApart_threeFourPlan true)
        (strictMono_threeLevel (show (4 : Fin 11) < 5 by decide))
        (isRowOf_three4 hrun₃ h₃ hseen₃) (isRowOf_three5 hrun₃ h₃ hseen₃)
        (windows_off_slab 4 (by decide)) (threeLeg 2 0).1
        (by rw [missed_threeLeg, middleLevel_threeFourPlan, abs_threeRate]
            exact (coupon_mem_slab 2).1)
        (by rw [missed_threeLeg, middleLevel_threeFourPlan, abs_threeRate]
            exact (coupon_mem_slab 2).2)
        (coupon_notMem_other 2) (turn_notMem_slab hrun₃ 4 (by decide)) t₂ hg₂
        ((obj_port_three 2 false 0 rfl).trans (hleg₃ _ _))
        ((obj_port_three 2 false 1 rfl).trans (hleg₃ _ _))
        ((obj_port_three 2 true 0 rfl).trans (hleg₃ _ _))
        ((obj_port_three 2 true 1 rfl).trans (hleg₃ _ _))
        (Lc := [])
        (Rc := [(_, false)]) (word_three4 hrun₃ h₃ hseen₃)
        (word_three5 hrun₃ h₃ hseen₃)
        fun a ha => by
          rcases ha with ha | ha
          · obtain rfl : a = 0 := Fin.ext ha
            exact ⟨0, branch_port_three 2 true 0 rfl⟩
          · obtain rfl : a = 1 := Fin.ext ha
            exact ⟨1, branch_port_three 2 true 1 rfl⟩)
    (PatternPlan.hasSlabValue_cap_tilt_mirror threeFour_places_mem isCoreTilt_threeFourPlan
        isSteep_threeFourPlan hrun₃ h₃ hreg₃ d₃' hobj₃ (isApart_threeFourPlan true)
        (strictMono_threeLevel (show (3 : Fin 11) < 4 by decide))
        (isRowOf_three3 hrun₃ h₃ hseen₃) (isRowOf_three4 hrun₃ h₃ hseen₃)
        (windows_off_slab 3 (by decide)) (bands_notMem_slab 3 (by decide))
        ((isTurned_threeLeg 0 3).2 rfl) (turn_mem_slab hrun₃ (t := 0) (j := 3) rfl)
        (turn_notMem_other hrun₃ (t₀ := 0) (j₀ := 3) rfl)
        (Lc := [(_, true), (_, true), (_, false)])
        (Rc := []) _ true (word_three3 hrun₃ h₃ hseen₃)
        (word_three4 hrun₃ h₃ hseen₃)
        fun a b ha hb => by
          obtain rfl : a = 3 := Fin.ext ha
          obtain rfl : b = 4 := Fin.ext hb
          exact Or.inl (join_three rfl))
    (PatternPlan.hasSlabValue_crossing_tilt_mirror threeFour_places_mem isCoreTilt_threeFourPlan
        isSteep_threeFourPlan hrun₃ h₃ hreg₃ d₃' hobj₃ (isApart_threeFourPlan true)
        (strictMono_threeLevel (show (2 : Fin 11) < 3 by decide))
        (isRowOf_three2 hrun₃ h₃ hseen₃) (isRowOf_three3 hrun₃ h₃ hseen₃)
        (bands_notMem_slab 2 (by decide)) (turn_notMem_slab hrun₃ 2 (by decide))
        (middle_slab 2 (by decide) (by decide)) true
        (Lc := [(_, true), (_, true)])
        (Rc := [(_, false)])
        (y := (_, true)) (x := (_, false)) (word_three2 hrun₃ h₃ hseen₃)
        (word_three3 hrun₃ h₃ hseen₃)
        (fun a b hab => congrArg threeBranch (swap_three2 a b hab))
        (pair_three hrun₃ h₃ threeRow2 (by decide) (fun a a' => a.1 = 3 ∧ a'.1 = 2)
          (pair_three2 hrun₃)))
    (PatternPlan.hasSlabValue_coupon_tilt_mirror threeFour_places_mem isCoreTilt_threeFourPlan
        isSteep_threeFourPlan hrun₃ h₃ hreg₃ d₃' hobj₃ (isApart_threeFourPlan true)
        (strictMono_threeLevel (show (1 : Fin 11) < 2 by decide))
        (isRowOf_three1 hrun₃ h₃ hseen₃) (isRowOf_three2 hrun₃ h₃ hseen₃)
        (windows_off_slab 1 (by decide)) (threeLeg 0 0).1
        (by rw [missed_threeLeg, middleLevel_threeFourPlan, abs_threeRate]
            exact (coupon_mem_slab 0).1)
        (by rw [missed_threeLeg, middleLevel_threeFourPlan, abs_threeRate]
            exact (coupon_mem_slab 0).2)
        (coupon_notMem_other 0) (turn_notMem_slab hrun₃ 1 (by decide)) t₃ hg₃
        ((obj_port_three 0 false 0 rfl).trans (hleg₃ _ _))
        ((obj_port_three 0 false 1 rfl).trans (hleg₃ _ _))
        ((obj_port_three 0 true 0 rfl).trans (hleg₃ _ _))
        ((obj_port_three 0 true 1 rfl).trans (hleg₃ _ _))
        (Lc := [(_, true)])
        (Rc := [(_, false), (_, false)]) (word_three1 hrun₃ h₃ hseen₃)
        (word_three2 hrun₃ h₃ hseen₃)
        fun a ha => by
          rcases ha with ha | ha
          · obtain rfl : a = 1 := Fin.ext ha
            exact ⟨0, branch_port_three 0 true 0 rfl⟩
          · obtain rfl : a = 2 := Fin.ext ha
            exact ⟨1, branch_port_three 0 true 1 rfl⟩)
    (PatternPlan.hasSlabValue_cup_tilt_mirror threeFour_places_mem isCoreTilt_threeFourPlan
        isSteep_threeFourPlan hrun₃ h₃ hreg₃ d₃' hobj₃ (isApart_threeFourPlan true)
        (strictMono_threeLevel (show (0 : Fin 11) < 1 by decide))
        (isRowOf_three0 hrun₃ h₃ hseen₃) (isRowOf_three1 hrun₃ h₃ hseen₃)
        (windows_off_slab 0 (by decide)) (bands_notMem_slab 0 (by decide))
        ((isTurned_threeLeg 0 0).2 rfl) (turn_mem_slab hrun₃ (t := 0) (j := 0) rfl)
        (turn_notMem_other hrun₃ (t₀ := 0) (j₀ := 0) rfl)
        (Lc := [(_, true), (_, true)])
        (Rc := [(_, false)]) _ false (word_three0 hrun₃ h₃ hseen₃)
        (word_three1 hrun₃ h₃ hseen₃)
        fun a b ha hb => by
          obtain rfl : a = 2 := Fin.ext ha
          obtain rfl : b = 3 := Fin.ext hb
          exact Or.inl (join_three rfl))
    ((hU₂.row_word (isRowOf_two4 hrun₂ h₂ hseen₂)).trans
      (word_two4 hrun₂ h₂ hseen₂ hcol₂))
    ((hU₂.row_word (isRowOf_two3 hrun₂ h₂ hseen₂)).trans
      (word_two3 hrun₂ h₂ hseen₂ hcol₂))
    ((hU₂.row_word (isRowOf_two2 hrun₂ h₂ hseen₂)).trans
      (word_two2 hrun₂ h₂ hseen₂ hcol₂))
    ((hU₂.row_word (isRowOf_two1 hrun₂ h₂ hseen₂)).trans
      (word_two1 hrun₂ h₂ hseen₂ hcol₂))
    ((hU₂.row_word (isRowOf_two0 hrun₂ h₂ hseen₂)).trans
      (word_two0 hrun₂ h₂ hseen₂ hcol₂))
    (PatternPlan.hasSlabValue_cap_tilt_mirror threeFour_places_mem isCoreTilt_threeFourPlan
        isSteep_threeFourPlan hrun₂ h₂ hreg₂ d₂' hobj₂ (isApart_threeFourPlan false)
        (strictMono_twoLevel (show (3 : Fin 5) < 4 by decide))
        (isRowOf_two3 hrun₂ h₂ hseen₂) (isRowOf_two4 hrun₂ h₂ hseen₂)
        (fun w hw => by simp at hw)
        (bands_two (by simp [twoLevel]; norm_num) (by simp [twoLevel]; norm_num))
        (c := (PatternPlan.legAt threeFour_places_mem true (show (4 : Fin 5) ∈ _ by decide) 0))
        (by rw [PatternPlan.missed_legAt]; exact (isTurned_threeFourPlan _ _).2 rfl)
        (by
          obtain ⟨q, ⟨q₀, q₁⟩, ⟨-, e⟩ | ⟨e', -⟩⟩ := turn_two hrun₂
            (PatternPlan.legAt threeFour_places_mem true (show (4 : Fin 5) ∈ _ by decide) 0)
            (by rw [PatternPlan.missed_legAt]; exact (isTurned_threeFourPlan _ _).2 rfl)
          · rw [e]
            simp [twoLevel]
            constructor <;> linarith
          · exact absurd (congrArg Prod.snd e') (by decide))
        (fun c hne hn ⟨z₀, z₁⟩ => by
          obtain ⟨q, ⟨q₀, q₁⟩, ⟨e', -⟩ | ⟨-, e⟩⟩ := turn_two hrun₂ c hn
          · exact hne e'
          · simp [e, twoLevel] at z₀ z₁
            linarith)
        (Lc := [(_, true), (_, false), (_, true)])
        (Rc := []) _ true (word_two3 hrun₂ h₂ hseen₂ hcol₂)
        (word_two4 hrun₂ h₂ hseen₂ hcol₂)
        fun a b ha hb => by
          obtain rfl : a = 3 := Fin.ext ha
          obtain rfl : b = 4 := Fin.ext hb
          exact Or.inl ⟨rfl, rfl⟩)
    (PatternPlan.hasSlabValue_coupon_tilt_mirror threeFour_places_mem isCoreTilt_threeFourPlan
        isSteep_threeFourPlan hrun₂ h₂ hreg₂ d₂' hobj₂ (isApart_threeFourPlan false)
        (strictMono_twoLevel (show (2 : Fin 5) < 3 by decide))
        (isRowOf_two2 hrun₂ h₂ hseen₂) (isRowOf_two3 hrun₂ h₂ hseen₂)
        (fun w hw => by simp at hw)
        (slot (show (4 : Fin 5) ∈ sideSet {3, 4} false by decide))
        (by rw [missed_slot, middleLevel_threeFourPlan, abs_rate_threeFour]
            simp [twoLevel, threeFourMiddle]; norm_num)
        (by rw [missed_slot, middleLevel_threeFourPlan, abs_rate_threeFour]
            simp [twoLevel, threeFourMiddle]; norm_num)
        (fun t ht => by
          have hmem := missed_mem ({3, 4} : Finset (Fin 5)) false t
          have hne : missed ({3, 4} : Finset (Fin 5)) false t ≠ 4 := fun e =>
            ht ((missed {3, 4} false).injective (e.trans (missed_slot _).symm))
          rw [middleLevel_threeFourPlan, abs_rate_threeFour]
          revert hmem hne
          generalize missed ({3, 4} : Finset (Fin 5)) false t = l
          intro hmem hne
          fin_cases l <;> revert hmem hne <;> simp [sideSet, threeFourMiddle, twoLevel]
          all_goals norm_num)
        (fun c hn ⟨z₀, z₁⟩ => by
          obtain ⟨q, ⟨q₀, q₁⟩, ⟨-, e⟩ | ⟨-, e⟩⟩ := turn_two hrun₂ c hn <;>
            simp [e, twoLevel] at z₀ z₁ <;> linarith)
        u₁ hg₄
        ((obj_port_two hcol₂ _ false 0).trans rfl)
        ((obj_port_two hcol₂ _ false 1).trans rfl)
        ((obj_port_two hcol₂ _ true 0).trans rfl)
        ((obj_port_two hcol₂ _ true 1).trans rfl)
        (Lc := [(_, true), (_, false)])
        (Rc := [(_, false)]) (word_two2 hrun₂ h₂ hseen₂ hcol₂)
        (word_two3 hrun₂ h₂ hseen₂ hcol₂)
        fun a ha => by
          rcases ha with ha | ha
          · obtain rfl : a = 2 := Fin.ext ha
            exact ⟨0, congrArg Sum.inl (Prod.ext rfl (by
              show (2 : Fin 4) = if (cellSign true false
                (missed {3, 4} false (slot _)) == true) = true then _ else _
              rw [missed_slot]; rfl))⟩
          · obtain rfl : a = 3 := Fin.ext ha
            exact ⟨1, congrArg Sum.inl (Prod.ext rfl (by
              show (0 : Fin 4) = if (cellSign true false
                (missed {3, 4} false (slot _)) == true) = true then _ else _
              rw [missed_slot]; rfl))⟩)
    (PatternPlan.hasSlabValue_cup_tilt_mirror threeFour_places_mem isCoreTilt_threeFourPlan
        isSteep_threeFourPlan hrun₂ h₂ hreg₂ d₂' hobj₂ (isApart_threeFourPlan false)
        (strictMono_twoLevel (show (1 : Fin 5) < 2 by decide))
        (isRowOf_two1 hrun₂ h₂ hseen₂) (isRowOf_two2 hrun₂ h₂ hseen₂)
        (fun w hw => by simp at hw)
        (bands_two (by simp [twoLevel]; norm_num) (by simp [twoLevel]; norm_num))
        (c := (PatternPlan.legAt threeFour_places_mem true (show (4 : Fin 5) ∈ _ by decide) 1))
        (by rw [PatternPlan.missed_legAt]; exact (isTurned_threeFourPlan _ _).2 rfl)
        (by
          obtain ⟨q, ⟨q₀, q₁⟩, ⟨e', -⟩ | ⟨-, e⟩⟩ := turn_two hrun₂
            (PatternPlan.legAt threeFour_places_mem true (show (4 : Fin 5) ∈ _ by decide) 1)
            (by rw [PatternPlan.missed_legAt]; exact (isTurned_threeFourPlan _ _).2 rfl)
          · exact absurd (congrArg Prod.snd e') (by decide)
          · rw [e]
            simp [twoLevel]
            constructor <;> linarith)
        (fun c hne hn ⟨z₀, z₁⟩ => by
          obtain ⟨q, ⟨q₀, q₁⟩, ⟨-, e⟩ | ⟨e', -⟩⟩ := turn_two hrun₂ c hn
          · simp [e, twoLevel] at z₀ z₁
            linarith
          · exact hne e')
        (Lc := [(_, true)])
        (Rc := [(_, true), (_, false)]) _ true (word_two1 hrun₂ h₂ hseen₂ hcol₂)
        (word_two2 hrun₂ h₂ hseen₂ hcol₂)
        fun a b ha hb => by
          obtain rfl : a = 1 := Fin.ext ha
          obtain rfl : b = 2 := Fin.ext hb
          exact Or.inr ⟨rfl, rfl⟩)
    (PatternPlan.hasSlabValue_coupon_tilt_mirror threeFour_places_mem isCoreTilt_threeFourPlan
        isSteep_threeFourPlan hrun₂ h₂ hreg₂ d₂' hobj₂ (isApart_threeFourPlan false)
        (strictMono_twoLevel (show (0 : Fin 5) < 1 by decide))
        (isRowOf_two0 hrun₂ h₂ hseen₂) (isRowOf_two1 hrun₂ h₂ hseen₂)
        (fun w hw => by simp at hw)
        (slot (show (3 : Fin 5) ∈ sideSet {3, 4} false by decide))
        (by rw [missed_slot, middleLevel_threeFourPlan, abs_rate_threeFour]
            simp [twoLevel, threeFourMiddle]; norm_num)
        (by rw [missed_slot, middleLevel_threeFourPlan, abs_rate_threeFour]
            simp [twoLevel, threeFourMiddle]; norm_num)
        (fun t ht => by
          have hmem := missed_mem ({3, 4} : Finset (Fin 5)) false t
          have hne : missed ({3, 4} : Finset (Fin 5)) false t ≠ 3 := fun e =>
            ht ((missed {3, 4} false).injective (e.trans (missed_slot _).symm))
          rw [middleLevel_threeFourPlan, abs_rate_threeFour]
          revert hmem hne
          generalize missed ({3, 4} : Finset (Fin 5)) false t = l
          intro hmem hne
          fin_cases l <;> revert hmem hne <;> simp [sideSet, threeFourMiddle, twoLevel]
          all_goals norm_num)
        (fun c hn ⟨z₀, z₁⟩ => by
          obtain ⟨q, ⟨q₀, q₁⟩, ⟨-, e⟩ | ⟨-, e⟩⟩ := turn_two hrun₂ c hn <;>
            simp [e, twoLevel] at z₀ z₁ <;> linarith)
        u₂ hg₅
        ((obj_port_two hcol₂ _ false 0).trans rfl)
        ((obj_port_two hcol₂ _ false 1).trans rfl)
        ((obj_port_two hcol₂ _ true 0).trans rfl)
        ((obj_port_two hcol₂ _ true 1).trans rfl)
        (Lc := [])
        (Rc := [(_, false)]) (word_two0 hrun₂ h₂ hseen₂ hcol₂)
        (word_two1 hrun₂ h₂ hseen₂ hcol₂)
        fun a ha => by
          rcases ha with ha | ha
          · obtain rfl : a = 0 := Fin.ext ha
            exact ⟨0, congrArg Sum.inl (Prod.ext rfl (by
              show (1 : Fin 4) = if (cellSign true false
                (missed {3, 4} false (slot _)) == true) = true then _ else _
              rw [missed_slot]; rfl))⟩
          · obtain rfl : a = 1 := Fin.ext ha
            exact ⟨1, congrArg Sum.inl (Prod.ext rfl (by
              show (3 : Fin 4) = if (cellSign true false
                (missed {3, 4} false (slot _)) == true) = true then _ else _
              rw [missed_slot]; rfl))⟩)
    hrel

end Values

variable {k : Type v} [Field k] {G : Type w'} [Group G] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] (S : BraidedGCrossed k G C)
  (c : ∀ g, (S.grading.component g).FullSubcategory) (g : Fin 5 → Fin 5 → G)
  (hg : ∀ a b d, a < b → b < d → g a d = g a b * g b d)

set_option maxHeartbeats 1000000 in
/-- **The ball of the pattern `{3, 4}` with the mirrored sign.** -/
theorem hasMoveBall_threeFour_opposite (hS : S.IsGModular) :
    letI := GModular.neutralBraided S
    letI := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    HasMoveBall k c (NeutralBraiding.ofCrossed S) (fun h => h)
      (GModular.isModular_neutral hS) false {3, 4} g hg := by
  let _ := GModular.neutralBraided S
  let _ := S.grading.componentRigid
  let _ := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  have hreg := isInnerRegular_threeFour
  have hreg' := isInnerRegular_mirror_squeezedCells (σ := true) threeFourPlan.isTilt_tiltMap
    threeFour_places_mem fun i _ hl w => det3_reslot_threeFour i hl w
  have hdrawn := PatternPlan.isDrawnBy_labelled c (NeutralBraiding.ofCrossed S) (fun h => h) g hg
    isDrawable_threeFourPlan threeFour_places_mem isOrdered_threeFourPlan isClear_threeFourPlan hreg
  refine PatternPlan.hasMoveBall_plan_mirror_of_presentedVal S c g hg hS (σ := true) (by decide)
    isDrawable_threeFourPlan threeFour_places_mem isOrdered_threeFourPlan isClear_threeFourPlan
    hreg hreg' ?_
  refine presentedVal_threeFourPlan_mirror (k := k) _
    (PatternPlan.isRunning_cuts _ isDrawable_threeFourPlan) (hdrawn true)
    (PatternPlan.seen_cuts _ isDrawable_threeFourPlan) (hreg' true) _ (fun _ => rfl)
    (fun x => (FiveCells.obj_of_missed g hg c (NeutralBraiding.ofCrossed S) (fun h => h)
      _ true true rfl x.2).trans (cellColour_eq_table S c g hg _ _))
    (PatternPlan.isRunning_cuts _ isDrawable_threeFourPlan) (hdrawn false)
    (PatternPlan.seen_cuts _ isDrawable_threeFourPlan) (hreg' false) _ (fun _ => rfl)
    (fun x => (FiveCells.obj_of_missed g hg c (NeutralBraiding.ofCrossed S) (fun h => h)
      _ true false rfl x.2).trans (cellColour_eq_table S c g hg _ _))
    _ _ (t₁ := posCoupon S c g hg 0 2 3 4) (t₂ := negCoupon S c g hg 0 1 3 4)
    (t₃ := negCoupon S c g hg 1 2 3 4) (u₁ := posCoupon S c g hg 0 1 2 3)
    (u₂ := negCoupon S c g hg 0 1 2 4)
    ?_ ?_ ?_ ?_ ?_ (SurgeryHQFT.threeFour_coupons S c g hg hS)
  all_goals
    refine ((FiveCells.coupon_of_missed g hg c (NeutralBraiding.ofCrossed S) (fun h => h)
      _ false _ (by first | exact missed_threeLeg _ _ | exact missed_slot _)).trans ?_).symm
    first
      | exact cellCoupon_true S c g hg _
      | exact cellCoupon_false S c g hg _

end DefectTQFT.MoveBall

end
