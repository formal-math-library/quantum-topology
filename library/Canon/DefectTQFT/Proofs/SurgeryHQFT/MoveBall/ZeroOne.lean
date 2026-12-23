/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.CellTables
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.ChainsTurned
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.Coupons
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.PlanBall
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.ZeroOnePair
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.ZeroOneThreeCrossings

/-!
# The ball of the pattern `{0, 1}`

The drawings of the two sides of the plan of `{0, 1}` have the slabs of the identity of the
coupons, so the pattern has its ball.

## Main results

* `DefectTQFT.MoveBall.hasMoveBall_zeroOne`: the ball.
-/

open Set CategoryTheory MonoidalCategory RibbonGraphB TensorCat

universe w' v

noncomputable section

namespace DefectTQFT.MoveBall

open SurgeryHQFT (HasMoveBall placeColour posCoupon negCoupon)
open PatternPlan (legAt missed_legAt)

variable {k : Type v} [Field k] {G : Type w'} [Group G] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] (S : BraidedGCrossed k G C)
  (c : ∀ g, (S.grading.component g).FullSubcategory) (g : Fin 5 → Fin 5 → G)
  (hg : ∀ a b d, a < b → b < d → g a d = g a b * g b d)

set_option maxHeartbeats 2000000 in
/-- **The ball of the pattern `{0, 1}`.** -/
theorem hasMoveBall_zeroOne (hS : S.IsGModular) :
    letI := GModular.neutralBraided S
    letI := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    HasMoveBall k c (NeutralBraiding.ofCrossed S) (fun h => h) (GModular.isModular_neutral hS)
      true {0, 1} g hg := by
  let _ := GModular.neutralBraided S
  let _ := S.grading.componentRigid
  let _ := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  have hreg := fun i => isInnerRegular_squeezedCells zeroOnePlan.isTilt_tiltMap zeroOne_places_mem
    true (fun i _ hl w => det3_reslot_zeroOne i hl w) i
  refine PatternPlan.hasMoveBall_plan_of_presentedVal S c g hg hS (σ := true) (by decide)
    isDrawable_zeroOnePlan zeroOne_places_mem isOrdered_zeroOnePlan isClear_zeroOnePlan hreg ?_
  let N := NeutralBraiding.ofCrossed S
  let F := squeezedCells zeroOnePlan.isTilt_tiltMap zeroOne_places_mem
  have h := fun i => PatternPlan.isDrawnBy_labelled c N (fun h => h) g hg isDrawable_zeroOnePlan
    zeroOne_places_mem isOrdered_zeroOnePlan isClear_zeroOnePlan hreg i
  have hcol : ∀ i a, ((F.labelling true g hg i).data c N (fun h => h)).obj a = _ :=
    fun i a => (FiveCells.obj_of_missed g hg c N (fun h => h) _ true i rfl a.2).trans
      (cellColour_eq_table S c g hg (missed {0, 1} i a.1) a.2)
  have hgc : ∀ i l p (hl : l ∈ sideSet ({0, 1} : Finset (Fin 5)) i), cellSign true i l = p →
      Arrow.mk (((F.labelling true g hg i).data c N (fun h => h)).coupon
          (legAt zeroOne_places_mem true hl 0).1) =
        cellCoupon g hg c N (fun h => h) l p := fun i l p hl e =>
    (FiveCells.coupon_of_missed g hg c N (fun h => h) F true i
      (missed_legAt zeroOne_places_mem true hl 0)).trans (by rw [e])
  have hobj : ∀ i l (hl : l ∈ sideSet ({0, 1} : Finset (Fin 5)) i) j,
      ((F.labelling true g hg i).data c N (fun h => h)).obj
        ((legAt zeroOne_places_mem true hl 0).1, j) = _ := fun i l hl j =>
    (FiveCells.obj_of_missed g hg c N (fun h => h) F true i
      (missed_legAt zeroOne_places_mem true hl 0) j).trans (cellColour_eq_table S c g hg l j)
  have w := word_zeroOnePair (h false) (hcol false)
  have w' := word_zeroOneThree (h true) (hcol true)
  refine SurgeryHQFT.zeroOne_presentedVal_opposite (GModular.isModular_neutral hS).1.2 _ _
    (A := placeColour S c g hg 0 3 4) (B := placeColour S c g hg 0 2 3)
    (E := placeColour S c g hg 0 2 4) (F := placeColour S c g hg 0 1 3)
    (G := placeColour S c g hg 0 1 4) (Q := placeColour S c g hg 1 2 3)
    (S := placeColour S c g hg 1 3 4) (T := placeColour S c g hg 1 2 4)
    (V := placeColour S c g hg 2 3 4) (Z := placeColour S c g hg 0 1 2)
    (isLevelled_zeroOneThree (h true)) (isLevelled_zeroOnePair (h false))
    (isRowChain_zeroOneThree (h true)) (isRowChain_zeroOnePair (h false))
    (t₁ := negCoupon S c g hg 0 1 2 4) (t₂ := posCoupon S c g hg 0 1 3 4)
    (t₃ := posCoupon S c g hg 0 1 2 3) (u₁ := negCoupon S c g hg 1 2 3 4)
    (u₂ := posCoupon S c g hg 0 2 3 4)
    (w' 0) (w' 1) (w' 2) (w' 3) (w' 4) (w' 5) (w' 6) (w' 7) (w' 8) (w' 9) (w' 10)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (w 0) (w 1) (w 2) (w 3) (w 4) ?_ ?_ ?_ ?_
    (SurgeryHQFT.zeroOne_coupons_opposite S c g hg hS)
  · exact hasSlabValue_zeroOneThree1 (h true) (windows_off_zeroOneSlab 0 (by decide)) _ _
  · exact hasSlabValue_zeroOneThree2 (h true) (windows_off_zeroOneSlab 1 (by decide)) _
      ((hgc true 3 false _ (by decide)).trans (cellCoupon_false S c g hg 3)).symm
      (hobj true 3 _ 1) (hobj true 3 _ 3) (hobj true 3 _ 2) (hobj true 3 _ 0) _ _
  · exact hasSlabValue_zeroOneThree3 (h true) _ _
  · exact hasSlabValue_zeroOneThree4 (h true) (windows_off_zeroOneSlab 3 (by decide)) _ _
  · exact hasSlabValue_zeroOneThree5 (h true) _ _
  · exact hasSlabValue_zeroOneThree6 (h true) (windows_off_zeroOneSlab 5 (by decide)) _
      ((hgc true 2 true _ (by decide)).trans (cellCoupon_true S c g hg 2)).symm
      (hobj true 2 _ 2) (hobj true 2 _ 0) (hobj true 2 _ 1) (hobj true 2 _ 3) _ _
  · exact hasSlabValue_zeroOneThree7 (h true) (windows_off_zeroOneSlab 6 (by decide)) _ _
  · exact hasSlabValue_zeroOneThree8 (h true) _ _
  · exact hasSlabValue_zeroOneThree9 (h true) (windows_off_zeroOneSlab 8 (by decide)) _
      ((hgc true 4 true _ (by decide)).trans (cellCoupon_true S c g hg 4)).symm
      (hobj true 4 _ 2) (hobj true 4 _ 0) (hobj true 4 _ 1) (hobj true 4 _ 3) _ _
  · exact hasSlabValue_zeroOneThree10 (h true) (windows_off_zeroOneSlab 9 (by decide)) _ _
  · exact hasSlabValue_zeroOnePair_cup (h false) _ _ _
  · exact hasSlabValue_zeroOnePair_lower (h false) _ _
      ((hgc false 0 false _ (by decide)).trans (cellCoupon_false S c g hg 0)).symm
      (hobj false 0 _ 1) (hobj false 0 _ 3) (hobj false 0 _ 2) (hobj false 0 _ 0) _ _
  · exact hasSlabValue_zeroOnePair_cap (h false) _ _ _
  · exact hasSlabValue_zeroOnePair_upper (h false) _ _
      ((hgc false 1 true _ (by decide)).trans (cellCoupon_true S c g hg 1)).symm
      (hobj false 1 _ 2) (hobj false 1 _ 0) (hobj false 1 _ 1) (hobj false 1 _ 3) _ _

end DefectTQFT.MoveBall

end
