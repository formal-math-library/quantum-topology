/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.CellTables
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.OneFour
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.PlanBall
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.PlanEndData

/-!
# The ball of the pattern `{1, 4}`

The column of the plan of `{1, 4}` draws its two sides with values that differ by the dimension of
the colour of the edge `14`, so the pattern has its ball.

## Main results

* `DefectTQFT.MoveBall.hasMoveBall_oneFour`: the ball.
-/

open CategoryTheory MonoidalCategory TensorCat RibbonGraphB

universe w' v

noncomputable section

namespace DefectTQFT.MoveBall

open SurgeryHQFT (placeColour posCoupon negCoupon HasMoveBall)

variable {k : Type v} [Field k] {G : Type w'} [Group G] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] (S : BraidedGCrossed k G C)
  (c : ∀ g, (S.grading.component g).FullSubcategory) (g : Fin 5 → Fin 5 → G)
  (hg : ∀ a b d, a < b → b < d → g a d = g a b * g b d)

/-- The systems of the plan of `{1, 4}` are regular inside. -/
theorem isInnerRegular_oneFour (i : Bool) : (oneFourCells.system false i).IsInnerRegular :=
  isInnerRegular_squeezedCells _ _ false (fun i _ hl w => det3_reslot_oneFour i hl w) i

/-- **The ball of the pattern `{1, 4}`.** -/
theorem hasMoveBall_oneFour (hS : S.IsGModular) :
    letI := GModular.neutralBraided S
    letI := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    HasMoveBall k c (NeutralBraiding.ofCrossed S) (fun h => h)
      (GModular.isModular_neutral hS) false {1, 4} g hg := by
  let _ := GModular.neutralBraided S
  let _ := S.grading.componentRigid
  let _ := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  refine PatternPlan.hasMoveBall_plan_of_presentedVal S c g hg hS (by decide)
    isDrawable_oneFourPlan oneFour_places_mem isOrdered_oneFourPlan isClear_oneFourPlan
    isInnerRegular_oneFour ?_
  refine presentedVal_oneFourPlan (k := k) _ _
    (fun top => ⟨isEndTurned_oneFourPlan.port_injective top, isEndTurned_oneFourPlan.ratio_ne top,
      isEndTurned_oneFourPlan.root_eq top⟩) _ _
    (fun x => (FiveCells.obj_of_missed g hg c (NeutralBraiding.ofCrossed S) (fun h => h)
      oneFourCells false false rfl x.2).trans (cellColour_eq_table S c g hg _ _))
    (fun x => (FiveCells.obj_of_missed g hg c (NeutralBraiding.ofCrossed S) (fun h => h)
      oneFourCells false true rfl x.2).trans (cellColour_eq_table S c g hg _ _))
    (u₁ := posCoupon S c g hg 0 1 2 3) (u₂ := negCoupon S c g hg 0 2 3 4)
    (t₁ := negCoupon S c g hg 0 1 3 4) (t₂ := negCoupon S c g hg 1 2 3 4)
    (t₃ := posCoupon S c g hg 0 1 2 4)
    (fun hk => ?_) (fun hk => ?_) (fun hk => ?_) (fun hk => ?_) (fun hk => ?_)
    (SurgeryHQFT.oneFour_coupons S c g hg hS)
  all_goals
    refine ((FiveCells.coupon_of_missed g hg c (NeutralBraiding.ofCrossed S) (fun h => h)
      oneFourCells false _ (missed_slot hk)).trans ?_).symm
    first
      | exact cellCoupon_true S c g hg _
      | exact cellCoupon_false S c g hg _

end DefectTQFT.MoveBall

end
