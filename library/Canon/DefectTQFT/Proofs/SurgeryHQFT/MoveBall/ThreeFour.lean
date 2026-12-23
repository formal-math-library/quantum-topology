/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.CellTables
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.ChainsTurned
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.PatternSigns
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.PlanBall
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.ThreeFourThree
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.ThreeFourTwo

/-!
# The ball of the pattern `{3, 4}`

The slabs of the two drawings of the plan of `{3, 4}` hold the five coupons, three crossings and
the turns of six legs, so an identity of their composites passes to the values of the drawings.
With the colours and coupons of a labelling by degrees on the five places this is the identity of
the move `{3, 4}` with the signs changed, and the pattern has its ball for the sign of the plan.

## Main results

* `DefectTQFT.MoveBall.presentedVal_threeFourPlan`: the values.
* `DefectTQFT.MoveBall.hasMoveBall_threeFour`: the ball.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat RibbonGraphB Autonomous
open CategoryTheory.PivotalCategoryB (leftDualPairing)
open DefectTQFT.MoveBall (Bands EndTurns)
open TangleB.RibbonCat (signedObj)

universe w' w v u

noncomputable section

namespace DefectTQFT.MoveBall

open DualModel (leg)
open PatternPlan (IsRunning)

/-- **The cells of `{3, 4}` are regular inside.** -/
theorem isInnerRegular_threeFour (i : Bool) :
    ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).system true
      i).IsInnerRegular :=
  isInnerRegular_squeezedCells _ _ true (fun i _ hl w => det3_reslot_threeFour i hl w) i

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [BraidedCategory C]
  [PivotalCategoryB C] {hθ : TensorCat.IsRibbon
    (pivotalTwist C PivotalCategoryB.pivotalIso PivotalCategoryB.pivotalIso_naturality)}
  {X Y : Boundary C}

/-- **The values of the drawings of `{3, 4}`**, from an identity of the composites of five
coupons, turns and braidings. -/
theorem presentedVal_threeFourPlan (hX : X.IsCentred) (hY : Y.IsCentred) {E : EndTurns}
    {cut : Fin ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).system true
      false).card × Fin 4 → ℝ}
    {cut' : Fin ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).system true
      true).card × Fin 4 → ℝ}
    {d : ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).system true
      false).DualData C}
    {d' : ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).system true
      true).DualData C}
    (hrun : IsRunning threeFour_places_mem true false cut)
    (hrun' : IsRunning threeFour_places_mem true true cut')
    (h : ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).system true
      false).IsDrawnBy ((PatternPlan.bands isTurning_threeFourPlan).shape.turnedRead E) cut d X Y)
    (h' : ((squeezedCells threeFourPlan.isTilt_tiltMap threeFour_places_mem).system true
      true).IsDrawnBy ((PatternPlan.bands isTurning_threeFourPlan).shape.turnedRead E) cut' d' X Y)
    (hseen : ∀ c, ∀ x ∈ ((squeezedCells threeFourPlan.isTilt_tiltMap
        threeFour_places_mem).system true false).legTimes cut c,
      ((PatternPlan.bands isTurning_threeFourPlan).shape.turnedRead E
          (threeFourPlan.cellSpace (missed {3, 4} false c.1) (leg c.2 x))).2.1 =
        (PatternPlan.bands isTurning_threeFourPlan).shape.sidePlace
          (threeFourPlan.cellSpace (missed {3, 4} false c.1) (leg c.2 x)))
    (hseen' : ∀ c, ∀ x ∈ ((squeezedCells threeFourPlan.isTilt_tiltMap
        threeFour_places_mem).system true true).legTimes cut' c,
      ((PatternPlan.bands isTurning_threeFourPlan).shape.turnedRead E
          (threeFourPlan.cellSpace (missed {3, 4} true c.1) (leg c.2 x))).2.1 =
        (PatternPlan.bands isTurning_threeFourPlan).shape.sidePlace
          (threeFourPlan.cellSpace (missed {3, 4} true c.1) (leg c.2 x)))
    {a b e f g q s t v z : C}
    (hcol : ∀ c, d.obj c = triangleColours a b e f g q s t v z (missed {3, 4} false c.1) c.2)
    (hcol' : ∀ c, d'.obj c = triangleColours a b e f g q s t v z (missed {3, 4} true c.1) c.2)
    {t₁ : t ⊗ v ⟶ s ⊗ q} {t₂ : g ⊗ s ⟶ a ⊗ f} {t₃ : a ⊗ b ⟶ e ⊗ v}
    {u₁ : g ⊗ t ⟶ e ⊗ z} {u₂ : b ⊗ z ⟶ f ⊗ q}
    (hu₁ : ∀ hk : (3 : Fin 5) ∈ sideSet ({3, 4} : Finset (Fin 5)) false,
      Arrow.mk u₁ = Arrow.mk (d.coupon (slot hk)))
    (hu₂ : ∀ hk : (4 : Fin 5) ∈ sideSet ({3, 4} : Finset (Fin 5)) false,
      Arrow.mk u₂ = Arrow.mk (d.coupon (slot hk)))
    (ht₁ : ∀ hk : (0 : Fin 5) ∈ sideSet ({3, 4} : Finset (Fin 5)) true,
      Arrow.mk t₁ = Arrow.mk (d'.coupon (slot hk)))
    (ht₂ : ∀ hk : (2 : Fin 5) ∈ sideSet ({3, 4} : Finset (Fin 5)) true,
      Arrow.mk t₂ = Arrow.mk (d'.coupon (slot hk)))
    (ht₃ : ∀ hk : (1 : Fin 5) ∈ sideSet ({3, 4} : Finset (Fin 5)) true,
      Arrow.mk t₃ = Arrow.mk (d'.coupon (slot hk)))
    {δ : k}
    (hrel : (𝟙 (g ⊗ (t ⊗ (qᘁ : C))) ⊗≫
        ((g ⊗ t) ⊗ (qᘁ : C)) ◁ η_ v (vᘁ : C) ⊗≫
        (g ⊗ t) ◁ (β_ (qᘁ : C) v).hom ▷ (vᘁ : C) ⊗≫
        g ◁ t₁ ▷ ((qᘁ : C) ⊗ (vᘁ : C)) ⊗≫
        (g ⊗ s) ◁ @ExactPairing.evaluation C _ _ (qᘁ : C) q
            (leftDualPairing q) ▷ (vᘁ : C) ⊗≫
        t₂ ▷ (vᘁ : C) ⊗≫
        a ◁ (β_ f (vᘁ : C)).hom ⊗≫
        (a ⊗ (vᘁ : C)) ◁ η_ b (bᘁ : C) ▷ f ⊗≫
        a ◁ (β_ b (vᘁ : C)).inv ▷ ((bᘁ : C) ⊗ f) ⊗≫
        t₃ ▷ ((vᘁ : C) ⊗ ((bᘁ : C) ⊗ f)) ⊗≫
        e ◁ @ExactPairing.evaluation C _ _ (vᘁ : C) v
            (leftDualPairing v) ▷ ((bᘁ : C) ⊗ f) ⊗≫
        𝟙 (e ⊗ ((bᘁ : C) ⊗ f))) =
      δ • (𝟙 (g ⊗ (t ⊗ (qᘁ : C))) ⊗≫
        u₁ ▷ (qᘁ : C) ⊗≫
        e ◁ @ExactPairing.coevaluation C _ _ (bᘁ : C) b
            (leftDualPairing b) ▷ (z ⊗ (qᘁ : C)) ⊗≫
        (e ⊗ (bᘁ : C)) ◁ u₂ ▷ (qᘁ : C) ⊗≫
        (e ⊗ ((bᘁ : C) ⊗ f)) ◁ @ExactPairing.evaluation C _ _ (qᘁ : C) q
            (leftDualPairing q) ⊗≫
        𝟙 (e ⊗ ((bᘁ : C) ⊗ f)))) :
    h'.drawing.presentedVal hθ hX hY = δ • h.drawing.presentedVal hθ hX hY := by
  have hleg : ∀ x j, d'.obj (threeLeg x j) =
      triangleColours a b e f g q s t v z (threeCell x) j := fun x j => by
    rw [hcol', missed_threeLeg]
    rfl
  obtain rfl : d'.obj (threeLeg 0 0) = v := hleg 0 0
  obtain rfl : d'.obj (threeLeg 0 1) = s := hleg 0 1
  obtain rfl : d'.obj (threeLeg 0 2) = t := hleg 0 2
  obtain rfl : d'.obj (threeLeg 0 3) = q := hleg 0 3
  obtain rfl : d'.obj (threeLeg 1 1) = a := hleg 1 1
  obtain rfl : d'.obj (threeLeg 1 2) = e := hleg 1 2
  obtain rfl : d'.obj (threeLeg 1 3) = b := hleg 1 3
  obtain rfl : d'.obj (threeLeg 2 2) = g := hleg 2 2
  obtain rfl : d'.obj (threeLeg 2 3) = f := hleg 2 3
  exact SurgeryHQFT.threeFour_presentedVal_opposite hθ hX hY
    (isLevelled_three hrun' h' hseen') (isLevelled_two hrun h hseen)
    (isRowChain_three hrun' h' hseen') (isRowChain_two hrun h hseen)
    (word_three0 hrun' h' hseen') (word_three1 hrun' h' hseen') (word_three2 hrun' h' hseen')
    (word_three3 hrun' h' hseen') (word_three4 hrun' h' hseen') (word_three5 hrun' h' hseen')
    (word_three6 hrun' h' hseen') (word_three7 hrun' h' hseen') (word_three8 hrun' h' hseen')
    (word_three9 hrun' h' hseen') (word_three10 hrun' h' hseen')
    (hasSlabValue_three1 hrun' h' hseen') (hasSlabValue_three2 hrun' h' hseen' (ht₁ _))
    (hasSlabValue_three3 hrun' h' hseen') (hasSlabValue_three4 hrun' h' hseen')
    (hasSlabValue_three5 hrun' h' hseen' (ht₂ _)) (hasSlabValue_three6 hrun' h' hseen')
    (hasSlabValue_three7 hrun' h' hseen') (hasSlabValue_three8 hrun' h' hseen')
    (hasSlabValue_three9 hrun' h' hseen' (ht₃ _)) (hasSlabValue_three10 hrun' h' hseen')
    (word_two0 hrun h hseen hcol) (word_two1 hrun h hseen hcol) (word_two2 hrun h hseen hcol)
    (word_two3 hrun h hseen hcol) (word_two4 hrun h hseen hcol)
    (hasSlabValue_two1 hrun h hseen hcol (hu₁ _)) (hasSlabValue_two2 hrun h hseen hcol rfl)
    (hasSlabValue_two3 hrun h hseen hcol (hu₂ _)) (hasSlabValue_two4 hrun h hseen hcol) hrel

end DefectTQFT.MoveBall

namespace DefectTQFT.MoveBall

open SurgeryHQFT (HasMoveBall placeColour posCoupon negCoupon)

variable {k : Type v} [Field k] {G : Type w'} [Group G] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] (S : BraidedGCrossed k G C)
  (c : ∀ g, (S.grading.component g).FullSubcategory) (g : Fin 5 → Fin 5 → G)
  (hg : ∀ a b d, a < b → b < d → g a d = g a b * g b d) (hS : S.IsGModular)

/-- **The ball of the pattern `{3, 4}`** for the sign of its plan. -/
theorem hasMoveBall_threeFour :
    letI := GModular.neutralBraided S
    letI := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    HasMoveBall k c (NeutralBraiding.ofCrossed S) (fun h => h)
      (GModular.isModular_neutral hS) true {3, 4} g hg := by
  let _ := GModular.neutralBraided S
  let _ := S.grading.componentRigid
  let _ := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  have hd := isDrawable_threeFourPlan
  have hcol : ∀ i x, (((squeezedCells threeFourPlan.isTilt_tiltMap
      threeFour_places_mem).labelling true g hg i).data c (NeutralBraiding.ofCrossed S)
        fun h => h).obj x =
      triangleColours (placeColour S c g hg 0 3 4) (placeColour S c g hg 0 2 3)
        (placeColour S c g hg 0 2 4) (placeColour S c g hg 0 1 3) (placeColour S c g hg 0 1 4)
        (placeColour S c g hg 1 2 3) (placeColour S c g hg 1 3 4) (placeColour S c g hg 1 2 4)
        (placeColour S c g hg 2 3 4) (placeColour S c g hg 0 1 2) (missed {3, 4} i x.1) x.2 :=
    fun i x => cellColour_eq_table S c g hg _ _
  have hcoupon : ∀ {i : Bool} {l : Fin 5} (hk : l ∈ sideSet ({3, 4} : Finset (Fin 5)) i),
      cellCoupon g hg c (NeutralBraiding.ofCrossed S) (fun h => h) l (cellSign true i l) =
        Arrow.mk ((((squeezedCells threeFourPlan.isTilt_tiltMap
          threeFour_places_mem).labelling true g hg i).data c (NeutralBraiding.ofCrossed S)
            fun h => h).coupon (slot hk)) := fun hk =>
    (FiveCells.coupon_of_missed g hg c _ _ _ true _ (missed_slot hk)).symm
  refine PatternPlan.hasMoveBall_plan_of_presentedVal S c g hg hS (show (3 : Fin 5) < 4 by decide)
    hd threeFour_places_mem isOrdered_threeFourPlan isClear_threeFourPlan
    isInnerRegular_threeFour ?_
  exact presentedVal_threeFourPlan (t₁ := posCoupon S c g hg 1 2 3 4)
    (t₂ := posCoupon S c g hg 0 1 3 4) (t₃ := negCoupon S c g hg 0 2 3 4)
    (u₁ := posCoupon S c g hg 0 1 2 4) (u₂ := negCoupon S c g hg 0 1 2 3) _ _
    (PatternPlan.isRunning_cuts threeFour_places_mem hd)
    (PatternPlan.isRunning_cuts threeFour_places_mem hd) _ _
    (PatternPlan.seen_cuts threeFour_places_mem hd) (PatternPlan.seen_cuts threeFour_places_mem hd)
    (hcol false) (hcol true) (fun hk => hcoupon hk) (fun hk => hcoupon hk) (fun hk => hcoupon hk)
    (fun hk => hcoupon hk) (fun hk => hcoupon hk)
    (SurgeryHQFT.threeFour_coupons_opposite S c g hg hS)

end DefectTQFT.MoveBall

end
