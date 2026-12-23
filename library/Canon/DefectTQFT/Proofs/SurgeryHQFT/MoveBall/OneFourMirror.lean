/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.CellTables
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.MirrorPlanSlabs
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.OneFour
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.OneFourBall
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.PlanBallMirror
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.PlanEndData

/-!
# The ball of the pattern `{1, 4}` in the opposite sign

The drawings of `{1, 4}` upside down have the rows of the drawn sign in the opposite order, so
their slabs are the coupons of the opposite cells and the inverse crossings, and the identity of
the coupons in the opposite sign gives the ball.

## Main results

* `DefectTQFT.MoveBall.hasSlabValue_oneFour_coupon_mirror`: a slab with a coupon upside down.
* `DefectTQFT.MoveBall.hasSlabValue_oneFour_crossing_mirror`: a slab with a crossing upside down.
* `DefectTQFT.MoveBall.hasMoveBall_oneFour_opposite`: the ball.
-/

open Set CategoryTheory MonoidalCategory TensorCat Autonomous RibbonGraphB
open TangleB.RibbonCat (signedObj)

universe w' v u

noncomputable section

namespace DefectTQFT.MoveBall

open DefectTQFT.SurgeryHQFT (couponSlab crossSlab)
open SurgeryHQFT (HasMoveBall placeColour posCoupon negCoupon)

/-! ### Slabs -/

section Slabs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hθ : TensorCat.IsRibbon θ} {W : Finset (ℝ × ℝ)} {L : Set ℝ} {X Y : Boundary C}
  {E : EndTurns} {i : Bool} {cut : Fin (oneFourCells.system false i).card × Fin 4 → ℝ}
  {d : (oneFourCells.system false i).DualData C}
  (hp : (oneFourCells.system false i).IsPlumbed (PatternPlan.bands isTurning_oneFourPlan) E cut
    (fun t => bandPos.symm (oneFourPlan.places.symm (missed {1, 4} i t)))
    (fun c => oneFourPlan.faceSpot (missed {1, 4} i c.1) c.2))
  (h : (oneFourCells.system false i).IsDrawnBy
    ((PatternPlan.bands isTurning_oneFourPlan).shape.turnedRead E) cut d X Y)
  (hr : (oneFourCells.system false i).IsRising
    ((PatternPlan.bands isTurning_oneFourPlan).shape.turnedRead E) cut)
  (hreg : (oneFourCells.mirror.system (!false) i).IsInnerRegular)
  (d' : (oneFourCells.mirror.system (!false) i).DualData C) (hobj : ∀ a, d'.obj a = d.obj a)
  {col : Fin 5 → Fin 4 → C}

include hp in
/-- **A slab with a coupon upside down**, by the names of the legs above it. -/
theorem hasSlabValue_oneFour_coupon_mirror {z z' : ℝ} {keys keys' : Fin 3 → Fin 5 × Fin 4}
    {hk : ∀ a, (keys a).1 ∈ sideSet ({1, 4} : Finset (Fin 5)) i}
    {hk' : ∀ a, (keys' a).1 ∈ sideSet ({1, 4} : Finset (Fin 5)) i}
    (hP : h.drawing.IsRowOf (columnLevel z) (h.risingBranch hr ∘ oneFourLegs i keys hk))
    (hQ : h.drawing.IsRowOf (columnLevel z') (h.risingBranch hr ∘ oneFourLegs i keys' hk'))
    (hcol : ∀ c, d.obj c = col (missed {1, 4} i c.1) c.2)
    (k : Fin 5) (hks : k ∈ sideSet ({1, 4} : Finset (Fin 5)) i)
    (hband : z ≤ middleLevel k - 1 / 50 ∧ middleLevel k + 1 / 50 ≤ z' ∧
      ∀ k' ∈ sideSet ({1, 4} : Finset (Fin 5)) i, k' ≠ k →
        middleLevel k' + 1 / 50 ≤ z ∨ z' ≤ middleLevel k' - 1 / 50)
    (hW : ∀ w ∈ W, w.2 < columnLevel z ∨ columnLevel z' < w.1)
    (p : Bool) (hsign : cellSign false i k = p)
    {Lc Rc : List (C × Bool)} {a₀ a₁ b₀ b₁ : C} (g : b₀ ⊗ b₁ ⟶ a₀ ⊗ a₁)
    (hg : Arrow.mk g = Arrow.mk (d'.coupon (slot hks)))
    (ha₀ : col k (if p then 2 else 1) = a₀) (ha₁ : col k (if p then 0 else 3) = a₁)
    (hb₀ : col k (if p then 1 else 2) = b₀) (hb₁ : col k (if p then 3 else 0) = b₁)
    {word word' : List (C × Bool)} (hwp : hP.row.word = word) (hwq : hQ.row.word = word')
    (ew : word = Lc ++ ([(a₀, true), (a₁, true)] ++ Rc))
    (ew' : word' = Lc ++ ([(b₀, true), (b₁, true)] ++ Rc))
    (hend : ∀ a : Fin 3, a.1 = Lc.length ∨ a.1 = Lc.length + 1 → ∃ n : Fin 2,
      let j : Fin 4 := if p then ![1, 3] n else ![2, 0] n
      keys' a = (k, j) ∨ ((keys' a).1 = k.succAbove j ∧
        (keys' a).2 = TetraSystem.place (keys' a).1 k ∧ oneFourEnd k j ∈ Icc z z')) :
    Diagram.HasSlabValue hθ (oneFourCells.isDrawnBy_mirror false i h hreg d' hobj).drawing
      (mirrorWindows W) L ((oneFourCells.isUpsideDown_mirror false i h hreg d' hobj).isRowOf hQ).row
      ((oneFourCells.isUpsideDown_mirror false i h hreg d' hobj).isRowOf hP).row
      ((castIso signedObj (((oneFourCells.isUpsideDown_mirror false i h hreg d' hobj).row_word
          hQ).trans (hwq.trans ew'))).hom ≫
        couponSlab Lc [(b₀, true), (b₁, true)] [(a₀, true), (a₁, true)] Rc g ≫
        (castIso signedObj (((oneFourCells.isUpsideDown_mirror false i h hreg d' hobj).row_word
          hP).trans (hwp.trans ew))).inv) := by
  have hcol' : ∀ j, d.obj (slot hks, j) = col k j := fun j => by
    rw [hcol, missed_slot hks]
  obtain ⟨hlow, hhigh, honly⟩ := hband
  refine PatternPlan.hasSlabValue_coupon_plan_mirror isTurning_oneFourPlan isCoreTilt_oneFourPlan
    isFanned_oneFourPlan oneFour_places_mem false E (outgoing_oneFourPlan i) hp h hr hreg d' hobj
    (isApart_oneFourPlan i) hP hQ (slot hks) (by rw [missed_slot]; exact hlow)
    (by rw [missed_slot]; exact hhigh) (fun t ht => ?_) hW g hg ?_ ?_ ?_ ?_
    (hwp.trans ew) (hwq.trans ew') fun a ha => ?_
  · refine honly _ (missed_mem _ i t) fun e => ht ?_
    exact (missed {1, 4} i).injective (e.trans (missed_slot hks).symm)
  · rw [hcol', port_oneFour, hsign, ← ha₀]
    cases p <;> rfl
  · rw [hcol', port_oneFour, hsign, ← ha₁]
    cases p <;> rfl
  · rw [hcol', port_oneFour, hsign, ← hb₀]
    cases p <;> rfl
  · rw [hcol', port_oneFour, hsign, ← hb₁]
    cases p <;> rfl
  · obtain ⟨n, hn⟩ := hend a ha
    refine ⟨n, ?_⟩
    have hport : (oneFourCells.system false i).port (slot hks) true n =
        if p then ![1, 3] n else ![2, 0] n := by
      rw [port_oneFour, hsign]
      cases p <;> rfl
    rcases hn with hn | ⟨hn₁, hn₂, hn₃⟩
    · refine Or.inl (Prod.ext ((missed {1, 4} i).injective ?_) ?_)
      · exact ((missed_oneFourLegs hk' a).trans (congrArg Prod.fst hn)).trans
          (missed_slot hks).symm
      · exact (congrArg Prod.snd hn :).trans hport.symm
    · refine Or.inr ⟨?_, ?_⟩
      · refine FiveCells.partner_eq_some_iff.2 ⟨?_, ?_⟩
        · rw [missed_oneFourLegs hk' a, missed_slot hks]
          exact hn₁.trans (congrArg k.succAbove hport.symm)
        · rw [missed_oneFourLegs hk' a, missed_slot hks]
          exact hn₂
      · rw [missed_slot hks, endLevel_oneFourPlan hks, hport]
        exact hn₃

end Slabs

section Crossing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hθ : TensorCat.IsRibbon θ} {W : Finset (ℝ × ℝ)} {L : Set ℝ} {X Y : Boundary C}
  {E : EndTurns} {cut : Fin (oneFourCells.system false false).card × Fin 4 → ℝ}
  {d : (oneFourCells.system false false).DualData C}
  (hp : (oneFourCells.system false false).IsPlumbed (PatternPlan.bands isTurning_oneFourPlan) E
    cut (fun t => bandPos.symm (oneFourPlan.places.symm (missed {1, 4} false t)))
    (fun c => oneFourPlan.faceSpot (missed {1, 4} false c.1) c.2))
  (h : (oneFourCells.system false false).IsDrawnBy
    ((PatternPlan.bands isTurning_oneFourPlan).shape.turnedRead E) cut d X Y)
  (hr : (oneFourCells.system false false).IsRising
    ((PatternPlan.bands isTurning_oneFourPlan).shape.turnedRead E) cut)
  (hreg : (oneFourCells.mirror.system (!false) false).IsInnerRegular)
  (d' : (oneFourCells.mirror.system (!false) false).DualData C) (hobj : ∀ a, d'.obj a = d.obj a)

include hp in
/-- **A slab with a crossing upside down** over the two cells. -/
theorem hasSlabValue_oneFour_crossing_mirror (q : Fin 3)
    (hP : h.drawing.IsRowOf (columnLevel (oneFourTwoHeight (![1, 2, 4] q)))
      (h.risingBranch hr ∘ oneFourTwoLegs (![1, 2, 4] q)))
    (hQ : h.drawing.IsRowOf (columnLevel (oneFourTwoHeight (![2, 3, 5] q)))
      (h.risingBranch hr ∘ oneFourTwoLegs (![2, 3, 5] q)))
    {Lc Rc : List (C × Bool)} {y t : C × Bool} (p : Bool)
    {word word' : List (C × Bool)} (hwp : hP.row.word = word) (hwq : hQ.row.word = word')
    (ew : word = Lc ++ y :: t :: Rc) (ew' : word' = Lc ++ t :: y :: Rc)
    (hleft : Lc.length = ![1, 0, 0] q) (hfront : p = ![false, false, true] q) :
    Diagram.HasSlabValue hθ (oneFourCells.isDrawnBy_mirror false false h hreg d' hobj).drawing
      (mirrorWindows W) L
      ((oneFourCells.isUpsideDown_mirror false false h hreg d' hobj).isRowOf hQ).row
      ((oneFourCells.isUpsideDown_mirror false false h hreg d' hobj).isRowOf hP).row
      ((castIso signedObj (((oneFourCells.isUpsideDown_mirror false false h hreg d' hobj).row_word
          hQ).trans (hwq.trans ew'))).hom ≫
        crossSlab Lc (!p) t y Rc ≫
        (castIso signedObj (((oneFourCells.isUpsideDown_mirror false false h hreg d' hobj).row_word
          hP).trans (hwp.trans ew))).inv) := by
  have hlt : oneFourTwoHeight (![1, 2, 4] q) < oneFourTwoHeight (![2, 3, 5] q) :=
    strictMono_oneFourTwoHeight (by fin_cases q <;> decide)
  refine PatternPlan.hasSlabValue_crossing_plan_mirror isTurning_oneFourPlan isCoreTilt_oneFourPlan
    isFanned_oneFourPlan oneFour_places_mem false E hp h hr hreg d' hobj
    (isApart_oneFourPlan false) hP hQ hlt
    (fun t => bands_crossing_oneFourTwo q (missed_mem _ false t)) p (hwp.trans ew)
    (hwq.trans ew') (fun a b e => ?_) fun a a' hne x hx he => ?_
  · rw [hleft] at e
    exact swap_oneFourTwo q e
  · obtain ⟨hx', hlast⟩ := pair_oneFourTwo q a a' hne x hx he
    refine ⟨hx', fun hneg => ?_⟩
    obtain ⟨rfl, rfl⟩ := hlast hneg
    have key : ∀ q : Fin 3, ((![1, 0, 1] q : Fin 3) : ℕ) =
          (if ![false, false, true] q = true then ![1, 0, 0] q + 1 else ![1, 0, 0] q) ∧
        ((![2, 1, 0] q : Fin 3) : ℕ) =
          if ![false, false, true] q = true then ![1, 0, 0] q else ![1, 0, 0] q + 1 := by decide
    rw [hleft, hfront]
    exact key q

end Crossing

/-! ### The ball -/

variable {k : Type v} [Field k] {G : Type w'} [Group G] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] (S : BraidedGCrossed k G C)
  (c : ∀ g, (S.grading.component g).FullSubcategory) (g : Fin 5 → Fin 5 → G)
  (hg : ∀ a b d, a < b → b < d → g a d = g a b * g b d) (hS : S.IsGModular)

set_option maxHeartbeats 2000000 in
/-- **The ball of `{1, 4}` in the opposite sign.** -/
theorem hasMoveBall_oneFour_opposite :
    letI := GModular.neutralBraided S
    letI := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    HasMoveBall k c (NeutralBraiding.ofCrossed S) (fun h => h) (GModular.isModular_neutral hS)
      true {1, 4} g hg := by
  let _ := GModular.neutralBraided S
  let _ := S.grading.componentRigid
  let _ := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  have hreg' := isInnerRegular_mirror_squeezedCells oneFourPlan.isTilt_tiltMap oneFour_places_mem
    (σ := false) fun i _ hl w => det3_reslot_oneFour i hl w
  refine PatternPlan.hasMoveBall_plan_mirror_of_presentedVal S c g hg hS (σ := false) (by decide)
    isDrawable_oneFourPlan oneFour_places_mem isOrdered_oneFourPlan isClear_oneFourPlan
    isInnerRegular_oneFour hreg' ?_
  let N := NeutralBraiding.ofCrossed S
  have h := fun i => PatternPlan.isDrawnBy_labelled c N (fun h => h) g hg isDrawable_oneFourPlan
    oneFour_places_mem isOrdered_oneFourPlan isClear_oneFourPlan isInnerRegular_oneFour i
  let d' := fun i => (oneFourCells.mirror.labelling (!false) g hg i).data c N (fun h => h)
  have hU := fun i => oneFourCells.isUpsideDown_mirror false i (h i) (hreg' i) (d' i) fun _ => rfl
  have h' := fun i => oneFourCells.isDrawnBy_mirror false i (h i) (hreg' i) (d' i) fun _ => rfl
  have hp := fun i => isPlumbed_oneFour (fun top => ⟨isEndTurned_oneFourPlan.port_injective top,
    isEndTurned_oneFourPlan.ratio_ne top, isEndTurned_oneFourPlan.root_eq top⟩) i
      (oneFourPlan.cuts {1, 4} oneFourSpots i)
  have hr := fun i => isRising_oneFour oneFourTurns i (oneFourPlan.cuts {1, 4} oneFourSpots i)
  have R := fun r => isRowOf_oneFourTwo (hp false) (h false) (hr false) r
  have R' := fun r => isRowOf_oneFourThree (hp true) (h true) (hr true) r
  have hcol : ∀ i a, ((oneFourCells.labelling false g hg i).data c N (fun h => h)).obj a = _ :=
    fun i a => (FiveCells.obj_of_missed g hg c N (fun h => h) _ false i rfl a.2).trans
      (cellColour_eq_table S c g hg (missed {1, 4} i a.1) a.2)
  have hgc : ∀ i l p (hl : l ∈ sideSet ({1, 4} : Finset (Fin 5)) i), cellSign (!false) i l = p →
      Arrow.mk ((d' i).coupon (slot hl)) = cellCoupon g hg c N (fun h => h) l p :=
    fun i l p hl e => (FiveCells.coupon_of_missed g hg c N (fun h => h) oneFourCells.mirror (!false)
      i (missed_slot hl)).trans (by rw [e])
  have w := fun r => row_word_oneFour (R r) (hcol false)
  have w' := fun r => row_word_oneFour (R' r) (hcol true)
  have hW₀ : ∀ {z z' : ℝ}, ∀ w ∈ (∅ : Finset (ℝ × ℝ)), w.2 < z ∨ z' < w.1 :=
    fun w hw => absurd hw (Finset.notMem_empty w)
  refine SurgeryHQFT.oneFour_presentedVal_opposite (GModular.isModular_neutral hS).1.2 _ _
    (R := fun j => ((hU false).isRowOf (R j.rev)).row)
    (R' := fun j => ((hU true).isRowOf (R' j.rev)).row)
    ((hU false).isLevelled (isLevelled_oneFourTwo (hp := hp false) (h false) (hr false))
      (h' false).isFrontPicture_drawing (h' false).isFramedToViewer_drawing)
    ((hU true).isLevelled (isLevelled_oneFourThree (hp true) (h true) (hr true))
      (h' true).isFrontPicture_drawing (h' true).isFramedToViewer_drawing)
    (Diagram.IsUpsideDown.isRowChain (isRowChain_oneFourTwo (h false) (hr false) R) fun _ => rfl)
    (Diagram.IsUpsideDown.isRowChain (isRowChain_oneFourThree (h true) (hr true) R') fun _ => rfl)
    (((hU false).row_word (R 5)).trans (w 5)) (((hU false).row_word (R 4)).trans (w 4))
    (((hU false).row_word (R 3)).trans (w 3)) (((hU false).row_word (R 2)).trans (w 2))
    (((hU false).row_word (R 1)).trans (w 1)) (((hU false).row_word (R 0)).trans (w 0))
    ?_ ?_ ?_ ?_ ?_
    (((hU true).row_word (R' 3)).trans (w' 3)) (((hU true).row_word (R' 2)).trans (w' 2))
    (((hU true).row_word (R' 1)).trans (w' 1)) (((hU true).row_word (R' 0)).trans (w' 0))
    ?_ ?_ ?_ (SurgeryHQFT.oneFour_coupons_opposite S c g hg hS)
  · exact hasSlabValue_oneFour_crossing_mirror (hp false) (h false) (hr false) (hreg' false)
      (d' false) (fun _ => rfl) (Lc := []) 2 (R 4) (R 5) true (w 4) (w 5) rfl rfl rfl rfl
  · refine hasSlabValue_oneFour_coupon_mirror (hp false) (h false) (hr false) (hreg' false)
      (d' false) (fun _ => rfl) (Lc := [(placeColour S c g hg 0 1 2, true)]) (R 3) (R 4)
      (hcol false) 1 (by decide) (bands_oneFourTwo (Or.inr rfl))
      (window_lt_or_lt (Or.inr ⟨rfl, rfl⟩)) false (by decide) (posCoupon S c g hg 0 2 3 4)
      ((hgc false 1 true _ (by decide)).trans (cellCoupon_true S c g hg 1)).symm
      rfl rfl rfl rfl (w 3) (w 4) rfl rfl ?_
    intro x hx
    fin_cases x <;> simp [oneFourTwoKeys, Fin.exists_fin_two] at hx ⊢
  · exact hasSlabValue_oneFour_crossing_mirror (hp false) (h false) (hr false) (hreg' false)
      (d' false) (fun _ => rfl) (Lc := []) 1 (R 2) (R 3) false (w 2) (w 3) rfl rfl rfl rfl
  · exact hasSlabValue_oneFour_crossing_mirror (hp false) (h false) (hr false) (hreg' false)
      (d' false) (fun _ => rfl) (Lc := [(placeColour S c g hg 0 3 4, true)]) 0 (R 1) (R 2) false
      (w 1) (w 2) rfl rfl rfl rfl
  · refine hasSlabValue_oneFour_coupon_mirror (hp false) (h false) (hr false) (hreg' false)
      (d' false) (fun _ => rfl) (Lc := [(placeColour S c g hg 0 3 4, true)]) (R 0) (R 1)
      (hcol false) 4 (by decide) (bands_oneFourTwo (Or.inl rfl))
      (window_lt_or_lt (Or.inl ⟨rfl, rfl⟩)) true (by decide) (negCoupon S c g hg 0 1 2 3)
      ((hgc false 4 false _ (by decide)).trans (cellCoupon_false S c g hg 4)).symm
      rfl rfl rfl rfl (w 0) (w 1) rfl rfl ?_
    intro x hx
    fin_cases x <;> simp [oneFourTwoKeys, Fin.exists_fin_two] at hx ⊢
  · refine hasSlabValue_oneFour_coupon_mirror (W := ∅) (hp true) (h true) (hr true) (hreg' true)
      (d' true) (fun _ => rfl) (Lc := []) (R' 2) (R' 3) (hcol true) 3 (by decide)
      (bands_oneFourThree (Or.inr (Or.inr rfl))) hW₀ true (by decide)
      (negCoupon S c g hg 0 1 2 4)
      ((hgc true 3 false _ (by decide)).trans (cellCoupon_false S c g hg 3)).symm
      rfl rfl rfl rfl (w' 2) (w' 3) rfl rfl ?_
    intro x hx
    fin_cases x <;>
      simp [oneFourThreeKeys, oneFourThreeHeight, oneFourEnd, Fin.exists_fin_two] at hx ⊢
  · refine hasSlabValue_oneFour_coupon_mirror (W := ∅) (hp true) (h true) (hr true) (hreg' true)
      (d' true) (fun _ => rfl) (Lc := [(placeColour S c g hg 0 1 4, true)]) (R' 1) (R' 2)
      (hcol true) 0 (by decide) (bands_oneFourThree (Or.inr (Or.inl rfl))) hW₀ false (by decide)
      (posCoupon S c g hg 1 2 3 4)
      ((hgc true 0 true _ (by decide)).trans (cellCoupon_true S c g hg 0)).symm
      rfl rfl rfl rfl (w' 1) (w' 2) rfl rfl ?_
    intro x hx
    fin_cases x <;>
      simp [oneFourThreeKeys, oneFourThreeHeight, oneFourEnd, Fin.exists_fin_two] at hx ⊢ <;>
      first | decide | (norm_num <;> decide)
  · refine hasSlabValue_oneFour_coupon_mirror (W := ∅) (hp true) (h true) (hr true) (hreg' true)
      (d' true) (fun _ => rfl) (Lc := []) (R' 0) (R' 1)
      (hcol true) 2 (by decide) (bands_oneFourThree (Or.inl rfl)) hW₀ false (by decide)
      (posCoupon S c g hg 0 1 3 4)
      ((hgc true 2 true _ (by decide)).trans (cellCoupon_true S c g hg 2)).symm
      rfl rfl rfl rfl (w' 0) (w' 1) rfl rfl ?_
    intro x hx
    fin_cases x <;>
      simp [oneFourThreeKeys, oneFourThreeHeight, oneFourEnd, Fin.exists_fin_two] at hx ⊢ <;>
      first | decide | (norm_num <;> decide)

end DefectTQFT.MoveBall

end
