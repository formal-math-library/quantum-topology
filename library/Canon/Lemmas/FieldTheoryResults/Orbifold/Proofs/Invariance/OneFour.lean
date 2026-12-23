/-
The ball of the pattern `{1, 4}` with one colour.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.OneFourMirror
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.PlanBall

/-!
# The ball of the pattern `{1, 4}` with one colour

For any colour and any five coupons that satisfy the identity of the pattern `{1, 4}`, in either
sign, the pattern has its ball.

## Main results

* `FieldTheoryResults.Orbifold.hasColouredBall_oneFour`,
  `FieldTheoryResults.Orbifold.hasColouredBall_oneFour_opposite`: the balls.
-/

open Set CategoryTheory MonoidalCategory TensorCat Autonomous RibbonGraphB
open DefectTQFT DefectTQFT.MoveBall

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- Equal colours at all faces. -/
theorem triangleColours_const {α : Type*} (X : α) (l : Fin 5) (j : Fin 4) :
    triangleColours X X X X X X X X X X l j = X := by
  fin_cases l <;> fin_cases j <;> rfl

/-- The coupon of the cell that misses `l`. -/
theorem arrow_coupon_cellData {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {K : Set (ℝ × ℝ × ℝ)} {P : Finset (Fin 5)} (F : FiveCells K P) (σ : Bool) (X : C)
    (g : Fin 5 → (X ⊗ X ⟶ X ⊗ X)) (i : Bool) {l : Fin 5} (hl : l ∈ sideSet P i) :
    Arrow.mk (g l) = Arrow.mk ((cellData F σ X g i).coupon (slot hl)) :=
  congrArg (fun m => Arrow.mk (g m)) (missed_slot hl).symm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Preadditive C]
  [MonoidalPreadditive C] [BraidedCategory C] {k : Type w} [Semiring k] [Linear k C]
  {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) {X : C} (g : Fin 5 → (X ⊗ X ⟶ X ⊗ X)) {δ : k}

/-- **The ball of `{1, 4}`** from the identity of its coupons. -/
theorem hasColouredBall_oneFour
    (hrel : (α_ X X X).inv ≫ g 2 ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ g 0 ≫ (α_ _ _ _).inv ≫
        g 3 ▷ X ≫ (α_ _ _ _).hom =
      δ • (X ◁ g 4 ≫ (α_ _ _ _).inv ≫ g 1 ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ (β_ X X).inv)) :
    HasColouredBall hθ X false {1, 4} g δ 1 := by
  refine hasColouredBall_plan hθ isDrawable_oneFourPlan oneFour_places_mem X g
    isOrdered_oneFourPlan isClear_oneFourPlan isInnerRegular_oneFour ?_
  rw [one_smul]
  exact presentedVal_oneFourPlan (k := k) _ _
    (fun top => ⟨isEndTurned_oneFourPlan.port_injective top, isEndTurned_oneFourPlan.ratio_ne top,
      isEndTurned_oneFourPlan.root_eq top⟩) _ _
    (a := X) (b := X) (e := X) (f := X) (g := X) (q := X) (s := X) (t := X) (v := X) (z := X)
    (fun _ => (triangleColours_const X _ _).symm) (fun _ => (triangleColours_const X _ _).symm)
    (u₁ := g 4) (u₂ := g 1) (t₁ := g 2) (t₂ := g 0) (t₃ := g 3)
    (fun hk => arrow_coupon_cellData _ _ X g _ hk) (fun hk => arrow_coupon_cellData _ _ X g _ hk)
    (fun hk => arrow_coupon_cellData _ _ X g _ hk) (fun hk => arrow_coupon_cellData _ _ X g _ hk)
    (fun hk => arrow_coupon_cellData _ _ X g _ hk) hrel

/-- **The ball of `{1, 4}`** in the opposite sign from the identity of its coupons. -/
theorem hasColouredBall_oneFour_opposite
    (hrel : (α_ X X X).inv ≫ g 3 ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ g 0 ≫ (α_ _ _ _).inv ≫
        g 2 ▷ X ≫ (α_ _ _ _).hom =
      δ • (X ◁ (β_ X X).hom ≫ (α_ _ _ _).inv ≫ g 1 ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ g 4)) :
    HasColouredBall hθ X true {1, 4} g δ 1 := by
  have hreg' := isInnerRegular_mirror_squeezedCells oneFourPlan.isTilt_tiltMap oneFour_places_mem
    (σ := false) fun i _ hl w => det3_reslot_oneFour i hl w
  refine hasColouredBall_plan_mirror hθ isDrawable_oneFourPlan oneFour_places_mem X g
    isOrdered_oneFourPlan isClear_oneFourPlan isInnerRegular_oneFour hreg' ?_
  rw [one_smul]
  have h := fun i => isDrawnBy_cellData isDrawable_oneFourPlan
    oneFour_places_mem X g isOrdered_oneFourPlan isClear_oneFourPlan isInnerRegular_oneFour i
  let d' := fun i => cellData oneFourCells.mirror (!false) X g i
  have hU := fun i => oneFourCells.isUpsideDown_mirror false i (h i) (hreg' i) (d' i) fun _ => rfl
  have h' := fun i => oneFourCells.isDrawnBy_mirror false i (h i) (hreg' i) (d' i) fun _ => rfl
  have hp := fun i => isPlumbed_oneFour (fun top => ⟨isEndTurned_oneFourPlan.port_injective top,
    isEndTurned_oneFourPlan.ratio_ne top, isEndTurned_oneFourPlan.root_eq top⟩) i
      (oneFourPlan.cuts {1, 4} oneFourSpots i)
  have hr := fun i => isRising_oneFour oneFourTurns i (oneFourPlan.cuts {1, 4} oneFourSpots i)
  have R := fun r => isRowOf_oneFourTwo (hp false) (h false) (hr false) r
  have R' := fun r => isRowOf_oneFourThree (hp true) (h true) (hr true) r
  have hcol : ∀ i a, (cellData oneFourCells false X g i).obj a =
      triangleColours X X X X X X X X X X (missed {1, 4} i a.1) a.2 :=
    fun i a => (triangleColours_const X _ _).symm
  have hgc : ∀ i l (hl : l ∈ sideSet ({1, 4} : Finset (Fin 5)) i),
      Arrow.mk (g l) = Arrow.mk ((d' i).coupon (slot hl)) :=
    fun i l hl => arrow_coupon_cellData _ _ X g i hl
  have w := fun r => row_word_oneFour (R r) (hcol false)
  have w' := fun r => row_word_oneFour (R' r) (hcol true)
  have hW₀ : ∀ {z z' : ℝ}, ∀ w ∈ (∅ : Finset (ℝ × ℝ)), w.2 < z ∨ z' < w.1 :=
    fun w hw => absurd hw (Finset.notMem_empty w)
  refine SurgeryHQFT.oneFour_presentedVal_opposite hθ _ _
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
    ?_ ?_ ?_ hrel
  · exact hasSlabValue_oneFour_crossing_mirror (hp false) (h false) (hr false) (hreg' false)
      (d' false) (fun _ => rfl) (Lc := []) 2 (R 4) (R 5) true (w 4) (w 5) rfl rfl rfl rfl
  · refine hasSlabValue_oneFour_coupon_mirror (hp false) (h false) (hr false) (hreg' false)
      (d' false) (fun _ => rfl) (Lc := [(X, true)]) (R 3) (R 4)
      (hcol false) 1 (by decide) (bands_oneFourTwo (Or.inr rfl))
      (window_lt_or_lt (Or.inr ⟨rfl, rfl⟩)) false (by decide) (g 1)
      (hgc false 1 _)
      rfl rfl rfl rfl (w 3) (w 4) rfl rfl ?_
    intro x hx
    fin_cases x <;> simp [oneFourTwoKeys, Fin.exists_fin_two] at hx ⊢
  · exact hasSlabValue_oneFour_crossing_mirror (hp false) (h false) (hr false) (hreg' false)
      (d' false) (fun _ => rfl) (Lc := []) 1 (R 2) (R 3) false (w 2) (w 3) rfl rfl rfl rfl
  · exact hasSlabValue_oneFour_crossing_mirror (hp false) (h false) (hr false) (hreg' false)
      (d' false) (fun _ => rfl) (Lc := [(X, true)]) 0 (R 1) (R 2) false
      (w 1) (w 2) rfl rfl rfl rfl
  · refine hasSlabValue_oneFour_coupon_mirror (hp false) (h false) (hr false) (hreg' false)
      (d' false) (fun _ => rfl) (Lc := [(X, true)]) (R 0) (R 1)
      (hcol false) 4 (by decide) (bands_oneFourTwo (Or.inl rfl))
      (window_lt_or_lt (Or.inl ⟨rfl, rfl⟩)) true (by decide) (g 4)
      (hgc false 4 _)
      rfl rfl rfl rfl (w 0) (w 1) rfl rfl ?_
    intro x hx
    fin_cases x <;> simp [oneFourTwoKeys, Fin.exists_fin_two] at hx ⊢
  · refine hasSlabValue_oneFour_coupon_mirror (W := ∅) (hp true) (h true) (hr true) (hreg' true)
      (d' true) (fun _ => rfl) (Lc := []) (R' 2) (R' 3) (hcol true) 3 (by decide)
      (bands_oneFourThree (Or.inr (Or.inr rfl))) hW₀ true (by decide)
      (g 3)
      (hgc true 3 _)
      rfl rfl rfl rfl (w' 2) (w' 3) rfl rfl ?_
    intro x hx
    fin_cases x <;>
      simp [oneFourThreeKeys, oneFourThreeHeight, oneFourEnd, Fin.exists_fin_two] at hx ⊢
  · refine hasSlabValue_oneFour_coupon_mirror (W := ∅) (hp true) (h true) (hr true) (hreg' true)
      (d' true) (fun _ => rfl) (Lc := [(X, true)]) (R' 1) (R' 2)
      (hcol true) 0 (by decide) (bands_oneFourThree (Or.inr (Or.inl rfl))) hW₀ false (by decide)
      (g 0)
      (hgc true 0 _)
      rfl rfl rfl rfl (w' 1) (w' 2) rfl rfl ?_
    intro x hx
    fin_cases x <;>
      simp [oneFourThreeKeys, oneFourThreeHeight, oneFourEnd, Fin.exists_fin_two] at hx ⊢ <;>
      first | decide | (norm_num <;> decide)
  · refine hasSlabValue_oneFour_coupon_mirror (W := ∅) (hp true) (h true) (hr true) (hreg' true)
      (d' true) (fun _ => rfl) (Lc := []) (R' 0) (R' 1)
      (hcol true) 2 (by decide) (bands_oneFourThree (Or.inl rfl)) hW₀ false (by decide)
      (g 2)
      (hgc true 2 _)
      rfl rfl rfl rfl (w' 0) (w' 1) rfl rfl ?_
    intro x hx
    fin_cases x <;>
      simp [oneFourThreeKeys, oneFourThreeHeight, oneFourEnd, Fin.exists_fin_two] at hx ⊢ <;>
      first | decide | (norm_num <;> decide)

end FieldTheoryResults.Orbifold

end
