/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookWindows.LetterValue
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookWindows.RestValue
import Canon.DefectTQFT.HQFT.Surgery.Proofs.BookDrawingLevels
import Canon.DefectTQFT.HQFT.Surgery.Proofs.BookSetting
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.PassageSlabs

/-!
# The value of a drawing of one colour

A drawing on the screen of an open book whose faces all have one object has as value the
operators of its letters, from the last to the first, followed by the operator of the windows at
rest, an endomorphism of the row at rest with the objects of the slots.

## Main definitions

* `FieldTheoryResults.Orbifold.lettersOp`: the operators of the first letters.
* `FieldTheoryResults.Orbifold.bookOp`: the operator of a book.

## Main results

* `FieldTheoryResults.Orbifold.exists_pos_bookValue`: the value of a drawing.
-/

open Set CategoryTheory MonoidalCategory Autonomous RibbonGraphB RibbonGraphB.Diagram
open DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (BookShears BookChoices BookScene)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookFlips bookWord staticFlips letterStart)
open DefectTQFT.BookPicture (signedIso)
open TangleB.RibbonCat (signedObj)
open FieldTheoryResults.SurgeryHQFT (BookDrawing exists_pos_drawingWindows cutHeight cutHeight_length
  cutHeight_mem cutHeight_succ_lt letterStart_lt)

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

omit w in
/-- After the whole word the slots have their objects again. -/
theorem stageSlots_length {C : Type u} {w : List (Fin (n - 1) × Bool)} {slotCol : Fin n → C}
    (h : ∀ k, slotCol (Braid.strandPerm w k) = slotCol k) :
    stageSlots w slotCol (bookWord w).length = slotCol := by
  funext i
  rw [stageSlots, List.take_length, Stages.strandPerm_bookWord, Function.comp_apply, ← h,
    Equiv.apply_symm_apply]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C) (X : C)

/-- **The operators of the first `j` letters**: from the row after them to the row at rest. -/
def lettersOp (slotCol : Fin n → C) (f : Fin (bookFlips w).length → (X ⊗ X ⟶ X ⊗ X)) :
    ∀ j ≤ (bookWord w).length,
      (listObj signedObj (rowWord X (stageSlots w slotCol j)) ⟶
        listObj signedObj (rowWord X slotCol))
  | 0, _ => (castIso signedObj (congrArg (rowWord X) (stageSlots_zero slotCol))).hom
  | j + 1, hj =>
    ((castIso signedObj (congrArg (rowWord X) (stageSlots_succ slotCol hj))).hom ≫
        letterOp θ X (bookWord w)[j] (stageSlots w slotCol j) (letterCoupons f hj)) ≫
      lettersOp slotCol f j (Nat.le_of_succ_le hj)

/-- **The operator of a book**: its letters, the last one first, and the windows at rest. -/
def bookOp (slotCol : Fin n → C) (h : ∀ k, slotCol (Braid.strandPerm w k) = slotCol k)
    (f : Fin (bookFlips w).length → (X ⊗ X ⟶ X ⊗ X)) :
    listObj signedObj (rowWord X slotCol) ⟶ listObj signedObj (rowWord X slotCol) :=
  (castIso signedObj (congrArg (rowWord X) (stageSlots_length h).symm)).hom ≫
    lettersOp θ X slotCol f (bookWord w).length le_rfl ≫ restOp X θ slotCol (restCoupons f)

variable {θ} [Preadditive C] [MonoidalPreadditive C]

/-- **The value of a drawing of one colour**, for one bound on the slack: the operator of the
book, between the row at rest and itself. -/
theorem exists_pos_bookValue (hθ : TensorCat.IsRibbon θ) (w : List (Fin (n - 1) × Bool)) :
    ∃ δ > 0, ∀ {s : BookShears w} {slack : ℝ} {M : BookChoices s slack}, slack ≤ δ →
      ∀ {E : BookScene M} {f : Fin (bookFlips w).length → (X ⊗ X ⟶ X ⊗ X)} {slotCol : Fin n → C}
        {A : Boundary C}
        (B : BookDrawing E (fun _ _ => X) (fun m => Arrow.mk (f m)) slotCol A)
        (h : ∀ k, slotCol (Braid.strandPerm w k) = slotCol k),
      ∃ hw : A.colWord.map signedObj = (rowWord X slotCol).map signedObj,
        B.diagram.presentedVal hθ B.centred B.centred =
          (A.evalObjIso ≪≫ signedIso signedObj hw).hom ≫ bookOp θ X slotCol h f ≫
            (A.evalObjIso ≪≫ signedIso signedObj hw).inv := by
  obtain ⟨δ₁, hδ₁, hletter⟩ := exists_pos_letterValue X hθ w
  obtain ⟨δ₂, hδ₂, hrest⟩ := exists_pos_restPart X hθ w
  obtain ⟨δ₃, hδ₃, hcut⟩ := exists_pos_drawingWindows w C hθ
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃),
    fun {s slack M} hslack {E f slotCol A} B h => ?_⟩
  obtain ⟨hrows, W, -, hwin, hdouble, hLW, hreg, hplaque⟩ :=
    hcut (hslack.trans ((min_le_right _ _).trans (min_le_right _ _))) B
  have hexists : ∀ j, ∃ R : B.diagram.Row, R.height = cutHeight B.levels j := fun j => by
    rw [cutHeight]
    split_ifs with hj
    · exact hrows _ _
    · exact exists_row_level B.front.annular false B.centred
  choose R hR using hexists
  obtain ⟨T, hT⟩ : ∃ T : B.diagram.Row, T.height = 1 :=
    exists_row_level B.front.annular true B.centred
  set L := B.levels.levels
  have hbot : (R (bookWord w).length).height = 0 := (hR _).trans (cutHeight_length _)
  have hmid : ∀ j < (bookWord w).length, (R j).height ∈ L := fun j hj =>
    (hR j).symm ▸ cutHeight_mem _ hj
  have hlt : ∀ j < (bookWord w).length, (R (j + 1)).height < (R j).height := fun j hj => by
    rw [hR, hR]
    exact cutHeight_succ_lt _ hj
  have h0 : (R 0).height < T.height := by
    rw [hT]
    rcases (bookWord w).length.eq_zero_or_pos with e | e
    · rw [← e, hbot]
      exact one_pos
    · exact (B.levels.levels_subset (hmid 0 e)).2
  have hfirst : ∀ j (hj : j < (bookWord w).length),
      (R j).height = B.levels.level ⟨letterStart n j, letterStart_lt hj⟩ 11 := fun j hj =>
    (hR j).trans (dif_pos hj)
  have hlow : ∀ j ≤ (bookWord w).length, (R j).height ∈ insert 0 L := fun j hj => by
    rcases hj.lt_or_eq with h' | rfl
    exacts [Or.inr (hmid j h'), Or.inl hbot]
  have hbase : HasSignedValue hθ B.diagram (Finset.univ.biUnion W) L signedObj (R 0) T
      (restOp X θ slotCol (restCoupons f)) := by
    refine hrest (hslack.trans ((min_le_right _ _).trans (min_le_left _ _))) B hwin hrows
      (fun e => ?_) (fun hlt' => ?_) hT
    · rw [e] at hbot
      exact hbot
    · have hpos : 0 < (bookWord w).length := by
        simp only [bookFlips, List.length_append, Stages.length_wordFlips] at hlt'
        omega
      rw [hfirst 0 hpos]
      congr 1
  have hall : ∀ j (hj : j ≤ (bookWord w).length),
      HasSignedValue hθ B.diagram (Finset.univ.biUnion W) L signedObj (R j) T
        (lettersOp θ X slotCol f j hj ≫ restOp X θ slotCol (restCoupons f)) ∧
      (R j).height < T.height := fun j => by
    induction j with
    | zero =>
      intro _
      have e := hbase.cast (congrArg (rowWord X) (stageSlots_zero (w := w) slotCol)) rfl
      rw [castIso_refl, Iso.refl_hom, Category.comp_id] at e
      exact ⟨e, h0⟩
    | succ j ih =>
      intro hj
      obtain ⟨hv, hjT⟩ := ih (Nat.le_of_succ_le hj)
      refine ⟨?_, (hlt j hj).trans hjT⟩
      rw [lettersOp, Category.assoc]
      exact (hletter (hslack.trans (min_le_left _ _)) B hwin R hbot hfirst j hj).trans hv
        (hmid j hj) (hlow _ hj) (hT ▸ mem_insert _ _) B.levels.levels_subset (hlt j hj) hjT
  obtain ⟨hP, hQ, hv⟩ := (hall _ le_rfl).1
  obtain ⟨eA, eB, e⟩ := presentedVal_eq_of_hasSlabValue_passage B.front B.centred B.centred
    B.passage hdouble B.levels.levels_finite B.levels.levels_subset hLW hreg hplaque hbot hT hv
  refine ⟨eB ▸ hQ, ?_⟩
  rw [e, bookOp]
  have key : (castIso signedObj eA).hom ≫ (signedIso signedObj hP).hom =
      (castIso signedObj eB).hom ≫ (signedIso signedObj hQ).hom ≫
        (castIso signedObj (congrArg (rowWord X) (stageSlots_length h).symm)).hom := by
    simp [castIso, signedIso]
  have hcanon : signedIso signedObj (eB ▸ hQ) = castIso signedObj eB ≪≫ signedIso signedObj hQ := by
    simp [castIso, signedIso]
  simp only [hcanon, Iso.trans_hom, Iso.trans_inv, Category.assoc]
  rw [reassoc_of% key]

end FieldTheoryResults.Orbifold

end
