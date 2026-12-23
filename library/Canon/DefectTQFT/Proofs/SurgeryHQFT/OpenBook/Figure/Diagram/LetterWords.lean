/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookWindows
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.TransferWindows
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.LetterGerms
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.ShownPieces
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.BlockFactors

/-!
# The words beside the germ of a flip of a letter

The lowest row of the germ of a flip of a letter is the row of the band after the flip that is
next to the middle of the spider.  In it the two legs after the flip are neighbours at the place
of the pair of the flip, so the other entries are the words of the spectators of the germ.

## Main results

* `Cell.germ_words`: the words of a germ from a row of blocks through its two lowest branches.
* `Cell.letter_germ_words`: for a flip of a letter.
-/

open Set Autonomous RibbonGraphB RibbonGraphB.Diagram CategoryTheory MonoidalCategory
open DefectTQFT.BookPicture (Strand letterRow)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bandTop legName windowFlip)

universe v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B}

/-- **The words of a germ from a row of blocks**: at the place of a block that is the first branch
of the lowest row of the germ alone, the block after it being a single branch as well. -/
theorem germ_words {G : StagedGerm D} {P : WindowPlan} (hG : IsPlanned G P) (hP : P.HasRows)
    {p p' : Fin 4 × Fin 3} (hrow : P.rowAt false 0 = [p, p']) {L₁ I : Type*} {β : I → Branch D}
    {E : L₁ → List I} {V : List L₁} {q : ℕ} {x y : L₁} {i i' : I} (hx : V[q]? = some x)
    (hy : V[q + 1]? = some y) (hi : E x = [i]) (hi' : E y = [i'])
    (hQ : D.IsRowOf (G.rowHeight false 0) (β ∘ (flatMap' E V).get))
    (hrib : (β i).ribbon = (G.leg p.1).ribbon)
    (hmem : ∀ t ∈ Icc (G.segBranch p).start (G.segBranch p).stop,
      (D.strand (G.leg p.1).ribbon t).2.2 = G.rowHeight false 0 →
        t ∈ Icc (β i).start (β i).stop) :
    G.toGerm.leftWord = flatMap' (branchFactors β E) (V.take q) ∧
      G.toGerm.rightWord = flatMap' (branchFactors β E) (V.drop (q + 2)) := by
  have hlist : P.IsRowList false 0 [p, p'] := hrow ▸ hP false 0
  have hrowG : G.toGerm.IsRow (G.rowHeight false 0) [branchIndex G p, branchIndex G p'] :=
    hG.isRow hlist
  have hcoe : (branchIndex G p).1 = p :=
    branchIndex_coe ((hG.isSegment_iff p).2 (hlist.2.1 p List.mem_cons_self))
  obtain ⟨hq, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  obtain ⟨hq', rfl⟩ := List.getElem?_eq_some_iff.1 hy
  have hsplit :
      flatMap' E V = flatMap' E (V.take q) ++ (i :: i' :: flatMap' E (V.drop (q + 2))) := by
    have hV : V = V.take q ++ (V[q] :: V[q + 1] :: V.drop (q + 2)) := by
      rw [← List.drop_eq_getElem_cons hq', ← List.drop_eq_getElem_cons hq, List.take_append_drop]
    refine (congrArg (flatMap' E) hV).trans ?_
    simp only [flatMap', List.flatMap_append, List.flatMap_cons, hi, hi', List.singleton_append]
  set r := (flatMap' E (V.take q)).length
  have hr : r < (flatMap' E V).length := by simp [hsplit, r]
  have hget : (β ∘ (flatMap' E V).get) ⟨r, hr⟩ = β i := by
    simp only [Function.comp_apply, List.get_eq_getElem]
    congr 1
    simp [hsplit, r]
  -- a point of the first branch in the lowest row
  have hribbon : (G.toGerm.branch (branchIndex G p)).ribbon = (G.leg p.1).ribbon := by
    show (G.segBranch (branchIndex G p).1).ribbon = _
    rw [hcoe, G.segBranch_ribbon]
  obtain ⟨s, hs, hz⟩ : ∃ s ∈ Icc (G.segBranch p).start (G.segBranch p).stop,
      (G.segBranch p).height s = G.rowHeight false 0 := by
    have h := hrowG.isRowOf
    have hlt : G.toGerm.left.length < (G.toGerm.rowList
        [branchIndex G p, branchIndex G p']).length := by simp [Germ.rowList]
    have hb : (G.toGerm.rowList [branchIndex G p, branchIndex G p']).get
        ⟨G.toGerm.left.length, hlt⟩ = G.segBranch p := by
      simp [Germ.rowList]
      show G.segBranch (branchIndex G p).1 = _
      rw [hcoe]
    have h₁ := h.time_mem ⟨G.toGerm.left.length, hlt⟩
    have h₂ := h.height_time ⟨G.toGerm.left.length, hlt⟩
    rw [hb] at h₁ h₂
    exact ⟨_, h₁, h₂⟩
  rw [Branch.height, G.segBranch_ribbon] at hz
  have hs' := hmem s hs hz
  have hq₀ : ((β ∘ (flatMap' E V).get) ⟨r, hr⟩).ribbon =
      (G.toGerm.branch (branchIndex G p)).ribbon := by rw [hget, hrib, hribbon]
  obtain ⟨hl, hr'⟩ := hrowG.words_eq hQ ⟨r, hr⟩ hq₀ (s := s) (by rw [hget]; exact hs')
    (by
      show s ∈ Icc (G.segBranch (branchIndex G p).1).start (G.segBranch (branchIndex G p).1).stop
      rwa [hcoe])
    (by rw [hget, Branch.height, hrib]; exact hz)
  have hw := (hQ.word_blocks E).trans
    ((flatMap'_branchFactors E V).trans (congrArg (List.map _) hsplit))
  rw [hl, hr', hw, flatMap'_branchFactors, flatMap'_branchFactors, ← List.map_take, ← List.map_drop]
  constructor <;> congr 1 <;> simp [r, List.drop_append]

/-- **The legs after a flip of a letter in its band**: neighbours at the place of the pair, the
first one the first branch of the lowest row of the germ, and the row else that of the flip. -/
theorem bottom_legs (b : Bool) (m : Fin 9) : ∃ (c : Bool) (p p' : Fin 4 × Fin 3),
    (windowPlan (letterPlace b m) b).rowAt false 0 = [p, p'] ∧
    flipFace (windowFlip b m).order (true, c) = p.1 ∧
    (bandTop b m true)[BookPage.flipPlace (letterPlace b m)]? = some (legName b m (true, c)) ∧
    (bandTop b m true)[BookPage.flipPlace (letterPlace b m) + 1]? =
      some (legName b m (true, !c)) ∧
    (bandTop b m true).take (BookPage.flipPlace (letterPlace b m)) =
      (letterRow (letterPlace b m)).take (BookPage.flipPlace (letterPlace b m)) ∧
    (bandTop b m true).drop (BookPage.flipPlace (letterPlace b m) + 2) =
      (letterRow (letterPlace b m)).drop (BookPage.flipPlace (letterPlace b m) + 2) := by
  have h : ∀ (b : Bool) (m : Fin 9), ∃ c : Bool,
      (((windowPlan (letterPlace b m) b).rowAt false 0).length = 2 ∧
        ((windowPlan (letterPlace b m) b).rowAt false 0).head?.map Prod.fst =
          some (flipFace (windowFlip b m).order (true, c))) ∧
      (bandTop b m true)[BookPage.flipPlace (letterPlace b m)]? = some (legName b m (true, c)) ∧
      (bandTop b m true)[BookPage.flipPlace (letterPlace b m) + 1]? =
        some (legName b m (true, !c)) ∧
      (bandTop b m true).take (BookPage.flipPlace (letterPlace b m)) =
        (letterRow (letterPlace b m)).take (BookPage.flipPlace (letterPlace b m)) ∧
      (bandTop b m true).drop (BookPage.flipPlace (letterPlace b m) + 2) =
        (letterRow (letterPlace b m)).drop (BookPage.flipPlace (letterPlace b m) + 2) := by
    decide +kernel
  obtain ⟨c, ⟨hl, hp⟩, h⟩ := h b m
  obtain ⟨p, p', e⟩ := List.length_eq_two.1 hl
  exact ⟨c, p, p', e, by simpa [e] using hp.symm, h⟩

/-- The entries beside the pair of a flip are no legs after it. -/
theorem beside_pair_ne_legName : ∀ (b : Bool) (m : Fin 9),
    ∀ x ∈ (letterRow (letterPlace b m)).take (BookPage.flipPlace (letterPlace b m)) ++
      (letterRow (letterPlace b m)).drop (BookPage.flipPlace (letterPlace b m) + 2),
      ∀ c, x ≠ legName b m (true, c) := by
  decide +kernel

/-- **The words beside the germ of a flip of a letter** from the band after it and the pieces of
the legs. -/
theorem letter_germ_words (b : Bool) (m : Fin 9) {G : StagedGerm D}
    (hG : IsPlanned G (windowPlan (letterPlace b m) b)) {κ : Type*} {β : Bool ⊕ κ → Branch D}
    {E : Strand → List (Bool ⊕ κ)} (hleg : ∀ c, E (legName b m (true, c)) = [.inl c])
    (hQ : D.IsRowOf (G.rowHeight false 0) (β ∘ (flatMap' E (bandTop b m true)).get))
    {X : Type*} {curve : X → ℝ → ℝ × ℝ × ℝ} (Q : D.ShowsPieces curve) (piece : Fin 4 → X)
    (hrib : ∀ j, (G.leg j).ribbon = Q.ribbon (piece j))
    (htime : ∀ j t, t ∈ Icc (G.core j).start (G.core j).stop ∨
      t ∈ (G.leg j).time '' Icc G.start (G.stop j) → ∃ u ∈ Icc (0 : ℝ) 1, Q.time (piece j) u = t)
    (hband : ∀ c,
      (β (.inl c)).ribbon = Q.ribbon (piece (flipFace (windowFlip b m).order (true, c))) ∧
      ∀ u ∈ Icc (0 : ℝ) 1,
        (curve (piece (flipFace (windowFlip b m).order (true, c))) u).2.2 = G.rowHeight false 0 →
          Q.time (piece (flipFace (windowFlip b m).order (true, c))) u ∈
            Icc (β (.inl c)).start (β (.inl c)).stop)
    {F : Strand → List (C × Bool)} (hF : ∀ x ∈ bandTop b m true,
      (∀ c, x ≠ legName b m (true, c)) → branchFactors β E x = F x) :
    G.toGerm.leftWord = flatMap' F ((letterRow (letterPlace b m)).take
        (BookPage.flipPlace (letterPlace b m))) ∧
      G.toGerm.rightWord = flatMap' F ((letterRow (letterPlace b m)).drop
        (BookPage.flipPlace (letterPlace b m) + 2)) := by
  obtain ⟨c, p, p', hrow, hface, hx, hy, htake, hdrop⟩ := bottom_legs b m
  obtain ⟨hl, hr⟩ := germ_words hG (hasRows_windowPlan _ _) hrow hx hy (hleg c) (hleg (!c)) hQ
    (i := .inl c) (i' := .inl (!c)) (by rw [(hband c).1, hface, hrib]) fun t ht hz => by
      obtain ⟨u, hu, rfl⟩ : ∃ u ∈ Icc (0 : ℝ) 1, Q.time (piece p.1) u = t := by
        refine htime p.1 t ?_
        rcases G.mem_segBranch ht with ⟨-, h⟩ | ⟨s, hs, rfl⟩
        exacts [Or.inl h, Or.inr ⟨s, G.segment_subset p hs, rfl⟩]
      have h := (hband c).2 u hu
      rw [hface] at h
      rw [hrib, Q.strand_time _ hu] at hz
      exact h hz
  have heq : ∀ U : List Strand, (∀ x ∈ U, x ∈ bandTop b m true ∧
      ∀ c, x ≠ legName b m (true, c)) → flatMap' (branchFactors β E) U = flatMap' F U :=
    fun U hU => congrArg List.flatten (List.map_congr_left fun x hx => hF x (hU x hx).1 (hU x hx).2)
  have hne := beside_pair_ne_legName b m
  refine ⟨?_, ?_⟩
  · rw [hl, htake]
    exact heq _ fun x hx => ⟨List.mem_of_mem_take (htake.symm ▸ hx),
      hne x (List.mem_append_left _ hx)⟩
  · rw [hr, hdrop]
    exact heq _ fun x hx => ⟨List.mem_of_mem_drop (hdrop.symm ▸ hx),
      hne x (List.mem_append_right _ hx)⟩

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
