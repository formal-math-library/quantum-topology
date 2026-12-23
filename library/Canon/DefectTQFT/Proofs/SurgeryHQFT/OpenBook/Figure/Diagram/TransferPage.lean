/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.LetterPage
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.TransferWindows

/-!
# The strands of a page at the flips of a letter

On one side of a flip all strands of a page are the two legs of the flip and the strands beside
them.  Sorted by the entries of the window they stand in, these are strands for the names of the
band of the bend, so the orders and the depths of the transfer hold for the whole page.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.legStrand`, `legSplit`: the legs and the strands beside
  them.
* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.pageExpansion`: the strands for the names.

## Main results

* `pagePath_legSplit`: the points of the legs and of the strands beside them.
* `isLaneExpansion_page`: the page is an expansion of a band of a bend.
-/

open Function
open DefectTQFT.BookPicture (Strand)

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Stages

variable {n : ℕ}

/-- The number of flips made on a side of the flip `k`: before it or, for `true`, after it. -/
abbrev flipStage (k : Fin 9) (s : Bool) : Fin 10 :=
  bif s then k.succ else k.castSucc

theorem perm_outerRow : ∀ (b : Bool) (k : Fin 9) (s : Bool),
    (outerRow b k s).Perm (pictureRow (windowStep b (flipStage k s))) := by
  decide +kernel

variable (a : Fin (n - 1) × Bool) (k : Fin 9) (s : Bool)

/-- The strand at a leg of a flip. -/
def legStrand (c : Bool) : PageStrand n :=
  .inl (place a.1 ((windowFlip a.2 k).pair c))

theorem legStrand_injective : Injective (legStrand a k) := by
  intro c c' h
  have hne := pair_ne_of_mem_windowFlips (b := a.2) (f := windowFlip a.2 k)
    (List.getElem_mem _)
  have h := (place a.1).injective (Sum.inl_injective h)
  cases c <;> cases c' <;> first | rfl | exact absurd h hne | exact absurd h.symm hne

open scoped Classical in
/-- The strands of a page are the two legs of a flip and the strands beside them. -/
def legSplit : Bool ⊕ {x : PageStrand n // x ∉ Set.range (legStrand a k)} ≃ PageStrand n :=
  (Equiv.sumCongr (Equiv.ofInjective _ (legStrand_injective a k)) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl _)

@[simp] theorem legSplit_inl (c : Bool) : legSplit a k (.inl c) = legStrand a k c := rfl

@[simp] theorem legSplit_inr (x : {x : PageStrand n // x ∉ Set.range (legStrand a k)}) :
    legSplit a k (.inr x) = x.1 := rfl

/-- **The strands for a name of a band of a bend**: those of the entry of the window. -/
def pageExpansion (y : Strand) :
    List (Bool ⊕ {x : PageStrand n // x ∉ Set.range (legStrand a k)}) :=
  (expandStrand a (flipStage k s) y).map (legSplit a k).symm

/-- The rows of the page, with the legs and the strands beside them told apart. -/
theorem flatMap'_pageExpansion (W : List Strand) :
    Autonomous.flatMap' (pageExpansion a k s) W =
      (pageRow a (flipStage k s) W).map (legSplit a k).symm :=
  List.map_flatMap.symm

theorem strandEntry_legStrand (c : Bool) :
    strandEntry a (flipStage k s) (legStrand a k c) = legName a.2 k (s, c) := by
  have h : ∃ j, place a.1 j = place a.1 ((windowFlip a.2 k).pair c) := ⟨_, rfl⟩
  simp only [strandEntry, legStrand, dif_pos h, (place a.1).injective h.choose_spec]
  rfl

variable {a k s} {t : ℝ} {ζ : ℂ} (he : letterPath a t = crossingCentres a.1 ζ)
include he

/-- **The legs start at the ends of the bend.** -/
theorem pagePath_legStrand (c : Bool) :
    pagePath a (flipStage k s) t (legStrand a k c) = legEnd a.1 a.2 k ζ (s, c) := by
  rw [legStrand, pagePath_place, he, centroid_embed, legEnd_eq]
  congr 1
  refine Corners.mean_congr _ ζ fun u => ?_
  rw [countOf_laneName, countOf_legName]
  rfl

/-- The points of the legs and of the strands beside them. -/
theorem pagePath_legSplit (u : Bool ⊕ {x : PageStrand n // x ∉ Set.range (legStrand a k)}) :
    pagePath a (flipStage k s) t (legSplit a k u) =
      Sum.elim (fun c => legEnd a.1 a.2 k ζ (s, c))
        (fun x => pagePath a (flipStage k s) t x.1) u := by
  rcases u with c | x
  · exact pagePath_legStrand he c
  · rfl

/-- A strand fills the entry it stands in. -/
theorem fills_pagePath (j : Fin 10) {y : Strand} {x : PageStrand n}
    (hx : x ∈ expandStrand a j y) : Fills a.1 a.2 ζ y (pagePath a j t x) := by
  obtain ⟨i, b⟩ := a
  rcases mem_expandStrand hx with ⟨c, rfl, rfl⟩ | ⟨l, rfl, rfl⟩ |
    ⟨r, m, rfl, rfl, h₁, h₂, rfl⟩ | ⟨z, r, rfl, rfl, hz, rfl, hmem⟩
  · have := fills_slot i b (xor b c) ζ
    rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor] at this
    show Fills i b ζ _ (letterPath (i, b) t _)
    rw [he]
    convert this using 2
    cases b <;> cases c <;> simp [slotSlit]
  · rw [pagePath_place, he]
    exact fills_laneName i b j l ζ
  · have h : decide (i.val < m.val) = decide (i.val + 1 < m.val) :=
      decide_eq_decide.2 (by dsimp only at h₁ h₂; omega)
    dsimp only
    rw [h]
    show Fills i b ζ _ (letterPath (i, b) t _)
    rw [he]
    exact fills_slot_outside i b ζ h₁ h₂
  · have h : decide (4 * i.val < fanPlace z) = decide (4 * i.val + 10 < fanPlace z) := by
      dsimp only at hmem ⊢
      by_cases hlt : 4 * i.val < fanPlace z
      · simp only [hlt, decide_true, cond_true, mem_fanRight] at hmem
        simp [hlt, hmem.2]
      · simp [hlt]
        omega
    dsimp only
    rw [h, pagePath_outside _ j hz, he]
    have e : Cell.centroid (crossingCentres i ζ) (rowTable n (number n z)) =
        Cell.centroid (crossingCentres i ζ) (row z, rowClockwise z) := by
      simp only [Cell.centroid, rowTable_number, comp_apply]
      rw [Equiv.sum_comp (turnover (rowClockwise z)) fun l =>
        Model.position (crossingCentres i ζ) (row z l)]
    rw [e]
    exact fills_row i b ζ z hz _

/-- **The page is an expansion of each band of a bend**: the spectators are all strands but the
legs, at their points, in the bands of their entries. -/
theorem isLaneExpansion_page :
    IsLaneExpansion a.1 a.2 k s ζ (fun x => pagePath a (flipStage k s) t x.1)
      (fun x => strandLevel a.2 (strandEntry a (flipStage k s) x.1)) (pageExpansion a k s) where
  leg c := by
    have hj : legName a.2 k (s, c) = laneName a.2 (flipStage k s) ((windowFlip a.2 k).pair c) :=
      rfl
    have h := mem_expandStrand_strandEntry a (flipStage k s) (legStrand a k c)
    rw [strandEntry_legStrand] at h
    have hslot : ∀ (b : Bool) (j l : Fin 10) (c : Bool), laneName b j l ≠ .slot c := by
      decide +kernel
    have hone : ∀ z ∈ expandStrand a (flipStage k s) (legName a.2 k (s, c)),
        z = legStrand a k c := fun z hz => by
      rcases mem_expandStrand hz with ⟨c', h', -⟩ | ⟨j, h', rfl⟩ | ⟨r, m, h', -⟩ | ⟨z, r, h', -⟩
      · exact absurd h' (hslot _ _ _ _)
      · rw [hj] at h'
        rw [legStrand, laneName_injective _ _ _ _ h']
      · exact absurd h' (legName_ne_rest a.2 k (s, c) _ _)
      · exact absurd h' (legName_ne_rest a.2 k (s, c) _ _)
    have hp := pairwise_expandStrand a (flipStage k s) (t := t) (legName a.2 k (s, c))
    rw [pageExpansion]
    rcases hl : expandStrand a (flipStage k s) (legName a.2 k (s, c)) with _ | ⟨z, _ | ⟨w, l⟩⟩ <;>
      rw [hl] at h hone hp
    · exact absurd h List.not_mem_nil
    · rw [hone z List.mem_cons_self, List.map_singleton, ← legSplit_inl, Equiv.symm_apply_apply]
    · have := (List.pairwise_cons.1 hp).1 w List.mem_cons_self
      rw [hone z List.mem_cons_self, hone w (List.mem_cons_of_mem _ List.mem_cons_self)] at this
      exact absurd this (lt_irrefl _)
  beside y _ hy u hu := by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hu
    obtain ⟨u, rfl⟩ := (legSplit a k).surjective z
    rw [Equiv.symm_apply_apply]
    rcases u with c | x
    · exact absurd ((strandEntry_of_mem a _ hz).symm.trans (strandEntry_legStrand a k s c)) (hy c)
    · exact ⟨x, rfl, fills_pagePath he _ hz, by rw [← strandEntry_of_mem a _ hz]; rfl⟩
  sorted y _ _ := by
    rw [pageExpansion, List.pairwise_map]
    refine (pairwise_expandStrand a (flipStage k s) (t := t) y).imp fun {u v} h => ?_
    rw [← pagePath_legSplit he, ← pagePath_legSplit he, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    simpa [BendTransfer.across, Coordinates.slant] using h
  covers x := by
    obtain ⟨y, hy, hz⟩ := List.mem_flatMap.1
      (mem_pageRow a (flipStage k s) (perm_outerRow a.2 k s) x.1)
    exact ⟨y, hy, List.mem_map.2 ⟨x.1, hz, (legSplit a k).symm_apply_eq.2 rfl⟩⟩

end DefectTQFT.SurgeryHQFT.OpenBook.Stages

end
