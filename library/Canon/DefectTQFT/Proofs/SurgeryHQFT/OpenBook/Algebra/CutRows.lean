/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.CutFlags
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.CutWindows

/-!
# A crossing anywhere in a row absorbs cuts

The excursions at the slots `i` and `i + 1` act in the window there; the steps in front of it and
behind it keep their cuts.

## Main results

* `DefectTQFT.BookPage.inverseRow_absorbs`: a crossing undone and made again.
* `DefectTQFT.BookPage.directRow_absorbs`: a crossing made and undone.
-/

open CategoryTheory MonoidalCategory TensorCat
open DefectTQFT.BookCells DefectTQFT.NeutralBraiding
open DefectTQFT.BookCells.Run (Absorbs)

noncomputable section

universe w w' v u

namespace DefectTQFT.BookPage

variable {k : Type w} [Field k] {G : Type w'} [Group G] {ι : Type} {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C]
  (S : BraidedGCrossed k G C) (c : ∀ g, (S.grading.component g).FullSubcategory)
  (κ : ∀ g, EdgeCut S (col S c g)) (d : ι → G) (r : Rim G) (obj : ι → C)
  (hobj : ∀ a, S.grading.component 1 (obj a))

omit [MonoidalLinear k C] [IsSpherical C] in
/-- The cuts behind a window are those given. -/
theorem cutTail_congr {last u ut : G} {l : List (Block G ι)} (h : IsRowFrom d r last u ut l)
    {F F' : ℕ → SlotCuts} (e : F = F') :
    cutTail S c κ d r obj hobj F u ut l h = cutTail S c κ d r obj hobj F' u ut l h := by
  rw [e]

omit [Preadditive C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  [IsSpherical C] in
/-- A factorisation of a window stays when the rest of a row follows. -/
theorem absorbs_append {U V W : List C} {a a' : Run U V} (t : Run V W) {R X : C}
    (e : t.obj R = X) {A B : C → C} (g : ∀ Y, A Y ⟶ B Y) (h : ∀ Y, Absorbs Y a a' (g Y)) :
    Absorbs R (a.append t) (a'.append t) (g X) := by
  subst e
  exact (h _).append t

omit [MonoidalLinear k C] [IsSpherical C] in
/-- A factorisation in a row stays when a slot and a gap are in front with the same cuts. -/
theorem cutRest_absorbs_cons {last u ut : G} {s : Block G ι} {l : List (Block G ι)}
    (h : IsRowFrom d r last u ut (s :: l)) {F F' : Cuts} (hg : F'.gap = F.gap)
    (ht : F'.top = F.top)
    (hb : (F'.blocks 0).behindTop = (F.blocks 0).behindTop)
    (hl : (F'.blocks 0).low = (F.blocks 0).low) (hh : (F'.blocks 0).high = (F.blocks 0).high)
    {R X Y : C} {g : Y ⟶ X}
    (hrec : Absorbs R
      (cutRest S c κ d r obj hobj F.tail.gap F.tail.top F.tail.blocks s.leg s.behindTop l
        h.2.2.2)
      (cutRest S c κ d r obj hobj F'.tail.gap F'.tail.top F'.tail.blocks s.leg s.behindTop l
        h.2.2.2) g) :
    Absorbs R (cutRest S c κ d r obj hobj F.gap F.top F.blocks u ut (s :: l) h)
      (cutRest S c κ d r obj hobj F'.gap F'.top F'.blocks u ut (s :: l) h)
      (triangle ((col S c u)ᘁ : C) (col S c s.leg) (col S c s.gap) ◁
        ((triangle ((col S c s.top)ᘁ : C) (col S c s.gap) (col S c ut))ᘁ : C) ◁
          triangle ((col S c s.top)ᘁ : C) (col S c (d s.lab)) (col S c s.behindTop) ◁
            obj s.lab ◁ ((triangle ((col S c s.leg)ᘁ : C) (col S c s.leg) (col S c 1))ᘁ : C) ◁
              g) := by
  simp only [cutRest, cutTail, cutSlot, cutGap]
  rw [hg, ht, hb, hl, hh]
  exact ((((hrec.cons _).cons _).cons _).cons _).cons _

omit [MonoidalLinear k C] [IsSpherical C] in
/-- A factorisation of the window at the front of a row, the cuts behind it kept. -/
theorem cutRest_absorbs_window {last u ut : G} {a b : Block G ι} {l : List (Block G ι)}
    (h : IsRowFrom d r last u ut (a :: b :: l)) {F F' : Cuts}
    (htail : ∀ j, F'.blocks (j + 2) = F.blocks (j + 2)) {R : C} {A B : C → C}
    (g : ∀ Y, A Y ⟶ B Y)
    (hwin : ∀ Y, Absorbs Y
      (h.isWindow.labels.toWindowEdges.run S (fun x => (c x).property)
        (windowCells S c κ obj hobj F.gap F.top (F.blocks 0) (F.blocks 1) h.isWindow)
        (hobj a.lab) (hobj b.lab))
      (h.isWindow.labels.toWindowEdges.run S (fun x => (c x).property)
        (windowCells S c κ obj hobj F'.gap F'.top (F'.blocks 0) (F'.blocks 1) h.isWindow)
        (hobj a.lab) (hobj b.lab)) (g Y)) :
    Absorbs R (cutRest S c κ d r obj hobj F.gap F.top F.blocks u ut (a :: b :: l) h)
      (cutRest S c κ d r obj hobj F'.gap F'.top F'.blocks u ut (a :: b :: l) h)
      (g ((tailRun d r S c obj hobj b.leg b.behindTop l h.2.2.2.2.2.2).obj R)) := by
  rw [cutRest_window, cutRest_window,
    cutTail_congr S c κ d r obj hobj h.2.2.2.2.2.2 (funext htail)]
  exact absorbs_append _ (obj_cutTail S c κ d r obj hobj _ _ _ _ _ R) g hwin

variable (hnd : IsNonDegenerate C)
  (hdim : ∀ g, ∃ a : k, η_ (col S c g) ((col S c g)ᘁ : C) ≫ leftEv (col S c g) = a • 𝟙 (𝟙_ C))

include hnd hdim

/-- **A crossing undone and made again absorbs cuts of a row.** -/
theorem inverseRow_absorbs (R : C) : ∀ (i : ℕ) (u ut last : G) (l : List (Block G ι))
    (h : IsRowFrom d r last u ut l) (_ : i + 1 < l.length) (F : Cuts),
    Absorbs R
      (cutRest S c κ d r obj hobj F.gap F.top F.blocks u ut (crossBlocks d i l last r.bg).1
        h.crossBlocks)
      (cutRest S c κ d r obj hobj (F.clearInverse i).gap (F.clearInverse i).top
        (F.clearInverse i).blocks u ut (crossBlocks d i l last r.bg).1 h.crossBlocks)
      (crossMap S c d obj hobj r R i u ut last l h ≫
        crossMapBack S c d obj hobj r R i u ut last l h)
  | 0, _, _, _, [a, b], h, _, F => by
    refine (cutRest_absorbs_window S c κ d r obj hobj (h.crossBlocks (i := 0))
      (fun j => by simp [Cuts.clearInverse]) (fun Y => windowProgramme S c d obj hobj h.isWindow Y ≫
        windowProgrammeBack S c d obj hobj h.isWindow Y) fun Y => ?_).congr rfl rfl (by simp; rfl)
    simp [Cuts.clearInverse]
    exact inverseWindow_absorbs S c κ obj hobj hnd hdim h.isWindow F.gap F.top (F.blocks 0)
      (F.blocks 1) Y
  | 0, _, _, _, a :: b :: s :: l, h, _, F => by
    refine (cutRest_absorbs_window S c κ d r obj hobj (h.crossBlocks (i := 0))
      (fun j => by simp [Cuts.clearInverse]) (fun Y => windowProgramme S c d obj hobj h.isWindow Y ≫
        windowProgrammeBack S c d obj hobj h.isWindow Y) fun Y => ?_).congr rfl rfl (by simp; rfl)
    simp [Cuts.clearInverse]
    exact inverseWindow_absorbs S c κ obj hobj hnd hdim h.isWindow F.gap F.top (F.blocks 0)
      (F.blocks 1) Y
  | i + 1, u, ut, last, s :: l, h, hl, F => by
    have key := cutRest_absorbs_cons S c κ d r obj hobj (h.crossBlocks (i := i + 1))
      (F := F) (F' := F.clearInverse (i + 1)) (by simp [Cuts.clearInverse]) rfl
      (by simp [Cuts.clearInverse]) (by simp [Cuts.clearInverse]) (by simp [Cuts.clearInverse])
      (Cuts.tail_clearInverse i F ▸
        inverseRow_absorbs R i s.leg s.behindTop last l h.2.2.2 (Nat.lt_of_succ_lt_succ hl) F.tail)
    exact key.congr rfl rfl (by
      simp only [crossMap, crossMapBack, MonoidalCategory.whiskerLeft_comp, eqToHom_refl,
        Category.id_comp, Category.comp_id]
      rfl)

/-- **A crossing made and undone absorbs cuts of a row.** -/
theorem directRow_absorbs (R : C) : ∀ (i : ℕ) (u ut last : G) (l : List (Block G ι))
    (h : IsRowFrom d r last u ut l) (_ : i + 1 < l.length) (F : Cuts),
    Absorbs R
      (cutRest S c κ d r obj hobj (F.clearInverse i).gap (F.clearInverse i).top
        (F.clearInverse i).blocks u ut l h)
      (cutRest S c κ d r obj hobj ((F.clearInverse i).clearDirect i).gap
        ((F.clearInverse i).clearDirect i).top ((F.clearInverse i).clearDirect i).blocks u ut l h)
      (crossMapBack S c d obj hobj r R i u ut last l h ≫
        crossMap S c d obj hobj r R i u ut last l h)
  | 0, _, _, _, [a, b], h, _, F => by
    refine (cutRest_absorbs_window S c κ d r obj hobj h
      (fun j => by simp [Cuts.clearDirect]) (fun Y =>
        windowProgrammeBack S c d obj hobj h.isWindow Y ≫
          windowProgramme S c d obj hobj h.isWindow Y) fun Y => ?_).congr rfl rfl (by simp; rfl)
    simp [Cuts.clearInverse, Cuts.clearDirect]
    exact directWindow_absorbs S c κ obj hobj hnd hdim h.isWindow F.top (F.blocks 0).behindTop
      (F.blocks 1).low (F.blocks 1).high (F.blocks 1).top Y
  | 0, _, _, _, a :: b :: s :: l, h, _, F => by
    refine (cutRest_absorbs_window S c κ d r obj hobj h
      (fun j => by simp [Cuts.clearDirect]) (fun Y =>
        windowProgrammeBack S c d obj hobj h.isWindow Y ≫
          windowProgramme S c d obj hobj h.isWindow Y) fun Y => ?_).congr rfl rfl (by simp; rfl)
    simp [Cuts.clearInverse, Cuts.clearDirect]
    exact directWindow_absorbs S c κ obj hobj hnd hdim h.isWindow F.top (F.blocks 0).behindTop
      (F.blocks 1).low (F.blocks 1).high (F.blocks 1).top Y
  | i + 1, u, ut, last, s :: l, h, hl, F => by
    have hrec := directRow_absorbs R i s.leg s.behindTop last l h.2.2.2
      (Nat.lt_of_succ_lt_succ hl) F.tail
    rw [← Cuts.tail_clearInverse, ← Cuts.tail_clearDirect] at hrec
    have key := cutRest_absorbs_cons S c κ d r obj hobj h
      (F := F.clearInverse (i + 1)) (F' := (F.clearInverse (i + 1)).clearDirect (i + 1)) rfl
      (by simp [Cuts.clearDirect]) (by simp [Cuts.clearDirect, Cuts.clearInverse])
      (by simp [Cuts.clearDirect, Cuts.clearInverse])
      (by simp [Cuts.clearDirect, Cuts.clearInverse]) hrec
    exact key.congr rfl rfl (by
      simp only [crossMap, crossMapBack, MonoidalCategory.whiskerLeft_comp, eqToHom_refl,
        Category.id_comp, Category.comp_id]
      rfl)

end DefectTQFT.BookPage

end
