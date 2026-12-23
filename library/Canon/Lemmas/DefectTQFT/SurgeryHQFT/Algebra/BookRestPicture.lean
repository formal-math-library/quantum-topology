/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Autonomous.LayeredLists
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookPictureRun

/-!
# The picture of the excursions at rest of a page with one slot

A page with one slot has nine objects; in the picture the four at the bottom come first, then the
slot, then the four at the top.  An excursion that keeps clear of the corners is one coupon on two
neighbours.  The other four begin with a coupon at a corner; one of its two outputs stands between
two blocks, on the left between the slot and the top, on the right between the bottom and the slot,
and passes to its partner.  The layered word to the order of the sweep carries each of the six to
coupons and exchanges at the front of what follows.

The nine objects are numbered in the order of the sweep, the two outputs of a corner are `9`, `10`.

## Main definitions

* `DefectTQFT.BookRest.restWord`: from the order of the picture to that of the sweep.
* `DefectTQFT.BookRest.lowRightPicture`, `highLeftPicture`, `sideLeftPicture`, `lowLeftPicture`,
  `sideRightPicture`, `highRightPicture`: the six excursions.

## Main results

* `DefectTQFT.BookRest.sideLeftPicture_sweep` and its five companions: they are the excursions of
  the sweep conjugated by the layered word.
-/

open CategoryTheory MonoidalCategory Autonomous
open DefectTQFT.BookCells

noncomputable section

universe w v u

namespace DefectTQFT.BookRest

/-! ### A coupon between layered reorderings -/

section Layered

variable {L : Type w} {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]
  (o : L → D) {d : L → ℕ} {a b a' b' : L}

/-- A morphism of a pair passes the layered reordering along a word of blocks. -/
theorem pairAct_layerMap (f : o a ⊗ o b ⟶ o a' ⊗ o b') {l m : List (Option L)}
    {u : List (ℕ × Bool)} (h : braidList u l = m)
    (hu : IsLayered d (expandWord (pairE a b) u l) (flatMap' (pairE a b) l) = true)
    (hu' : IsLayered d (expandWord (pairE a' b') u l) (flatMap' (pairE a' b') l) = true)
    (p : LayerPath d (flatMap' (pairE a b) l) (flatMap' (pairE a b) m))
    (p' : LayerPath d (flatMap' (pairE a' b') l) (flatMap' (pairE a' b') m)) :
    pairAct o f l ≫ layerMap o p' = layerMap o p ≫ pairAct o f m := by
  have e : braidList (expandWord (pairE a b) u l) (flatMap' (pairE a b) l) =
      flatMap' (pairE a b) m := by rw [braidList_expandWord, h]
  have e' : braidList (expandWord (pairE a' b') u l) (flatMap' (pairE a' b') l) =
      flatMap' (pairE a' b') m := by rw [braidList_expandWord, h]
  rw [layerMap_eq o p' hu' e', layerMap_eq o p hu e, pairAct_braidTo o f h e e']

/-- A morphism of a pair passes the layered reordering along the word that sorts the blocks,
a pair read at the depth of its first object. -/
theorem pairAct_sorted [DecidableEq L] (f : o a ⊗ o b ⟶ o a' ⊗ o b') (l m : List (Option L))
    (h : let u := sortWord (fun x => x.elim (d a) d) l m
      (IsLayered d (expandWord (pairE a b) u l) (flatMap' (pairE a b) l) &&
        IsLayered d (expandWord (pairE a' b') u l) (flatMap' (pairE a' b') l) &&
        decide (braidList u l = m)) = true)
    (p : LayerPath d (flatMap' (pairE a b) l) (flatMap' (pairE a b) m))
    (p' : LayerPath d (flatMap' (pairE a' b') l) (flatMap' (pairE a' b') m)) :
    pairAct o f l ≫ layerMap o p' = layerMap o p ≫ pairAct o f m := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact pairAct_layerMap o f h.2 h.1.1 h.1.2 p p'

/-- A layered word passes the layered reordering as another one. -/
theorem braidTo_square {l l₁ l₂ m : List L} (q₁ : LayerPath d l₁ m) (p₂ : LayerPath d l l₂)
    {w v : List (ℕ × Bool)} (e : braidList w l = l₁) (e' : braidList v l₂ = m)
    (hw : IsLayered d w l = true) (hv : IsLayered d v l₂ = true) :
    braidTo o w e ≫ layerMap o q₁ = layerMap o p₂ ≫ braidTo o v e' := by
  have p : LayerPath d l l₁ := ⟨w, hw, e⟩
  have p' : LayerPath d l₂ m := ⟨v, hv, e'⟩
  rw [← layerMap_eq o p hw e, ← layerMap_eq o p' hv e', layerMap_trans o p q₁ (p.trans q₁),
    layerMap_trans o p₂ p' (p.trans q₁)]

omit [MonoidalCategory D] [BraidedCategory D] in
/-- Five squares in a column. -/
theorem paste_five {X₀ X₁ X₂ X₃ X₄ X₅ Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ : D} {a₁ : X₀ ⟶ X₁} {a₂ : X₁ ⟶ X₂}
    {a₃ : X₂ ⟶ X₃} {a₄ : X₃ ⟶ X₄} {a₅ : X₄ ⟶ X₅} {b₁ : Y₀ ⟶ Y₁} {b₂ : Y₁ ⟶ Y₂}
    {b₃ : Y₂ ⟶ Y₃} {b₄ : Y₃ ⟶ Y₄} {b₅ : Y₄ ⟶ Y₅} {σ₀ : X₀ ⟶ Y₀} {σ₁ : X₁ ⟶ Y₁} {σ₂ : X₂ ⟶ Y₂}
    {σ₃ : X₃ ⟶ Y₃} {σ₄ : X₄ ⟶ Y₄} {σ₅ : X₅ ⟶ Y₅} (h₁ : a₁ ≫ σ₁ = σ₀ ≫ b₁)
    (h₂ : a₂ ≫ σ₂ = σ₁ ≫ b₂) (h₃ : a₃ ≫ σ₃ = σ₂ ≫ b₃) (h₄ : a₄ ≫ σ₄ = σ₃ ≫ b₄)
    (h₅ : a₅ ≫ σ₅ = σ₄ ≫ b₅) :
    (a₁ ≫ a₂ ≫ a₃ ≫ a₄ ≫ a₅) ≫ σ₅ = σ₀ ≫ b₁ ≫ b₂ ≫ b₃ ≫ b₄ ≫ b₅ :=
  BookPicture.paste_square h₁
    (BookPicture.paste_square h₂ (BookPicture.paste_square h₃ (BookPicture.paste_square h₄ h₅)))

omit [MonoidalCategory D] [BraidedCategory D] in
/-- Composites of five equal morphisms. -/
theorem congr_five {X₀ X₁ X₂ X₃ X₄ X₅ : D} {a₁ b₁ : X₀ ⟶ X₁} {a₂ b₂ : X₁ ⟶ X₂} {a₃ b₃ : X₂ ⟶ X₃}
    {a₄ b₄ : X₃ ⟶ X₄} {a₅ b₅ : X₄ ⟶ X₅} (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) (h₃ : a₃ = b₃)
    (h₄ : a₄ = b₄) (h₅ : a₅ = b₅) :
    a₁ ≫ a₂ ≫ a₃ ≫ a₄ ≫ a₅ = b₁ ≫ b₂ ≫ b₃ ≫ b₄ ≫ b₅ := by
  rw [h₁, h₂, h₃, h₄, h₅]

omit [MonoidalCategory D] [BraidedCategory D] in
/-- A morphism between identities. -/
theorem of_id_id {A B : D} {p q : A ⟶ B} (h : p = 𝟙 A ≫ q ≫ 𝟙 B) : p = q := by
  simpa using h

omit [MonoidalCategory D] [BraidedCategory D] in
/-- A morphism before two identities. -/
theorem of_comp_id {A B : D} {p q : A ⟶ B} (h : p = (q ≫ 𝟙 B) ≫ 𝟙 B) : p = q := by
  simpa using h

omit [MonoidalCategory D] [BraidedCategory D] in
/-- Three morphisms before two identities. -/
theorem of_comp_three {A B B' E : D} {p : A ⟶ E} {q₁ : A ⟶ B} {q₂ : B ⟶ B'} {q₃ : B' ⟶ E}
    (h : p = (q₁ ≫ q₂ ≫ q₃ ≫ 𝟙 E) ≫ 𝟙 E) : p = q₁ ≫ q₂ ≫ q₃ := by
  simpa using h

/-- A word between two orders is the layered reordering. -/
theorem braidTo_eq_layerMap {l m : List L} {w : List (ℕ × Bool)} (e : braidList w l = m)
    (hw : IsLayered d w l = true) (p : LayerPath d l m) : braidTo o w e = layerMap o p :=
  (layerMap_eq o p hw e).symm

/-- A layered reordering passes what happens to factors behind it. -/
theorem layerMap_listWhiskerLeft {l m X Y : List L} (h : LayerPath d l m)
    (g : listObj o X ⟶ listObj o Y) :
    layerMap o (h.append_right X) ≫ listWhiskerLeft o m g =
      listWhiskerLeft o l g ≫ layerMap o (h.append_right Y) := by
  rw [layerMap_append_right o X h, layerMap_append_right o Y h, listWhiskerLeft_eq,
    listWhiskerLeft_eq]
  simp [whisker_exchange_assoc]

end Layered

/-! ### The rows -/

/-- The nine objects in the order of the sweep. -/
def restRow : List (Fin 11) := [0, 1, 2, 3, 4, 5, 6, 7, 8]

/-- The nine objects in the order of the picture. -/
def restPicture : List (Fin 11) := [0, 1, 5, 6, 4, 2, 3, 7, 8]

/-- The word from the order of the picture to that of the sweep. -/
def restWord : List (ℕ × Bool) :=
  [(4, true), (3, true), (2, true), (5, true), (4, true), (3, true), (5, true), (4, true)]

theorem braidList_restWord : braidList restWord restPicture = restRow := by decide +kernel

/-- The depths at an excursion through the left corner, twice the blocks. -/
def leftDepth : Fin 11 → ℕ := ![0, 0, 4, 4, 2, 0, 0, 4, 4, 3, 0]

/-- The depths at an excursion through the right corner, twice the blocks. -/
def rightDepth : Fin 11 → ℕ := ![0, 0, 4, 4, 2, 0, 0, 4, 4, 4, 1]

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D] (o : Fin 11 → D)

/-! ### The excursions with one coupon -/

/-- Below on the right. -/
def lowRightPicture (g : o 5 ⊗ o 6 ⟶ o 5 ⊗ o 6) : listObj o restPicture ⟶ listObj o restPicture :=
  pairAct o g [some 0, some 1, none, some 4, some 2, some 3, some 7, some 8]

/-- Above on the left. -/
def highLeftPicture (g : o 2 ⊗ o 3 ⟶ o 2 ⊗ o 3) : listObj o restPicture ⟶ listObj o restPicture :=
  pairAct o g [some 0, some 1, some 5, some 6, some 4, none, some 7, some 8]

/-! ### The excursions through a corner -/

/-- At the left upper corner: an output passes to stand behind the slot. -/
def sideLeftPicture (fA : o 0 ⊗ o 1 ⟶ o 9 ⊗ o 10) (g : o 9 ⊗ o 2 ⟶ o 9 ⊗ o 2)
    (fB : o 9 ⊗ o 10 ⟶ o 0 ⊗ o 1) : listObj o restPicture ⟶ listObj o restPicture :=
  pairAct o fA [none, some 5, some 6, some 4, some 2, some 3, some 7, some 8] ≫
    braidTo o [(0, false), (1, false), (2, false), (3, false)]
      (m := [10, 5, 6, 4, 9, 2, 3, 7, 8]) rfl ≫
    pairAct o g [some 10, some 5, some 6, some 4, none, some 3, some 7, some 8] ≫
    braidTo o [(3, true), (2, true), (1, true), (0, true)]
      (m := [9, 10, 5, 6, 4, 2, 3, 7, 8]) rfl ≫
    pairAct o fB [none, some 5, some 6, some 4, some 2, some 3, some 7, some 8]

/-- Below on the left: an output passes to stand in front of the slot. -/
def lowLeftPicture (fA : o 0 ⊗ o 1 ⟶ o 9 ⊗ o 10) (g : o 10 ⊗ o 5 ⟶ o 10 ⊗ o 5)
    (fB : o 9 ⊗ o 10 ⟶ o 0 ⊗ o 1) : listObj o restPicture ⟶ listObj o restPicture :=
  pairAct o fA [none, some 5, some 6, some 4, some 2, some 3, some 7, some 8] ≫
    braidTo o [(0, false), (1, false), (2, false)]
      (m := [10, 5, 6, 9, 4, 2, 3, 7, 8]) rfl ≫
    pairAct o g [none, some 6, some 9, some 4, some 2, some 3, some 7, some 8] ≫
    braidTo o [(2, true), (1, true), (0, true)]
      (m := [9, 10, 5, 6, 4, 2, 3, 7, 8]) rfl ≫
    pairAct o fB [none, some 5, some 6, some 4, some 2, some 3, some 7, some 8]

/-- At the right lower corner: an output passes to stand in front of the slot. -/
def sideRightPicture (fA : o 7 ⊗ o 8 ⟶ o 9 ⊗ o 10) (g : o 6 ⊗ o 10 ⟶ o 6 ⊗ o 10)
    (fB : o 9 ⊗ o 10 ⟶ o 7 ⊗ o 8) : listObj o restPicture ⟶ listObj o restPicture :=
  pairAct o fA [some 0, some 1, some 5, some 6, some 4, some 2, some 3, none] ≫
    braidTo o [(7, false), (6, false), (5, false), (4, false)]
      (m := [0, 1, 5, 6, 10, 4, 2, 3, 9]) rfl ≫
    pairAct o g [some 0, some 1, some 5, none, some 4, some 2, some 3, some 9] ≫
    braidTo o [(4, true), (5, true), (6, true), (7, true)]
      (m := [0, 1, 5, 6, 4, 2, 3, 9, 10]) rfl ≫
    pairAct o fB [some 0, some 1, some 5, some 6, some 4, some 2, some 3, none]

/-- Above on the right: an output passes to stand behind the slot. -/
def highRightPicture (fA : o 7 ⊗ o 8 ⟶ o 9 ⊗ o 10) (g : o 3 ⊗ o 9 ⟶ o 3 ⊗ o 9)
    (fB : o 9 ⊗ o 10 ⟶ o 7 ⊗ o 8) : listObj o restPicture ⟶ listObj o restPicture :=
  pairAct o fA [some 0, some 1, some 5, some 6, some 4, some 2, some 3, none] ≫
    braidTo o [(7, false), (6, false), (5, false)]
      (m := [0, 1, 5, 6, 4, 10, 2, 3, 9]) rfl ≫
    pairAct o g [some 0, some 1, some 5, some 6, some 4, some 10, some 2, none] ≫
    braidTo o [(5, true), (6, true), (7, true)]
      (m := [0, 1, 5, 6, 4, 2, 3, 9, 10]) rfl ≫
    pairAct o fB [some 0, some 1, some 5, some 6, some 4, some 2, some 3, none]

/-! ### In the order of the sweep -/

/-- The layered path from one order to another along the word that sorts it. -/
theorem layerPath_sortWord (d : Fin 11 → ℕ) {l m : List (Fin 11)}
    (h : (IsLayered d (sortWord d l m) l && decide (braidList (sortWord d l m) l = m)) = true) :
    LayerPath d l m := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨_, h.1, h.2⟩

/-- Below on the right, in the order of the sweep. -/
theorem lowRightPicture_sweep (g : o 5 ⊗ o 6 ⟶ o 5 ⊗ o 6) :
    lowRightPicture o g ≫ braidTo o restWord braidList_restWord =
      braidTo o restWord braidList_restWord ≫
        o 0 ◁ o 1 ◁ o 2 ◁ o 3 ◁ o 4 ◁ couponFront g (listObj o [7, 8]) := by
  have p := layerPath_sortWord leftDepth (l := restPicture) (m := restRow) (by decide +kernel)
  rw [braidTo_eq_layerMap o _ (by decide +kernel) p]
  refine (pairAct_sorted o g [some 0, some 1, none, some 4, some 2, some 3, some 7, some 8]
    [some 0, some 1, some 2, some 3, some 4, none, some 7, some 8] (by decide +kernel) p p).trans
      (congrArg (_ ≫ ·) (of_id_id (pairAct_map o g [0, 1, 2, 3, 4] [7, 8] rfl rfl)))

/-- Above on the left, in the order of the sweep. -/
theorem highLeftPicture_sweep (g : o 2 ⊗ o 3 ⟶ o 2 ⊗ o 3) :
    highLeftPicture o g ≫ braidTo o restWord braidList_restWord =
      braidTo o restWord braidList_restWord ≫
        o 0 ◁ o 1 ◁ couponFront g (listObj o [4, 5, 6, 7, 8]) := by
  have p := layerPath_sortWord leftDepth (l := restPicture) (m := restRow) (by decide +kernel)
  rw [braidTo_eq_layerMap o _ (by decide +kernel) p]
  refine (pairAct_sorted o g [some 0, some 1, some 5, some 6, some 4, none, some 7, some 8]
    [some 0, some 1, none, some 4, some 5, some 6, some 7, some 8] (by decide +kernel) p p).trans
      (congrArg (_ ≫ ·) (of_id_id (pairAct_map o g [0, 1] [4, 5, 6, 7, 8] rfl rfl)))

/-- At the left upper corner, in the order of the sweep. -/
theorem sideLeftPicture_sweep (fA : o 0 ⊗ o 1 ⟶ o 9 ⊗ o 10) (g : o 9 ⊗ o 2 ⟶ o 9 ⊗ o 2)
    (fB : o 9 ⊗ o 10 ⟶ o 0 ⊗ o 1) :
    sideLeftPicture o fA g fB ≫ braidTo o restWord braidList_restWord =
      braidTo o restWord braidList_restWord ≫
        (couponFront fA _ ≫
          o 9 ◁ swapFront (NeutralBraiding.ofBraided D) (A := o 10) trivial (o 2) _ ≫
          couponFront g _ ≫
          o 9 ◁ swapFrontInv (NeutralBraiding.ofBraided D) (A := o 10) trivial (o 2) _ ≫
          couponFront fB (listObj o [2, 3, 4, 5, 6, 7, 8])) := by
  have p₀ := layerPath_sortWord leftDepth (l := restPicture) (m := restRow) (by decide +kernel)
  have p₁ := layerPath_sortWord leftDepth (l := [9, 10, 5, 6, 4, 2, 3, 7, 8])
    (m := [9, 10, 2, 3, 4, 5, 6, 7, 8]) (by decide +kernel)
  have p₂ := layerPath_sortWord leftDepth (l := [10, 5, 6, 4, 9, 2, 3, 7, 8])
    (m := [9, 2, 10, 3, 4, 5, 6, 7, 8]) (by decide +kernel)
  rw [braidTo_eq_layerMap o _ (by decide +kernel) p₀]
  refine (paste_five
    (pairAct_sorted o fA [none, some 5, some 6, some 4, some 2, some 3, some 7, some 8]
      [none, some 2, some 3, some 4, some 5, some 6, some 7, some 8] (by decide +kernel) p₀ p₁)
    (braidTo_square o p₂ p₁ rfl (v := [(1, true)]) rfl (by decide +kernel) (by decide +kernel))
    (pairAct_sorted o g [some 10, some 5, some 6, some 4, none, some 3, some 7, some 8]
      [none, some 10, some 3, some 4, some 5, some 6, some 7, some 8] (by decide +kernel) p₂ p₂)
    (braidTo_square o p₁ p₂ rfl (v := [(1, false)]) rfl (by decide +kernel) (by decide +kernel))
    (pairAct_sorted o fB [none, some 5, some 6, some 4, some 2, some 3, some 7, some 8]
      [none, some 2, some 3, some 4, some 5, some 6, some 7, some 8] (by decide +kernel)
      p₁ p₀)).trans (congrArg (_ ≫ ·) ?_)
  exact congr_five (of_id_id (pairAct_map o fA [] [2, 3, 4, 5, 6, 7, 8] rfl rfl))
    (of_comp_id rfl) (of_id_id (pairAct_map o g [] [10, 3, 4, 5, 6, 7, 8] rfl rfl))
    (of_comp_id rfl) (of_id_id (pairAct_map o fB [] [2, 3, 4, 5, 6, 7, 8] rfl rfl))

/-- Below on the left, in the order of the sweep. -/
theorem lowLeftPicture_sweep (fA : o 0 ⊗ o 1 ⟶ o 9 ⊗ o 10) (g : o 10 ⊗ o 5 ⟶ o 10 ⊗ o 5)
    (fB : o 9 ⊗ o 10 ⟶ o 0 ⊗ o 1) :
    lowLeftPicture o fA g fB ≫ braidTo o restWord braidList_restWord =
      braidTo o restWord braidList_restWord ≫
        (couponFront fA _ ≫
          (o 9 ◁ swapFront (NeutralBraiding.ofBraided D) (A := o 10) trivial (o 2) _ ≫
            o 9 ◁ o 2 ◁ swapFront (NeutralBraiding.ofBraided D) (A := o 10) trivial (o 3) _ ≫
            o 9 ◁ o 2 ◁ o 3 ◁ swapFront (NeutralBraiding.ofBraided D) (A := o 10) trivial (o 4) _) ≫
          o 9 ◁ o 2 ◁ o 3 ◁ o 4 ◁ couponFront g _ ≫
          (o 9 ◁ o 2 ◁ o 3 ◁ swapFrontInv (NeutralBraiding.ofBraided D) (A := o 10)
              trivial (o 4) _ ≫
            o 9 ◁ o 2 ◁ swapFrontInv (NeutralBraiding.ofBraided D) (A := o 10) trivial (o 3) _ ≫
            o 9 ◁ swapFrontInv (NeutralBraiding.ofBraided D) (A := o 10) trivial (o 2) _) ≫
          couponFront fB (listObj o [2, 3, 4, 5, 6, 7, 8])) := by
  have p₀ := layerPath_sortWord leftDepth (l := restPicture) (m := restRow) (by decide +kernel)
  have p₁ := layerPath_sortWord leftDepth (l := [9, 10, 5, 6, 4, 2, 3, 7, 8])
    (m := [9, 10, 2, 3, 4, 5, 6, 7, 8]) (by decide +kernel)
  have p₂ := layerPath_sortWord leftDepth (l := [10, 5, 6, 9, 4, 2, 3, 7, 8])
    (m := [9, 2, 3, 4, 10, 5, 6, 7, 8]) (by decide +kernel)
  rw [braidTo_eq_layerMap o _ (by decide +kernel) p₀]
  refine (paste_five
    (pairAct_sorted o fA [none, some 5, some 6, some 4, some 2, some 3, some 7, some 8]
      [none, some 2, some 3, some 4, some 5, some 6, some 7, some 8] (by decide +kernel) p₀ p₁)
    (braidTo_square o p₂ p₁ rfl (v := [(1, true), (2, true), (3, true)]) rfl (by decide +kernel)
      (by decide +kernel))
    (pairAct_sorted o g [none, some 6, some 9, some 4, some 2, some 3, some 7, some 8]
      [some 9, some 2, some 3, some 4, none, some 6, some 7, some 8] (by decide +kernel) p₂ p₂)
    (braidTo_square o p₁ p₂ rfl (v := [(3, false), (2, false), (1, false)]) rfl (by decide +kernel)
      (by decide +kernel))
    (pairAct_sorted o fB [none, some 5, some 6, some 4, some 2, some 3, some 7, some 8]
      [none, some 2, some 3, some 4, some 5, some 6, some 7, some 8] (by decide +kernel)
      p₁ p₀)).trans (congrArg (_ ≫ ·) ?_)
  exact congr_five (of_id_id (pairAct_map o fA [] [2, 3, 4, 5, 6, 7, 8] rfl rfl))
    (of_comp_three rfl) (of_id_id (pairAct_map o g [9, 2, 3, 4] [6, 7, 8] rfl rfl))
    (of_comp_three rfl) (of_id_id (pairAct_map o fB [] [2, 3, 4, 5, 6, 7, 8] rfl rfl))

/-- At the right lower corner, in the order of the sweep. -/
theorem sideRightPicture_sweep (fA : o 7 ⊗ o 8 ⟶ o 9 ⊗ o 10) (g : o 6 ⊗ o 10 ⟶ o 6 ⊗ o 10)
    (fB : o 9 ⊗ o 10 ⟶ o 7 ⊗ o 8) :
    sideRightPicture o fA g fB ≫ braidTo o restWord braidList_restWord =
      braidTo o restWord braidList_restWord ≫
        (o 0 ◁ o 1 ◁ o 2 ◁ o 3 ◁ o 4 ◁ o 5 ◁ o 6 ◁ couponFront fA _ ≫
          o 0 ◁ o 1 ◁ o 2 ◁ o 3 ◁ o 4 ◁ o 5 ◁ o 6 ◁
            swapFrontInv (NeutralBraiding.ofBraided D) (A := o 10) trivial (o 9) _ ≫
          o 0 ◁ o 1 ◁ o 2 ◁ o 3 ◁ o 4 ◁ o 5 ◁ couponFront g _ ≫
          o 0 ◁ o 1 ◁ o 2 ◁ o 3 ◁ o 4 ◁ o 5 ◁ o 6 ◁
            swapFront (NeutralBraiding.ofBraided D) (A := o 10) trivial (o 9) _ ≫
          o 0 ◁ o 1 ◁ o 2 ◁ o 3 ◁ o 4 ◁ o 5 ◁ o 6 ◁ couponFront fB (listObj o [])) := by
  have p₀ := layerPath_sortWord rightDepth (l := restPicture) (m := restRow) (by decide +kernel)
  have p₁ := layerPath_sortWord rightDepth (l := [0, 1, 5, 6, 4, 2, 3, 9, 10])
    (m := [0, 1, 2, 3, 4, 5, 6, 9, 10]) (by decide +kernel)
  have p₂ := layerPath_sortWord rightDepth (l := [0, 1, 5, 6, 10, 4, 2, 3, 9])
    (m := [0, 1, 2, 3, 4, 5, 6, 10, 9]) (by decide +kernel)
  rw [braidTo_eq_layerMap o _ (by decide +kernel) p₀]
  refine (paste_five
    (pairAct_sorted o fA [some 0, some 1, some 5, some 6, some 4, some 2, some 3, none]
      [some 0, some 1, some 2, some 3, some 4, some 5, some 6, none] (by decide +kernel) p₀ p₁)
    (braidTo_square o p₂ p₁ rfl (v := [(7, false)]) rfl (by decide +kernel) (by decide +kernel))
    (pairAct_sorted o g [some 0, some 1, some 5, none, some 4, some 2, some 3, some 9]
      [some 0, some 1, some 2, some 3, some 4, some 5, none, some 9] (by decide +kernel) p₂ p₂)
    (braidTo_square o p₁ p₂ rfl (v := [(7, true)]) rfl (by decide +kernel) (by decide +kernel))
    (pairAct_sorted o fB [some 0, some 1, some 5, some 6, some 4, some 2, some 3, none]
      [some 0, some 1, some 2, some 3, some 4, some 5, some 6, none] (by decide +kernel)
      p₁ p₀)).trans (congrArg (_ ≫ ·) ?_)
  exact congr_five (of_id_id (pairAct_map o fA [0, 1, 2, 3, 4, 5, 6] [] rfl rfl))
    (of_comp_id rfl) (of_id_id (pairAct_map o g [0, 1, 2, 3, 4, 5] [9] rfl rfl))
    (of_comp_id rfl) (of_id_id (pairAct_map o fB [0, 1, 2, 3, 4, 5, 6] [] rfl rfl))

/-- Above on the right, in the order of the sweep. -/
theorem highRightPicture_sweep (fA : o 7 ⊗ o 8 ⟶ o 9 ⊗ o 10) (g : o 3 ⊗ o 9 ⟶ o 3 ⊗ o 9)
    (fB : o 9 ⊗ o 10 ⟶ o 7 ⊗ o 8) :
    highRightPicture o fA g fB ≫ braidTo o restWord braidList_restWord =
      braidTo o restWord braidList_restWord ≫
        (o 0 ◁ o 1 ◁ o 2 ◁ o 3 ◁ o 4 ◁ o 5 ◁ o 6 ◁ couponFront fA _ ≫
          (o 0 ◁ o 1 ◁ o 2 ◁ o 3 ◁ o 4 ◁ o 5 ◁
              swapFront (NeutralBraiding.ofBraided D) (A := o 6) trivial (o 9) _ ≫
            o 0 ◁ o 1 ◁ o 2 ◁ o 3 ◁ o 4 ◁
              swapFront (NeutralBraiding.ofBraided D) (A := o 5) trivial (o 9) _ ≫
            o 0 ◁ o 1 ◁ o 2 ◁ o 3 ◁
              swapFront (NeutralBraiding.ofBraided D) (A := o 4) trivial (o 9) _) ≫
          o 0 ◁ o 1 ◁ o 2 ◁ couponFront g _ ≫
          (o 0 ◁ o 1 ◁ o 2 ◁ o 3 ◁
              swapFrontInv (NeutralBraiding.ofBraided D) (A := o 4) trivial (o 9) _ ≫
            o 0 ◁ o 1 ◁ o 2 ◁ o 3 ◁ o 4 ◁
              swapFrontInv (NeutralBraiding.ofBraided D) (A := o 5) trivial (o 9) _ ≫
            o 0 ◁ o 1 ◁ o 2 ◁ o 3 ◁ o 4 ◁ o 5 ◁
              swapFrontInv (NeutralBraiding.ofBraided D) (A := o 6) trivial (o 9) _) ≫
          o 0 ◁ o 1 ◁ o 2 ◁ o 3 ◁ o 4 ◁ o 5 ◁ o 6 ◁ couponFront fB (listObj o [])) := by
  have p₀ := layerPath_sortWord rightDepth (l := restPicture) (m := restRow) (by decide +kernel)
  have p₁ := layerPath_sortWord rightDepth (l := [0, 1, 5, 6, 4, 2, 3, 9, 10])
    (m := [0, 1, 2, 3, 4, 5, 6, 9, 10]) (by decide +kernel)
  have p₂ := layerPath_sortWord rightDepth (l := [0, 1, 5, 6, 4, 10, 2, 3, 9])
    (m := [0, 1, 2, 3, 9, 4, 5, 6, 10]) (by decide +kernel)
  rw [braidTo_eq_layerMap o _ (by decide +kernel) p₀]
  refine (paste_five
    (pairAct_sorted o fA [some 0, some 1, some 5, some 6, some 4, some 2, some 3, none]
      [some 0, some 1, some 2, some 3, some 4, some 5, some 6, none] (by decide +kernel) p₀ p₁)
    (braidTo_square o p₂ p₁ rfl (v := [(6, true), (5, true), (4, true)]) rfl (by decide +kernel)
      (by decide +kernel))
    (pairAct_sorted o g [some 0, some 1, some 5, some 6, some 4, some 10, some 2, none]
      [some 0, some 1, some 2, none, some 4, some 5, some 6, some 10] (by decide +kernel) p₂ p₂)
    (braidTo_square o p₁ p₂ rfl (v := [(4, false), (5, false), (6, false)]) rfl (by decide +kernel)
      (by decide +kernel))
    (pairAct_sorted o fB [some 0, some 1, some 5, some 6, some 4, some 2, some 3, none]
      [some 0, some 1, some 2, some 3, some 4, some 5, some 6, none] (by decide +kernel)
      p₁ p₀)).trans (congrArg (_ ≫ ·) ?_)
  exact congr_five (of_id_id (pairAct_map o fA [0, 1, 2, 3, 4, 5, 6] [] rfl rfl))
    (of_comp_three rfl) (of_id_id (pairAct_map o g [0, 1, 2] [4, 5, 6, 10] rfl rfl))
    (of_comp_three rfl) (of_id_id (pairAct_map o fB [0, 1, 2, 3, 4, 5, 6] [] rfl rfl))

end DefectTQFT.BookRest

end
