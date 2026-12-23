/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.BookMap
import Canon.Lemmas.DefectTQFT.GModular.Neutral
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookPictureRow

/-!
# The picture of a crossing on a page

The objects of a page stand in three blocks, the bottom triangles, the slots and the top
triangles; in the front picture the blocks follow each other, the first in front and the last at
the back, and each keeps the order of the sweep.  The layered braid to the order of the sweep
carries the picture of a letter, with the other objects of each block on the two sides of the
window, to the crossing of the page, and the picture run backwards to the crossing run backwards.

## Main definitions

* `DefectTQFT.BookPage.pageLabels`: the objects of a page with their blocks.
* `DefectTQFT.BookPage.pageBraid`: the layered braid from the picture to the sweep.
* `DefectTQFT.BookPage.crossPicture`, `crossPictureBack`: the pictures of a crossing.

## Main results

* `DefectTQFT.BookPage.crossPicture_crossPage`, `crossPictureBack_crossPageBack`: they are the
  crossings of the page conjugated by the layered braid.
-/

open CategoryTheory MonoidalCategory TensorCat Autonomous
open DefectTQFT.BookCells DefectTQFT.NeutralBraiding DefectTQFT.BookPicture

noncomputable section

universe w w' v u

namespace DefectTQFT.BookPage

variable {k : Type w} [Field k] {G : Type w'} [Group G] {ι : Type}

/-- The other triangles of each of the nine tetrahedra have product degrees. -/
theorem crossTetra_faces {d : ι → G} {u ut : G} {a b : Block G ι} {g q qt : G}
    (h : IsWindow d u ut a b g q qt) (m : Fin 9) :
    let t := crossTetra d u ut a b g q qt m
    t.g03 = t.g02 * t.g23 ∧ t.g13 = t.g12 * t.g23 := by
  have hd := h.crossGap_mul
  fin_cases m
  · exact ⟨eq_mul_inv_of_mul_eq h.middle_leg.symm, (mul_inv_cancel _).symm⟩
  · exact ⟨h.left_slot, h.middle_top⟩
  · refine ⟨h.left_top, ?_⟩
    show b.top = (crossGap d a b)⁻¹ * a.gap * ut
    rw [mul_assoc, ← h.left_top, h.left_slot, hd, h.middle_top]
    group
  · exact ⟨eq_mul_inv_of_mul_eq h.middle_leg.symm, h.crossNext_mul⟩
  · exact ⟨eq_mul_inv_of_mul_eq hd.symm, (mul_inv_cancel _).symm⟩
  · exact ⟨h.right_top, rfl⟩
  · refine ⟨?_, rfl⟩
    show d a.lab * (b.gap⁻¹ * b.behindTop) = crossGap d a b * b.behindTop
    rw [hd]
    group
  · refine ⟨?_, ?_⟩
    · show u = crossLeg d a b * ((crossGap d a b)⁻¹ * a.gap)
      rw [h.left_leg, crossGap]
      group
    · exact (mul_inv_cancel_left _ _).symm
  · exact ⟨(mul_one _).symm, (mul_one _).symm⟩

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]
  (S : BraidedGCrossed k G C) (c : ∀ g, (S.grading.component g).FullSubcategory)

/-- An object of a page with its block. -/
abbrev PageLabel : Type u :=
  Fin 3 × (S.grading.component 1).FullSubcategory

/-- The object of a label. -/
abbrev labelObj (x : PageLabel S) : (S.grading.component 1).FullSubcategory := x.2

/-- The depth of a label is its block. -/
abbrev labelDepth (x : PageLabel S) : ℕ := x.1.val

/-- A falling triangle. -/
abbrev fallColour {a b e : G} (h : e = a * b) : (S.grading.component 1).FullSubcategory :=
  ⟨triangle ((col S c e)ᘁ) (col S c a) (col S c b), face_mem S c h⟩

/-- A rising triangle. -/
abbrev riseColour {a b e : G} (h : e = a * b) : (S.grading.component 1).FullSubcategory :=
  ⟨((triangle ((col S c e)ᘁ) (col S c a) (col S c b))ᘁ : C), faceDual_mem S c h⟩

/-- The triangle without the corner `2` of a tetrahedron has product degrees. -/
theorem g03_eq {T : Tetra G} (h : T.g02 = T.g01 * T.g12)
    (h' : T.g03 = T.g02 * T.g23 ∧ T.g13 = T.g12 * T.g23) : T.g03 = T.g01 * T.g13 := by
  rw [h'.1, h, h'.2, mul_assoc]

variable (d : ι → G) (obj : ι → C) (hobj : ∀ a, S.grading.component 1 (obj a))

/-- The objects of the strands of a window. -/
def windowColour {u ut : G} {a b : Block G ι} {g q qt : G} (h : IsWindow d u ut a b g q qt) :
    Strand → (S.grading.component 1).FullSubcategory :=
  let f := crossTetra_face h
  let f' := crossTetra_faces h
  fun
  | .rest _ _ => 𝟙_ _
  | .slot false => ⟨obj a.lab, hobj a.lab⟩
  | .slot true => ⟨obj b.lab, hobj b.lab⟩
  | .old 0 => fallColour S c h.left_leg
  | .old 1 => riseColour S c h.left_top
  | .old 2 => riseColour S c (mul_one a.leg).symm
  | .old 3 => fallColour S c h.left_slot
  | .old 4 => fallColour S c h.middle_leg
  | .old 5 => riseColour S c h.middle_top
  | .old 6 => riseColour S c (mul_one b.leg).symm
  | .old 7 => fallColour S c h.right_slot
  | .old 8 => fallColour S c h.right_leg
  | .old 9 => riseColour S c h.right_top
  | .new 0 false => fallColour S c (f' 0).2
  | .new 0 true => riseColour S c (f' 0).1
  | .new 1 false => riseColour S c (f 1)
  | .new 1 true => fallColour S c (g03_eq (f 1) (f' 1))
  | .new 2 false => riseColour S c (f' 2).2
  | .new 2 true => fallColour S c (f 2)
  | .new 3 false => fallColour S c (f 3)
  | .new 3 true => riseColour S c (f' 3).2
  | .new 4 false => fallColour S c (f' 4).1
  | .new 4 true => riseColour S c (g03_eq (f 4) (f' 4))
  | .new 5 false => riseColour S c (f' 5).2
  | .new 5 true => riseColour S c (g03_eq (f 5) (f' 5))
  | .new 6 false => fallColour S c (g03_eq (f 6) (f' 6))
  | .new 6 true => riseColour S c (f' 6).1
  | .new 7 false => fallColour S c (f 7)
  | .new 7 true => fallColour S c (f' 7).1
  | .new 8 false => riseColour S c (f' 8).1
  | .new 8 true => fallColour S c (g03_eq (f 8) (f' 8))

theorem blockDepth_lt (s : Strand) : blockDepth s < 3 := by
  rcases s with ⟨b, r⟩ | b | n | ⟨m, b⟩ <;> simp only [blockDepth]
  · exact b.isLt
  · decide
  · omega
  · split <;> decide

/-- The strands of a window as labels: their blocks are those before and after the letter. -/
def windowLabel {u ut : G} {a b : Block G ι} {g q qt : G} (h : IsWindow d u ut a b g q qt)
    (s : Strand) : PageLabel S :=
  (⟨blockDepth s, blockDepth_lt s⟩, windowColour S c d obj hobj h s)

/-! ### The objects of a page with their blocks -/

variable (r : Rim G)

/-- The two triangles of a gap. -/
abbrev gapLabels {u g m ut mt : G} (h : u = m * g) (h' : mt = g * ut) : List (PageLabel S) :=
  [(0, fallColour S c h), (2, riseColour S c h')]

/-- The two triangles and the object of a slot. -/
abbrev slotLabels (s : Block G ι) (h : s.top = d s.lab * s.behindTop) : List (PageLabel S) :=
  [(2, fallColour S c h), (1, ⟨obj s.lab, hobj s.lab⟩), (0, riseColour S c (mul_one s.leg).symm)]

variable {d r} in
/-- The objects after the first gap of the remaining slots. -/
def tailLabels {last : G} : ∀ (u ut : G) (l : List (Block G ι)),
    IsRowFrom d r last u ut l → List (PageLabel S)
  | _, _, [], h => [(2, fallColour S c h.2.2)]
  | _, _, s :: l, h => slotLabels S c d obj hobj s h.2.2.1 ++
      gapLabels S c h.2.2.2.gap_eq h.2.2.2.top_eq ++ tailLabels s.leg s.behindTop l h.2.2.2

variable {d r} in
/-- The objects of the remaining row. -/
def restLabels {last : G} (u ut : G) (l : List (Block G ι)) (h : IsRowFrom d r last u ut l) :
    List (PageLabel S) :=
  gapLabels S c h.gap_eq h.top_eq ++ tailLabels S c obj hobj u ut l h

/-- **The objects of a page with their blocks**, in the order of the sweep. -/
def pageLabels (R : Row G ι) (h : IsRow d r R) : List (PageLabel S) :=
  (0, riseColour S c h.1) :: restLabels S c obj hobj r.bw r.wt R.blocks h.2

variable {d r} in
theorem obj_tailLabels {last : G} : ∀ (u ut : G) (l : List (Block G ι))
    (h : IsRowFrom d r last u ut l),
    (listObj (labelObj S) (tailLabels S c obj hobj u ut l h)).obj =
      (tailRun d r S c obj hobj u ut l h).obj (𝟙_ C)
  | _, _, [], _ => rfl
  | _, _, s :: l, h =>
    congrArg (fun z : C => _ ⊗ (_ ⊗ (_ ⊗ (_ ⊗ (_ ⊗ z)))))
      (obj_tailLabels s.leg s.behindTop l h.2.2.2)

variable {d r} in
theorem obj_restLabels {last : G} (u ut : G) (l : List (Block G ι))
    (h : IsRowFrom d r last u ut l) :
    (listObj (labelObj S) (restLabels S c obj hobj u ut l h)).obj =
      (restRun S c d obj hobj r u ut l h).obj (𝟙_ C) :=
  congrArg (fun z : C => _ ⊗ (_ ⊗ z)) (obj_tailLabels S c obj hobj u ut l h)

theorem obj_pageLabels (R : Row G ι) (h : IsRow d r R) :
    (listObj (labelObj S) (pageLabels S c d obj hobj r R h)).obj =
      pageObj d r S c obj hobj R h :=
  congrArg (fun z : C => _ ⊗ z) (obj_restLabels S c obj hobj r.bw r.wt R.blocks h.2)

/-! ### The picture order -/

/-- The labels in the order of the picture: the three blocks in turn. -/
abbrev blockList (l : List (PageLabel S)) : List (PageLabel S) :=
  l.filter (fun x => labelDepth S x == 0) ++ (l.filter (fun x => labelDepth S x == 1) ++
    l.filter (fun x => labelDepth S x == 2))

omit [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- The picture order is joined with the order of the sweep. -/
theorem layerPath_blockList (l : List (PageLabel S)) :
    LayerPath (labelDepth S) (blockList S l) l := by
  simpa [BookPicture.segment] using layerPath_segments (d := labelDepth S) (pre := l) (post := [])
    false
    fun x _ => x.1.isLt

/-- **The layered braid from the picture order of a page to the order of the sweep.** -/
def pageBraid (R : Row G ι) (h : IsRow d r R) :
    (listObj (labelObj S) (blockList S (pageLabels S c d obj hobj r R h))).obj ⟶
      pageObj d r S c obj hobj R h :=
  letI := GModular.neutralBraided S
  (layerMap (labelObj S) (layerPath_blockList S (pageLabels S c d obj hobj r R h))).hom ≫
    eqToHom (obj_pageLabels S c d obj hobj r R h)

/-- The layered braid of a page is invertible. -/
instance isIso_pageBraid (R : Row G ι) (h : IsRow d r R) :
    IsIso (pageBraid S c d obj hobj r R h) := by
  let _ := GModular.neutralBraided S
  exact inferInstanceAs (IsIso ((S.grading.component 1).ι.map (layerMap (labelObj S)
    (layerPath_blockList S (pageLabels S c d obj hobj r R h))) ≫ eqToHom _))

/-! ### One window -/

section Window

variable {d} {u ut : G} {a b : Block G ι} {g q qt : G} (pre post : List (PageLabel S))
  (h : IsWindow d u ut a b g q qt)

omit [PivotalCategoryB C] in
theorem flatMap_startRow :
    flatMap' (rowLabels (labelDepth S) pre post (windowLabel S c d obj hobj h)) startRow =
      blockList S (pre ++ (windowStart.map (windowLabel S c d obj hobj h) ++ post)) := by
  simp [flatMap', startRow, strands, rowLabels, BookPicture.segment, windowStart, windowLabel,
    blockDepth, blockList, labelDepth]

omit [PivotalCategoryB C] in
theorem flatMap_letterRow :
    flatMap' (rowLabels (labelDepth S) pre post (windowLabel S c d obj hobj h)) (letterRow 8) =
      blockList S (pre ++ (windowEnd.map (windowLabel S c d obj hobj h) ++ post)) := by
  simp [flatMap', letterRow, strands, rowLabels, BookPicture.segment, windowEnd, windowLabel,
    blockDepth, blockList, labelDepth]

/-- The window before the letter as a row of strands. -/
def startIso : listObj (BookPicture.rowObj (labelObj S) (labelDepth S) pre post
      (windowLabel S c d obj hobj h)) startRow ≅
    listObj (labelObj S)
      (blockList S (pre ++ (windowStart.map (windowLabel S c d obj hobj h) ++ post))) :=
  spreadIso (labelObj S) (labelDepth S) pre post _ startRow ≪≫
    castIso (labelObj S) (flatMap_startRow S c obj hobj pre post h)

/-- The window after the letter as a row of strands. -/
def endIso : listObj (BookPicture.rowObj (labelObj S) (labelDepth S) pre post
      (windowLabel S c d obj hobj h)) (letterRow 8) ≅
    listObj (labelObj S)
      (blockList S (pre ++ (windowEnd.map (windowLabel S c d obj hobj h) ++ post))) :=
  spreadIso (labelObj S) (labelDepth S) pre post _ (letterRow 8) ≪≫
    castIso (labelObj S) (flatMap_letterRow S c obj hobj pre post h)

/-- **The picture of a letter between the other objects of a page.** -/
def windowPicture :
    listObj (labelObj S)
        (blockList S (pre ++ (windowEnd.map (windowLabel S c d obj hobj h) ++ post))) ⟶
      listObj (labelObj S)
        (blockList S (pre ++ (windowStart.map (windowLabel S c d obj hobj h) ++ post))) :=
  letI := GModular.neutralBraided S
  let t := crossTetra d u ut a b g q qt
  let f := crossTetra_face h
  (endIso S c obj hobj pre post h).inv ≫
    letterPicture _ (ObjectProperty.homMk (positiveSaddleTurned S c (t 0) (f 0)))
      (ObjectProperty.homMk (positiveSaddle S c (t 1) (f 1)))
      (ObjectProperty.homMk (negativeLeft S c (t 2) (f 2)))
      (ObjectProperty.homMk (negativeLeft S c (t 3) (f 3)))
      (ObjectProperty.homMk (negativeRight S c (t 4) (f 4)))
      (ObjectProperty.homMk (negativeHalf S c (t 5) (f 5)))
      (ObjectProperty.homMk (positiveRight S c (t 6) (f 6)))
      (ObjectProperty.homMk (negative S c (t 7) (f 7)))
      (ObjectProperty.homMk (positiveRight S c (t 8) (f 8))) ≫
    (startIso S c obj hobj pre post h).hom

/-- **The picture of a letter run backwards between the other objects of a page.** -/
def windowPictureBack :
    listObj (labelObj S)
        (blockList S (pre ++ (windowStart.map (windowLabel S c d obj hobj h) ++ post))) ⟶
      listObj (labelObj S)
        (blockList S (pre ++ (windowEnd.map (windowLabel S c d obj hobj h) ++ post))) :=
  letI := GModular.neutralBraided S
  let t := crossTetra d u ut a b g q qt
  let f := crossTetra_face h
  (startIso S c obj hobj pre post h).inv ≫
    letterPictureBack _ (ObjectProperty.homMk (negativeSaddleTurned S c (t 0) (f 0)))
      (ObjectProperty.homMk (negativeSaddle S c (t 1) (f 1)))
      (ObjectProperty.homMk (positiveRight S c (t 2) (f 2)))
      (ObjectProperty.homMk (positiveRight S c (t 3) (f 3)))
      (ObjectProperty.homMk (positiveLeft S c (t 4) (f 4)))
      (ObjectProperty.homMk (positiveHalf S c (t 5) (f 5)))
      (ObjectProperty.homMk (negativeLeft S c (t 6) (f 6)))
      (ObjectProperty.homMk (positive S c (t 7) (f 7)))
      (ObjectProperty.homMk (negativeLeft S c (t 8) (f 8))) ≫
    (endIso S c obj hobj pre post h).hom

/-- The programme of a window as a morphism of the neutral component. -/
def windowSweep :
    listObj (labelObj S) (windowEnd.map (windowLabel S c d obj hobj h) ++ post) ⟶
      listObj (labelObj S) (windowStart.map (windowLabel S c d obj hobj h) ++ post) :=
  ObjectProperty.homMk (windowProgramme S c d obj hobj h (listObj (labelObj S) post).obj)

/-- The programme run backwards as a morphism of the neutral component. -/
def windowSweepBack :
    listObj (labelObj S) (windowStart.map (windowLabel S c d obj hobj h) ++ post) ⟶
      listObj (labelObj S) (windowEnd.map (windowLabel S c d obj hobj h) ++ post) :=
  ObjectProperty.homMk (windowProgrammeBack S c d obj hobj h (listObj (labelObj S) post).obj)

theorem windowPicture_layerMap :
    letI := GModular.neutralBraided S
    windowPicture S c obj hobj pre post h ≫ layerMap (labelObj S) (layerPath_blockList S _) =
      layerMap (labelObj S) (layerPath_blockList S _) ≫
        listWhiskerLeft (labelObj S) pre (windowSweep S c obj hobj post h) := by
  let _ := GModular.neutralBraided S
  have hS := flatMap_startRow S c obj hobj pre post h
  have hE := flatMap_letterRow S c obj hobj pre post h
  have pS := LayerPath.of_eq (d := labelDepth S) hS
  have pE := LayerPath.of_eq (d := labelDepth S) hE
  have pS' := pS.trans (layerPath_blockList S _)
  have pE' := pE.trans (layerPath_blockList S _)
  simp only [windowPicture, startIso, endIso, Iso.trans_hom, Iso.trans_inv, Category.assoc,
    castIso_inv]
  rw [← layerMap_of_eq (labelObj S) (h := pS) hS,
    layerMap_trans (labelObj S) _ _ pS']
  refine (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (letterPicture_layerMap (labelObj S) _
    (fun x _ => x.1.isLt) (fun x _ => x.1.isLt) (fun _ _ => rfl) _
    pE' _ _ _ _ _ _ _ _ _))).trans ?_
  rw [Iso.inv_hom_id_assoc, ← layerMap_of_eq (labelObj S) (h := LayerPath.of_eq hE.symm) hE.symm,
    reassoc_of% layerMap_trans (labelObj S) _ _ (layerPath_blockList S _)]
  rfl

theorem windowPictureBack_layerMap :
    letI := GModular.neutralBraided S
    windowPictureBack S c obj hobj pre post h ≫ layerMap (labelObj S) (layerPath_blockList S _) =
      layerMap (labelObj S) (layerPath_blockList S _) ≫
        listWhiskerLeft (labelObj S) pre (windowSweepBack S c obj hobj post h) := by
  let _ := GModular.neutralBraided S
  have hS := flatMap_startRow S c obj hobj pre post h
  have hE := flatMap_letterRow S c obj hobj pre post h
  have pS := LayerPath.of_eq (d := labelDepth S) hS
  have pE := LayerPath.of_eq (d := labelDepth S) hE
  have pS' := pS.trans (layerPath_blockList S _)
  have pE' := pE.trans (layerPath_blockList S _)
  simp only [windowPictureBack, startIso, endIso, Iso.trans_hom, Iso.trans_inv, Category.assoc,
    castIso_inv]
  rw [← layerMap_of_eq (labelObj S) (h := pE) hE,
    layerMap_trans (labelObj S) _ _ pE']
  refine (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (letterPictureBack_layerMap (labelObj S) _
    (fun x _ => x.1.isLt) (fun x _ => x.1.isLt) (fun _ _ => rfl) pS'
    _ _ _ _ _ _ _ _ _ _))).trans ?_
  rw [Iso.inv_hom_id_assoc, ← layerMap_of_eq (labelObj S) (h := LayerPath.of_eq hS.symm) hS.symm,
    reassoc_of% layerMap_trans (labelObj S) _ _ (layerPath_blockList S _)]
  rfl

end Window

/-! ### A crossing in a row -/

section Crossing

variable {d r}

/-- The gap and the slot at the front of a row. -/
abbrev frontLabels {last : G} {u ut : G} {s : Block G ι} {l : List (Block G ι)}
    (h : IsRowFrom d r last u ut (s :: l)) : List (PageLabel S) :=
  gapLabels S c (m := s.leg) (g := s.gap) (mt := s.top) h.1 h.2.1 ++
    slotLabels S c d obj hobj s h.2.2.1

/-- The picture of the crossing at `i`, `i + 1` in the rest of a row behind `pre`. -/
def crossPictureRest : ∀ (i : ℕ) (pre : List (PageLabel S)) (u ut last : G)
    (l : List (Block G ι)) (h : IsRowFrom d r last u ut l),
    listObj (labelObj S) (blockList S (pre ++ restLabels S c obj hobj u ut
        (crossBlocks d i l last r.bg).1 h.crossBlocks)) ⟶
      listObj (labelObj S) (blockList S (pre ++ restLabels S c obj hobj u ut l h))
  | 0, pre, _, _, _, [_, b], h =>
    windowPicture S c obj hobj pre (tailLabels S c obj hobj b.leg b.behindTop [] h.2.2.2.2.2.2)
      h.isWindow
  | 0, pre, _, _, _, _ :: b :: s :: l, h =>
    windowPicture S c obj hobj pre
      (tailLabels S c obj hobj b.leg b.behindTop (s :: l) h.2.2.2.2.2.2) h.isWindow
  | i + 1, pre, _, _, _, s :: l, h =>
    eqToHom (congrArg (fun z => listObj (labelObj S) (blockList S z))
        (List.append_assoc pre (frontLabels S c obj hobj h) _).symm) ≫
      crossPictureRest i (pre ++ frontLabels S c obj hobj h) s.leg s.behindTop _ l h.2.2.2 ≫
        eqToHom (congrArg (fun z => listObj (labelObj S) (blockList S z))
          (List.append_assoc pre (frontLabels S c obj hobj h) _))
  | 0, _, _, _, _, [], _ => 𝟙 _
  | 0, _, _, _, _, [_], _ => 𝟙 _
  | _ + 1, _, _, _, _, [], _ => 𝟙 _

/-- The picture of the crossing run backwards in the rest of a row behind `pre`. -/
def crossPictureBackRest : ∀ (i : ℕ) (pre : List (PageLabel S)) (u ut last : G)
    (l : List (Block G ι)) (h : IsRowFrom d r last u ut l),
    listObj (labelObj S) (blockList S (pre ++ restLabels S c obj hobj u ut l h)) ⟶
      listObj (labelObj S) (blockList S (pre ++ restLabels S c obj hobj u ut
        (crossBlocks d i l last r.bg).1 h.crossBlocks))
  | 0, pre, _, _, _, [_, b], h =>
    windowPictureBack S c obj hobj pre (tailLabels S c obj hobj b.leg b.behindTop [] h.2.2.2.2.2.2)
      h.isWindow
  | 0, pre, _, _, _, _ :: b :: s :: l, h =>
    windowPictureBack S c obj hobj pre
      (tailLabels S c obj hobj b.leg b.behindTop (s :: l) h.2.2.2.2.2.2) h.isWindow
  | i + 1, pre, _, _, _, s :: l, h =>
    eqToHom (congrArg (fun z => listObj (labelObj S) (blockList S z))
        (List.append_assoc pre (frontLabels S c obj hobj h) _).symm) ≫
      crossPictureBackRest i (pre ++ frontLabels S c obj hobj h) s.leg s.behindTop _ l h.2.2.2 ≫
        eqToHom (congrArg (fun z => listObj (labelObj S) (blockList S z))
          (List.append_assoc pre (frontLabels S c obj hobj h) _))
  | 0, _, _, _, _, [], _ => 𝟙 _
  | 0, _, _, _, _, [_], _ => 𝟙 _
  | _ + 1, _, _, _, _, [], _ => 𝟙 _

/-- The crossing in the rest of a row as a morphism of the neutral component. -/
def crossSweep : ∀ (i : ℕ) (u ut last : G) (l : List (Block G ι))
    (h : IsRowFrom d r last u ut l),
    listObj (labelObj S) (restLabels S c obj hobj u ut
        (crossBlocks d i l last r.bg).1 h.crossBlocks) ⟶
      listObj (labelObj S) (restLabels S c obj hobj u ut l h)
  | 0, _, _, _, [_, b], h =>
    windowSweep S c obj hobj (tailLabels S c obj hobj b.leg b.behindTop [] h.2.2.2.2.2.2) h.isWindow
  | 0, _, _, _, _ :: b :: s :: l, h =>
    windowSweep S c obj hobj (tailLabels S c obj hobj b.leg b.behindTop (s :: l) h.2.2.2.2.2.2)
      h.isWindow
  | i + 1, _, _, _, s :: l, h =>
    listWhiskerLeft (labelObj S) (frontLabels S c obj hobj h)
      (crossSweep i s.leg s.behindTop _ l h.2.2.2)
  | 0, _, _, _, [], _ => 𝟙 _
  | 0, _, _, _, [_], _ => 𝟙 _
  | _ + 1, _, _, _, [], _ => 𝟙 _

/-- The crossing run backwards in the rest of a row as a morphism of the neutral component. -/
def crossSweepBack : ∀ (i : ℕ) (u ut last : G) (l : List (Block G ι))
    (h : IsRowFrom d r last u ut l),
    listObj (labelObj S) (restLabels S c obj hobj u ut l h) ⟶
      listObj (labelObj S) (restLabels S c obj hobj u ut
        (crossBlocks d i l last r.bg).1 h.crossBlocks)
  | 0, _, _, _, [_, b], h =>
    windowSweepBack S c obj hobj (tailLabels S c obj hobj b.leg b.behindTop [] h.2.2.2.2.2.2)
      h.isWindow
  | 0, _, _, _, _ :: b :: s :: l, h =>
    windowSweepBack S c obj hobj (tailLabels S c obj hobj b.leg b.behindTop (s :: l) h.2.2.2.2.2.2)
      h.isWindow
  | i + 1, _, _, _, s :: l, h =>
    listWhiskerLeft (labelObj S) (frontLabels S c obj hobj h)
      (crossSweepBack i s.leg s.behindTop _ l h.2.2.2)
  | 0, _, _, _, [], _ => 𝟙 _
  | 0, _, _, _, [_], _ => 𝟙 _
  | _ + 1, _, _, _, [], _ => 𝟙 _

omit hobj [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- A square moved along the associativity of the list in front. -/
theorem layerMap_assoc {pre F X Y : List (PageLabel S)}
    (f : listObj (labelObj S) (blockList S ((pre ++ F) ++ X)) ⟶
      listObj (labelObj S) (blockList S ((pre ++ F) ++ Y)))
    (g : listObj (labelObj S) X ⟶ listObj (labelObj S) Y) :
    letI := GModular.neutralBraided S
    f ≫ layerMap (labelObj S) (layerPath_blockList S ((pre ++ F) ++ Y)) =
        layerMap (labelObj S) (layerPath_blockList S ((pre ++ F) ++ X)) ≫
          listWhiskerLeft (labelObj S) (pre ++ F) g →
      (eqToHom (congrArg (fun z => listObj (labelObj S) (blockList S z))
            (List.append_assoc pre F X).symm) ≫ f ≫
          eqToHom (congrArg (fun z => listObj (labelObj S) (blockList S z))
            (List.append_assoc pre F Y))) ≫
          layerMap (labelObj S) (layerPath_blockList S (pre ++ (F ++ Y))) =
        layerMap (labelObj S) (layerPath_blockList S (pre ++ (F ++ X))) ≫
          listWhiskerLeft (labelObj S) pre (listWhiskerLeft (labelObj S) F g) := by
  let _ := GModular.neutralBraided S
  intro hf
  have move : ∀ (m n : List (PageLabel S)) (e : m = n)
      (p : listObj (labelObj S) (blockList S m) = listObj (labelObj S) (blockList S n)),
      eqToHom p ≫ layerMap (labelObj S) (layerPath_blockList S n) =
        layerMap (labelObj S) (layerPath_blockList S m) ≫ (castIso (labelObj S) e).hom := by
    rintro m _ rfl p; simp
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (f ≫ ·) (move _ _ (List.append_assoc pre F Y) _))))).trans ?_
  rw [reassoc_of% hf, ← Category.assoc]
  refine (congrArg (· ≫ _) (move _ _ (List.append_assoc pre F X).symm _)).trans ?_
  rw [listWhiskerLeft_append]
  simp

/-- **The picture is the crossing**, between the layered braids. -/
theorem crossPictureRest_layerMap : ∀ (i : ℕ) (pre : List (PageLabel S)) (u ut last : G)
    (l : List (Block G ι)) (h : IsRowFrom d r last u ut l),
    letI := GModular.neutralBraided S
    crossPictureRest S c obj hobj i pre u ut last l h ≫
        layerMap (labelObj S) (layerPath_blockList S _) =
      layerMap (labelObj S) (layerPath_blockList S _) ≫
        listWhiskerLeft (labelObj S) pre (crossSweep S c obj hobj i u ut last l h)
  | 0, pre, _, _, _, [_, _], h => windowPicture_layerMap S c obj hobj pre _ h.isWindow
  | 0, pre, _, _, _, _ :: _ :: _ :: _, h => windowPicture_layerMap S c obj hobj pre _ h.isWindow
  | i + 1, pre, _, _, _, s :: l, h =>
    layerMap_assoc S _ _ (crossPictureRest_layerMap i (pre ++ frontLabels S c obj hobj h) s.leg
      s.behindTop _ l h.2.2.2)
  | 0, pre, _, _, _, [], h | 0, pre, _, _, _, [_], h | _ + 1, pre, _, _, _, [], h => by
    let _ := GModular.neutralBraided S
    exact ((Category.id_comp _).trans (Category.comp_id _).symm).trans
      (congrArg (_ ≫ ·) (listWhiskerLeft_id _ pre _).symm)

/-- **The picture run backwards is the crossing run backwards**, between the layered braids. -/
theorem crossPictureBackRest_layerMap : ∀ (i : ℕ) (pre : List (PageLabel S)) (u ut last : G)
    (l : List (Block G ι)) (h : IsRowFrom d r last u ut l),
    letI := GModular.neutralBraided S
    crossPictureBackRest S c obj hobj i pre u ut last l h ≫
        layerMap (labelObj S) (layerPath_blockList S _) =
      layerMap (labelObj S) (layerPath_blockList S _) ≫
        listWhiskerLeft (labelObj S) pre (crossSweepBack S c obj hobj i u ut last l h)
  | 0, pre, _, _, _, [_, _], h => windowPictureBack_layerMap S c obj hobj pre _ h.isWindow
  | 0, pre, _, _, _, _ :: _ :: _ :: _, h => windowPictureBack_layerMap S c obj hobj pre _ h.isWindow
  | i + 1, pre, _, _, _, s :: l, h =>
    layerMap_assoc S _ _ (crossPictureBackRest_layerMap i (pre ++ frontLabels S c obj hobj h) s.leg
      s.behindTop _ l h.2.2.2)
  | 0, pre, _, _, _, [], h | 0, pre, _, _, _, [_], h | _ + 1, pre, _, _, _, [], h => by
    let _ := GModular.neutralBraided S
    exact ((Category.id_comp _).trans (Category.comp_id _).symm).trans
      (congrArg (_ ≫ ·) (listWhiskerLeft_id _ pre _).symm)

omit hobj [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C] [RightRigidCategory C]
  [PivotalCategoryB C] in
/-- Equal rests have equal programmes. -/
theorem eqToHom_square {A B : C → C} (P : ∀ R, A R ⟶ B R) {R R' : C} (e : R = R') :
    P R ≫ eqToHom (congrArg B e) = eqToHom (congrArg A e) ≫ P R' := by
  subst e; simp

omit hobj [Preadditive C] [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- A square behind five objects. -/
theorem whisker_five (X₀ X₁ X₂ X₃ X₄ : C) {A B A' B' : C} (eA : A = A') (eB : B = B')
    {f : A ⟶ B} {f' : A' ⟶ B'} (h : f ≫ eqToHom eB = eqToHom eA ≫ f') :
    X₀ ◁ X₁ ◁ X₂ ◁ X₃ ◁ X₄ ◁ f ≫
        eqToHom (congrArg (fun z => X₀ ⊗ (X₁ ⊗ (X₂ ⊗ (X₃ ⊗ (X₄ ⊗ z))))) eB) =
      eqToHom (congrArg (fun z => X₀ ⊗ (X₁ ⊗ (X₂ ⊗ (X₃ ⊗ (X₄ ⊗ z))))) eA) ≫
        X₀ ◁ X₁ ◁ X₂ ◁ X₃ ◁ X₄ ◁ f' := by
  subst eA eB
  obtain rfl : f = f' := by simpa using h
  simp

/-- The crossing of the neutral component is the crossing. -/
theorem crossSweep_crossMap : ∀ (i : ℕ) (u ut last : G) (l : List (Block G ι))
    (h : IsRowFrom d r last u ut l),
    (crossSweep S c obj hobj i u ut last l h).hom ≫
        eqToHom (obj_restLabels S c obj hobj u ut l h) =
      eqToHom (obj_restLabels S c obj hobj u ut _ h.crossBlocks) ≫
        crossMap S c d obj hobj r (𝟙_ C) i u ut last l h
  | 0, _, _, _, [_, b], h =>
    eqToHom_square (fun R => windowProgramme S c d obj hobj h.isWindow R)
      (obj_tailLabels S c obj hobj b.leg b.behindTop [] h.2.2.2.2.2.2)
  | 0, _, _, _, _ :: b :: s :: l, h =>
    eqToHom_square (fun R => windowProgramme S c d obj hobj h.isWindow R)
      (obj_tailLabels S c obj hobj b.leg b.behindTop (s :: l) h.2.2.2.2.2.2)
  | i + 1, _, _, _, s :: l, h =>
    whisker_five _ _ _ _ _ _ _ (crossSweep_crossMap i s.leg s.behindTop _ l h.2.2.2)
  | 0, _, _, _, [], _ | 0, _, _, _, [_], _ | _ + 1, _, _, _, [], _ =>
    (Category.id_comp _).trans (Category.comp_id _).symm

/-- The crossing run backwards of the neutral component is the crossing run backwards. -/
theorem crossSweepBack_crossMapBack : ∀ (i : ℕ) (u ut last : G) (l : List (Block G ι))
    (h : IsRowFrom d r last u ut l),
    (crossSweepBack S c obj hobj i u ut last l h).hom ≫
        eqToHom (obj_restLabels S c obj hobj u ut _ h.crossBlocks) =
      eqToHom (obj_restLabels S c obj hobj u ut l h) ≫
        crossMapBack S c d obj hobj r (𝟙_ C) i u ut last l h
  | 0, _, _, _, [_, b], h =>
    eqToHom_square (fun R => windowProgrammeBack S c d obj hobj h.isWindow R)
      (obj_tailLabels S c obj hobj b.leg b.behindTop [] h.2.2.2.2.2.2)
  | 0, _, _, _, _ :: b :: s :: l, h =>
    eqToHom_square (fun R => windowProgrammeBack S c d obj hobj h.isWindow R)
      (obj_tailLabels S c obj hobj b.leg b.behindTop (s :: l) h.2.2.2.2.2.2)
  | i + 1, _, _, _, s :: l, h =>
    whisker_five _ _ _ _ _ _ _ (crossSweepBack_crossMapBack i s.leg s.behindTop _ l h.2.2.2)
  | 0, _, _, _, [], _ | 0, _, _, _, [_], _ | _ + 1, _, _, _, [], _ =>
    (Category.id_comp _).trans (Category.comp_id _).symm

end Crossing

/-! ### A crossing of a page -/

/-- **The picture of the crossing at `i`, `i + 1` of a page**, from the stage after it to the one
before it. -/
def crossPicture (i : ℕ) (R : Row G ι) (h : IsRow d r R) :
    listObj (labelObj S)
        (blockList S (pageLabels S c d obj hobj r (Row.cross d r i R) (h.cross i))) ⟶
      listObj (labelObj S) (blockList S (pageLabels S c d obj hobj r R h)) :=
  crossPictureRest S c obj hobj i [(0, riseColour S c h.1)] r.bw r.wt R.last R.blocks h.2

/-- **The picture of the crossing at `i`, `i + 1` of a page run backwards.** -/
def crossPictureBack (i : ℕ) (R : Row G ι) (h : IsRow d r R) :
    listObj (labelObj S) (blockList S (pageLabels S c d obj hobj r R h)) ⟶
      listObj (labelObj S)
        (blockList S (pageLabels S c d obj hobj r (Row.cross d r i R) (h.cross i))) :=
  crossPictureBackRest S c obj hobj i [(0, riseColour S c h.1)] r.bw r.wt R.last R.blocks h.2

omit hobj [Preadditive C] [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- A square behind one object. -/
theorem whisker_eqToHom_square (X : C) {A B A' B' : C} (eA : A = A') (eB : B = B') {f : A ⟶ B}
    {f' : A' ⟶ B'} (h : f ≫ eqToHom eB = eqToHom eA ≫ f') :
    X ◁ f ≫ eqToHom (congrArg (X ⊗ ·) eB) = eqToHom (congrArg (X ⊗ ·) eA) ≫ X ◁ f' := by
  subst eA eB
  obtain rfl : f = f' := by simpa using h
  simp

/-- **The picture of a crossing conjugated by the layered braids is the crossing of the page.** -/
theorem crossPicture_crossPage (i : ℕ) (R : Row G ι) (h : IsRow d r R) :
    (crossPicture S c d obj hobj r i R h).hom ≫ pageBraid S c d obj hobj r R h =
      pageBraid S c d obj hobj r (Row.cross d r i R) (h.cross i) ≫
        crossPage d r S c obj hobj i R h := by
  let _ := GModular.neutralBraided S
  have e := congrArg (fun f => f.hom) (crossPictureRest_layerMap S c obj hobj i
    [(0, riseColour S c h.1)] r.bw r.wt R.last R.blocks h.2)
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ eqToHom _) e)).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
  exact whisker_eqToHom_square _ _ _ (crossSweep_crossMap S c obj hobj i r.bw r.wt R.last
    R.blocks h.2)

/-- **The picture run backwards conjugated by the layered braids is the crossing of the page run
backwards.** -/
theorem crossPictureBack_crossPageBack (i : ℕ) (R : Row G ι) (h : IsRow d r R) :
    (crossPictureBack S c d obj hobj r i R h).hom ≫
        pageBraid S c d obj hobj r (Row.cross d r i R) (h.cross i) =
      pageBraid S c d obj hobj r R h ≫ crossPageBack d r S c obj hobj i R h := by
  let _ := GModular.neutralBraided S
  have e := congrArg (fun f => f.hom) (crossPictureBackRest_layerMap S c obj hobj i
    [(0, riseColour S c h.1)] r.bw r.wt R.last R.blocks h.2)
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ eqToHom _) e)).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
  exact whisker_eqToHom_square _ _ _ (crossSweepBack_crossMapBack S c obj hobj i r.bw r.wt R.last
    R.blocks h.2)

end DefectTQFT.BookPage

end
