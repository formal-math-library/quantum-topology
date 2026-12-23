/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.WordPicture
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookRestPicture

/-!
# The picture of the excursions at rest

In the order of the picture the excursions at the two corners are coupons on the first two objects
of the bottom and on the last two of the top, and the further ones of rows with at most one slot
are the pictures of `BookRest`.  Between the layered braids of the page they are the excursions at
rest, so under the picture of a word they give the morphism of the open book.

## Main definitions

* `DefectTQFT.BookPage.leftCornerPicture`, `rightCornerPicture`: the excursions at the corners.
* `DefectTQFT.BookPage.staticPicture`: all excursions at rest, the first one on top.
* `DefectTQFT.BookPage.bookPicture`: the picture of an open book.

## Main results

* `DefectTQFT.BookPage.staticPicture_staticMap`: the picture is the static part of the book.
* `DefectTQFT.BookPage.bookPicture_bookMap`: the picture is the morphism of the book.
-/

open CategoryTheory MonoidalCategory TensorCat Autonomous
open DefectTQFT.BookCells DefectTQFT.NeutralBraiding DefectTQFT.BookRest

noncomputable section

universe w w' v u

namespace DefectTQFT.BookPage

variable {k : Type w} [Field k] {G : Type w'} [Group G] {ι : Type}
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]
  (S : BraidedGCrossed k G C) (c : ∀ g, (S.grading.component g).FullSubcategory)
  (d : ι → G) (obj : ι → C) (hobj : ∀ a, S.grading.component 1 (obj a)) (r : Rim G)

/-! ### The corners -/

omit [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- Two labels of the top after all others are last in the order of the picture. -/
theorem blockList_top (pre : List (PageLabel S))
    (x y z : (S.grading.component 1).FullSubcategory) :
    blockList S (pre ++ [(0, x), (2, y), (2, z)]) =
      blockList S (pre ++ [(0, x)]) ++ [(2, y), (2, z)] := by
  simp [blockList, labelDepth]


omit hobj [Preadditive C] [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- A coupon before what happens behind it and a transport. -/
theorem couponFront_square {A B A' B' X X' Y : C} (f : A' ⊗ B' ⟶ A ⊗ B) (m : X ⟶ X')
    (e : X' = Y) :
    couponFront f X ≫ (A ◁ B ◁ m ≫ eqToHom (congrArg (fun z => A ⊗ (B ⊗ z)) e)) =
      (A' ◁ B' ◁ m ≫ eqToHom (congrArg (fun z => A' ⊗ (B' ⊗ z)) e)) ≫ couponFront f Y := by
  subst e
  simp only [eqToHom_refl, Category.comp_id]
  simp only [couponFront]
  calc _ = 𝟙 _ ⊗≫ (f ▷ X ≫ (A ⊗ B) ◁ m) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- The picture of the excursion at the left corner. -/
def leftCornerPicture (R : Row G ι) (h : IsRow d r R) :
    pictureObj S c d obj hobj r R h ⟶ pictureObj S c d obj hobj r R h :=
  couponFront (A := riseColour S c h.1) (B := fallColour S c h.2.gap_eq)
    (A' := riseColour S c h.1) (B' := fallColour S c h.2.gap_eq)
    (ObjectProperty.homMk
      (cornerPair S c (leftTetra r (nextLeg r R.blocks) (nextGap R.last R.blocks))
        (mul_inv_cancel_left _ _).symm)) _

/-- The picture of the left corner is its excursion. -/
theorem leftCornerPicture_leftCorner (R : Row G ι) (h : IsRow d r R) :
    (leftCornerPicture S c d obj hobj r R h).hom ≫ pageBraid S c d obj hobj r R h =
      pageBraid S c d obj hobj r R h ≫ leftCorner d r S c obj hobj R h := by
  let _ := GModular.neutralBraided S
  obtain ⟨l, last⟩ := R
  have p := layerPath_blockList S
    ((2, riseColour S c h.2.top_eq) :: tailLabels S c obj hobj r.bw r.wt l h.2)
  have e : pageBraid S c d obj hobj r ⟨l, last⟩ h =
      ((riseColour S c h.1).obj ◁ (fallColour S c h.2.gap_eq).obj ◁
        (layerMap (labelObj S) p).hom) ≫ eqToHom (obj_pageLabels S c d obj hobj r ⟨l, last⟩ h) :=
    congrArg (fun z : pictureObj S c d obj hobj r ⟨l, last⟩ h ⟶
        listObj (labelObj S) (pageLabels S c d obj hobj r ⟨l, last⟩ h) => z.hom ≫ eqToHom _)
      ((layerMap_cons (labelObj S) (0, riseColour S c h.1)
          (p.cons (0, fallColour S c h.2.gap_eq)) _).trans
        (congrArg (_ ◁ ·) (layerMap_cons (labelObj S) (0, fallColour S c h.2.gap_eq) p _)))
  rw [e]
  exact couponFront_square _ _ (congrArg (fun z : C => _ ⊗ z)
    (obj_tailLabels S c obj hobj r.bw r.wt l h.2))

variable {d r} in
/-- The picture of the excursion at the right corner in the rest of a row behind `pre`. -/
def rightCornerPictureRest : ∀ (pre : List (PageLabel S)) (u ut last : G) (l : List (Block G ι))
    (h : IsRowFrom d r last u ut l),
    listObj (labelObj S) (blockList S (pre ++ restLabels S c obj hobj u ut l h)) ⟶
      listObj (labelObj S) (blockList S (pre ++ restLabels S c obj hobj u ut l h))
  | pre, _, ut, last, [], h =>
    eqToHom (congrArg (listObj (labelObj S))
        (blockList_top S pre _ _ _ : blockList S (pre ++ restLabels S c obj hobj _ ut [] h) = _)) ≫
      listWhiskerLeft (labelObj S) _ (couponFront
        (A := riseColour S c h.top_eq) (B := fallColour S c h.2.2)
        (A' := riseColour S c h.top_eq) (B' := fallColour S c h.2.2)
        (ObjectProperty.homMk (cornerPair S c (rightTetra r last ut)
          (mul_inv_cancel_left _ _).symm)) _) ≫
      eqToHom (congrArg (listObj (labelObj S))
        (blockList_top S pre _ _ _ :
          blockList S (pre ++ restLabels S c obj hobj _ ut [] h) = _)).symm
  | pre, _, _, _, s :: l, h =>
    eqToHom (congrArg (fun z => listObj (labelObj S) (blockList S z))
        (List.append_assoc pre (frontLabels S c obj hobj h) _).symm) ≫
      rightCornerPictureRest (pre ++ frontLabels S c obj hobj h) s.leg s.behindTop _ l h.2.2.2 ≫
        eqToHom (congrArg (fun z => listObj (labelObj S) (blockList S z))
          (List.append_assoc pre (frontLabels S c obj hobj h) _))

variable {d r} in
/-- The excursion at the right corner as a morphism of the neutral component. -/
def rightCornerSweep : ∀ (u ut last : G) (l : List (Block G ι)) (h : IsRowFrom d r last u ut l),
    listObj (labelObj S) (restLabels S c obj hobj u ut l h) ⟶
      listObj (labelObj S) (restLabels S c obj hobj u ut l h)
  | _, ut, last, [], h =>
    listWhiskerLeft (labelObj S) [(0, fallColour S c h.gap_eq)] (couponFront
      (A := riseColour S c h.top_eq) (B := fallColour S c h.2.2)
      (A' := riseColour S c h.top_eq) (B' := fallColour S c h.2.2)
      (ObjectProperty.homMk (cornerPair S c (rightTetra r last ut)
        (mul_inv_cancel_left _ _).symm)) _)
  | _, _, _, s :: l, h =>
    listWhiskerLeft (labelObj S) (frontLabels S c obj hobj h)
      (rightCornerSweep s.leg s.behindTop _ l h.2.2.2)

omit hobj [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- Labels in the order of the picture before two labels of the top. -/
theorem top_layerMap (pre : List (PageLabel S)) (x y z : (S.grading.component 1).FullSubcategory)
    (f : listObj (labelObj S) [(2, y), (2, z)] ⟶ listObj (labelObj S) [(2, y), (2, z)]) :
    letI := GModular.neutralBraided S
    (eqToHom (congrArg (listObj (labelObj S)) (blockList_top S pre x y z)) ≫
        listWhiskerLeft (labelObj S) _ f ≫
        eqToHom (congrArg (listObj (labelObj S)) (blockList_top S pre x y z)).symm) ≫
        layerMap (labelObj S) (layerPath_blockList S _) =
      layerMap (labelObj S) (layerPath_blockList S _) ≫
        listWhiskerLeft (labelObj S) pre
          (listWhiskerLeft (labelObj S) [(0, x)] f) := by
  let _ := GModular.neutralBraided S
  have p := layerPath_blockList S (pre ++ [(0, x)])
  have key : ∀ {l l' m m' : List (PageLabel S)} (q : LayerPath (labelDepth S) l m)
      (q' : LayerPath (labelDepth S) l' m') (el : l = l') (em : m = m'),
      eqToHom (congrArg (listObj (labelObj S)) el) ≫ layerMap (labelObj S) q' =
        layerMap (labelObj S) q ≫ eqToHom (congrArg (listObj (labelObj S)) em) := by
    rintro l _ m _ q q' rfl rfl
    simp
  have h₁ := key (layerPath_blockList S (pre ++ [(0, x), (2, y), (2, z)]))
    (p.append_right [(2, y), (2, z)]) (blockList_top S pre x y z)
    (List.append_assoc pre [(0, x)] [(2, y), (2, z)]).symm
  have h₂ := key (p.append_right [(2, y), (2, z)])
    (layerPath_blockList S (pre ++ [(0, x), (2, y), (2, z)])) (blockList_top S pre x y z).symm
    (List.append_assoc pre [(0, x)] [(2, y), (2, z)])
  rw [Category.assoc, Category.assoc, h₂,
    ← reassoc_of% layerMap_listWhiskerLeft (labelObj S) p f, reassoc_of% h₁,
    listWhiskerLeft_append]
  simp [castIso]

variable {d r} in
/-- The picture of the right corner is the excursion, between the layered braids. -/
theorem rightCornerPictureRest_layerMap : ∀ (pre : List (PageLabel S)) (u ut last : G)
    (l : List (Block G ι)) (h : IsRowFrom d r last u ut l),
    letI := GModular.neutralBraided S
    rightCornerPictureRest S c obj hobj pre u ut last l h ≫
        layerMap (labelObj S) (layerPath_blockList S _) =
      layerMap (labelObj S) (layerPath_blockList S _) ≫
        listWhiskerLeft (labelObj S) pre (rightCornerSweep S c obj hobj u ut last l h)
  | pre, _, _, _, [], _ => top_layerMap S pre _ _ _ _
  | pre, _, _, _, s :: l, h =>
    layerMap_assoc S _ _ (rightCornerPictureRest_layerMap (pre ++ frontLabels S c obj hobj h) s.leg
      s.behindTop _ l h.2.2.2)

variable {d r} in
/-- The excursion of the neutral component is the excursion. -/
theorem rightCornerSweep_rightCornerRest : ∀ (u ut last : G) (l : List (Block G ι))
    (h : IsRowFrom d r last u ut l),
    (rightCornerSweep S c obj hobj u ut last l h).hom ≫
        eqToHom (obj_restLabels S c obj hobj u ut l h) =
      eqToHom (obj_restLabels S c obj hobj u ut l h) ≫
        rightCornerRest S c obj hobj u ut l h
  | _, _, _, [], _ => (Category.comp_id _).trans (Category.id_comp _).symm
  | _, _, _, s :: l, h =>
    whisker_five _ _ _ _ _ _ _
      (rightCornerSweep_rightCornerRest s.leg s.behindTop _ l h.2.2.2)

/-- The picture of the excursion at the right corner. -/
def rightCornerPicture (R : Row G ι) (h : IsRow d r R) :
    pictureObj S c d obj hobj r R h ⟶ pictureObj S c d obj hobj r R h :=
  rightCornerPictureRest S c obj hobj [(0, riseColour S c h.1)] r.bw r.wt R.last R.blocks h.2

/-- The picture of the right corner is its excursion. -/
theorem rightCornerPicture_rightCorner (R : Row G ι) (h : IsRow d r R) :
    (rightCornerPicture S c d obj hobj r R h).hom ≫ pageBraid S c d obj hobj r R h =
      pageBraid S c d obj hobj r R h ≫ rightCorner d r S c obj hobj R h := by
  let _ := GModular.neutralBraided S
  have e := congrArg (fun f => f.hom) (rightCornerPictureRest_layerMap S c obj hobj
    [(0, riseColour S c h.1)] r.bw r.wt R.last R.blocks h.2)
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ eqToHom _) e)).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
  exact whisker_eqToHom_square _ _ _
    (rightCornerSweep_rightCornerRest S c obj hobj r.bw r.wt R.last R.blocks h.2)

/-! ### The middle -/

section NoSlot

variable {d r} {last : G} (h : IsRow d r (⟨[], last⟩ : Row G ι))

/-- Without slots: the picture of the excursion in the middle. -/
def middlePicture : pictureObj S c d obj hobj r ⟨[], last⟩ h ⟶
    pictureObj S c d obj hobj r ⟨[], last⟩ h :=
  riseColour S c h.1 ◁ couponFront
    (A := fallColour S c h.2.1) (B := riseColour S c h.2.2.1)
    (A' := fallColour S c h.2.1) (B' := riseColour S c h.2.2.1)
    (ObjectProperty.homMk
      (negativeLeft S c (middleTetra r last) h.2.1 ≫
        positiveRight S c (middleTetra r last) h.2.1)) _

/-- The picture of the middle is its excursion. -/
theorem middlePicture_middleExcursion :
    (middlePicture S c obj hobj h).hom ≫ pageBraid S c d obj hobj r ⟨[], last⟩ h =
      pageBraid S c d obj hobj r ⟨[], last⟩ h ≫
        middleExcursion d r last S c obj hobj h := by
  let _ := GModular.neutralBraided S
  have e : pageBraid S c d obj hobj r ⟨[], last⟩ h = 𝟙 (pageObj d r S c obj hobj ⟨[], last⟩ h) :=
    (congrArg (fun z : pictureObj S c d obj hobj r ⟨[], last⟩ h ⟶
        listObj (labelObj S) (pageLabels S c d obj hobj r ⟨[], last⟩ h) => z.hom ≫ eqToHom _)
      (layerMap_refl (labelObj S) _)).trans (Category.comp_id _)
  rw [e]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

end NoSlot

/-! ### One slot -/

section OneSlot

variable {d r} {s : Block G ι} {last : G} (h : IsRow d r ⟨[s], last⟩)

/-- The nine objects of a page with one slot and the two outputs of a corner. -/
abbrev restColour (p q : (S.grading.component 1).FullSubcategory) :
    Fin 11 → (S.grading.component 1).FullSubcategory :=
  ![riseColour S c h.1, fallColour S c h.2.1, riseColour S c h.2.2.1, fallColour S c h.2.2.2.1,
    ⟨obj s.lab, hobj s.lab⟩, riseColour S c (mul_one s.leg).symm, fallColour S c h.2.2.2.2.1,
    riseColour S c h.2.2.2.2.2.1, fallColour S c h.2.2.2.2.2.2, p, q]

omit [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C] in
theorem isLayered_restWord {x : Fin 11 → PageLabel S} (hx : ∀ i, (x i).1.val = leftDepth i / 2) :
    IsLayered (labelDepth S) restWord (restPicture.map x) = true := by
  rw [isLayered_map, show (fun i => labelDepth S (x i)) = fun i => leftDepth i / 2 from funext hx]
  decide +kernel

/-- The layered braid of a page with one slot is the word on its nine objects. -/
theorem pageBraid_restWord (p q : (S.grading.component 1).FullSubcategory) :
    letI := GModular.neutralBraided S
    pageBraid S c d obj hobj r ⟨[s], last⟩ h =
      (braidTo (restColour S c obj hobj h p q) restWord braidList_restWord).hom := by
  let _ := GModular.neutralBraided S
  let x : Fin 11 → PageLabel S := fun i =>
    (⟨leftDepth i / 2, by revert i; decide⟩, restColour S c obj hobj h p q i)
  have hw : IsLayered (labelDepth S) restWord
      (blockList S (pageLabels S c d obj hobj r ⟨[s], last⟩ h)) = true :=
    isLayered_restWord S (x := x) fun _ => rfl
  refine Eq.trans (congrArg (fun z : pictureObj S c d obj hobj r ⟨[s], last⟩ h ⟶
      listObj (labelObj S) (pageLabels S c d obj hobj r ⟨[s], last⟩ h) => z.hom ≫ eqToHom _)
    (layerMap_eq (labelObj S) _ hw rfl)) ?_
  exact Category.comp_id _

/-- The outputs of the coupon at the left corner: the first. -/
abbrev leftFirst : (S.grading.component 1).FullSubcategory :=
  fallColour S c (e := r.vw) (a := r.bv⁻¹ * s.leg) (b := s.gap)
    (by rw [mul_assoc, ← h.2.1, h.1, inv_mul_cancel_left])

/-- The objects of an excursion through the left corner. -/
abbrev leftColour : Fin 11 → (S.grading.component 1).FullSubcategory :=
  restColour S c obj hobj h (leftFirst S c h)
    (riseColour S c (a := r.bv) (b := r.bv⁻¹ * s.leg) (mul_inv_cancel_left _ _).symm)

/-- The objects of an excursion through the right corner. -/
abbrev rightColour : Fin 11 → (S.grading.component 1).FullSubcategory :=
  restColour S c obj hobj h
    (fallColour S c (e := s.behindTop) (a := last⁻¹ * r.gf) (b := r.ft)
      (by rw [mul_assoc, ← h.2.2.2.2.2.2, h.2.2.2.2.2.1, inv_mul_cancel_left]))
    (riseColour S c (a := last) (b := last⁻¹ * r.gf) (mul_inv_cancel_left _ _).symm)

/-- The picture of the excursion below on the right. -/
def lowRightRest : pictureObj S c d obj hobj r ⟨[s], last⟩ h ⟶
    pictureObj S c d obj hobj r ⟨[s], last⟩ h :=
  letI := GModular.neutralBraided S
  let f : (lowRightTetra r s last).g02 =
      (lowRightTetra r s last).g01 * (lowRightTetra r s last).g12 := (mul_inv_cancel_left _ _).symm
  lowRightPicture (leftColour S c obj hobj h) (ObjectProperty.homMk
    (positiveRight S c (lowRightTetra r s last) f ≫ negativeLeft S c (lowRightTetra r s last) f))

/-- The picture of the excursion above on the left. -/
def highLeftRest : pictureObj S c d obj hobj r ⟨[s], last⟩ h ⟶
    pictureObj S c d obj hobj r ⟨[s], last⟩ h :=
  letI := GModular.neutralBraided S
  let f : (highLeftTetra d r s).g02 = (highLeftTetra d r s).g01 * (highLeftTetra d r s).g12 :=
    (mul_inv_cancel_left _ _).symm
  highLeftPicture (leftColour S c obj hobj h) (ObjectProperty.homMk
    (positiveRight S c (highLeftTetra d r s) f ≫ negativeLeft S c (highLeftTetra d r s) f))

/-- The picture of the excursion at the left upper corner. -/
def sideLeftRest : pictureObj S c d obj hobj r ⟨[s], last⟩ h ⟶
    pictureObj S c d obj hobj r ⟨[s], last⟩ h :=
  letI := GModular.neutralBraided S
  let e : s.leg = r.bv * (r.bv⁻¹ * s.leg) := (mul_inv_cancel_left _ _).symm
  let f : r.vw = r.bv⁻¹ * s.leg * s.gap := by
    rw [mul_assoc, ← h.2.1, h.1, inv_mul_cancel_left]
  sideLeftPicture (leftColour S c obj hobj h)
    (ObjectProperty.homMk (negativeRight S c (leftTetra r s.leg s.gap) e))
    (ObjectProperty.homMk
      (negativeLeft S c (sideLeftTetra r s) f ≫ positiveRight S c (sideLeftTetra r s) f))
    (ObjectProperty.homMk (positiveLeft S c (leftTetra r s.leg s.gap) e))

/-- The picture of the excursion below on the left. -/
def lowLeftRest : pictureObj S c d obj hobj r ⟨[s], last⟩ h ⟶
    pictureObj S c d obj hobj r ⟨[s], last⟩ h :=
  letI := GModular.neutralBraided S
  let e : s.leg = r.bv * (r.bv⁻¹ * s.leg) := (mul_inv_cancel_left _ _).symm
  lowLeftPicture (leftColour S c obj hobj h)
    (ObjectProperty.homMk (negativeRight S c (leftTetra r s.leg s.gap) e))
    (ObjectProperty.homMk
      (positiveHalf S c (lowLeftTetra r s) e ≫ negativeHalf S c (lowLeftTetra r s) e))
    (ObjectProperty.homMk (positiveLeft S c (leftTetra r s.leg s.gap) e))

/-- The picture of the excursion at the right lower corner. -/
def sideRightRest : pictureObj S c d obj hobj r ⟨[s], last⟩ h ⟶
    pictureObj S c d obj hobj r ⟨[s], last⟩ h :=
  letI := GModular.neutralBraided S
  let e : r.gf = last * (last⁻¹ * r.gf) := (mul_inv_cancel_left _ _).symm
  let f : s.leg = r.bg * last := h.2.2.2.2.1
  sideRightPicture (rightColour S c obj hobj h)
    (ObjectProperty.homMk (negativeRight S c (rightTetra r last s.behindTop) e))
    (ObjectProperty.homMk
      (negativeLeft S c (sideRightTetra r s last) f ≫
        positiveRight S c (sideRightTetra r s last) f))
    (ObjectProperty.homMk (positiveLeft S c (rightTetra r last s.behindTop) e))

/-- The picture of the excursion above on the right. -/
def highRightRest : pictureObj S c d obj hobj r ⟨[s], last⟩ h ⟶
    pictureObj S c d obj hobj r ⟨[s], last⟩ h :=
  letI := GModular.neutralBraided S
  let e : r.gf = last * (last⁻¹ * r.gf) := (mul_inv_cancel_left _ _).symm
  highRightPicture (rightColour S c obj hobj h)
    (ObjectProperty.homMk (negativeRight S c (rightTetra r last s.behindTop) e))
    (ObjectProperty.homMk
      (positive S c (highRightTetra d r s last) rfl ≫ negative S c (highRightTetra d r s last) rfl))
    (ObjectProperty.homMk (positiveLeft S c (rightTetra r last s.behindTop) e))

/-- The picture of the excursion below on the right is the excursion. -/
theorem lowRightRest_lowRight :
    (lowRightRest S c obj hobj h).hom ≫ pageBraid S c d obj hobj r ⟨[s], last⟩ h =
      pageBraid S c d obj hobj r ⟨[s], last⟩ h ≫ lowRight S c obj hobj h := by
  let _ := GModular.neutralBraided S
  rw [pageBraid_restWord S c obj hobj h (leftColour S c obj hobj h 9)
    (leftColour S c obj hobj h 10)]
  refine (congrArg (fun z => z.hom) (lowRightPicture_sweep (leftColour S c obj hobj h) _)).trans
    (congrArg (_ ≫ ·) ?_)
  rfl

/-- The picture of the excursion above on the left is the excursion. -/
theorem highLeftRest_highLeft :
    (highLeftRest S c obj hobj h).hom ≫ pageBraid S c d obj hobj r ⟨[s], last⟩ h =
      pageBraid S c d obj hobj r ⟨[s], last⟩ h ≫ highLeft S c obj hobj h := by
  let _ := GModular.neutralBraided S
  rw [pageBraid_restWord S c obj hobj h (leftColour S c obj hobj h 9)
    (leftColour S c obj hobj h 10)]
  refine (congrArg (fun z => z.hom) (highLeftPicture_sweep (leftColour S c obj hobj h) _)).trans
    (congrArg (_ ≫ ·) ?_)
  rfl

/-- The picture of the excursion at the left upper corner is the excursion. -/
theorem sideLeftRest_sideLeft :
    (sideLeftRest S c obj hobj h).hom ≫ pageBraid S c d obj hobj r ⟨[s], last⟩ h =
      pageBraid S c d obj hobj r ⟨[s], last⟩ h ≫ sideLeft S c obj hobj h := by
  let _ := GModular.neutralBraided S
  rw [pageBraid_restWord S c obj hobj h (leftColour S c obj hobj h 9)
    (leftColour S c obj hobj h 10)]
  refine (congrArg (fun z => z.hom) (sideLeftPicture_sweep (leftColour S c obj hobj h) _ _ _)).trans
    (congrArg (_ ≫ ·) ?_)
  rfl

/-- The picture of the excursion below on the left is the excursion. -/
theorem lowLeftRest_lowLeft :
    (lowLeftRest S c obj hobj h).hom ≫ pageBraid S c d obj hobj r ⟨[s], last⟩ h =
      pageBraid S c d obj hobj r ⟨[s], last⟩ h ≫ lowLeft S c obj hobj h := by
  let _ := GModular.neutralBraided S
  rw [pageBraid_restWord S c obj hobj h (leftColour S c obj hobj h 9)
    (leftColour S c obj hobj h 10)]
  refine (congrArg (fun z => z.hom) (lowLeftPicture_sweep (leftColour S c obj hobj h) _ _ _)).trans
    (congrArg (_ ≫ ·) ?_)
  simp only [lowLeft, Category.assoc]
  rfl

/-- The picture of the excursion at the right lower corner is the excursion. -/
theorem sideRightRest_sideRight :
    (sideRightRest S c obj hobj h).hom ≫ pageBraid S c d obj hobj r ⟨[s], last⟩ h =
      pageBraid S c d obj hobj r ⟨[s], last⟩ h ≫ sideRight S c obj hobj h := by
  let _ := GModular.neutralBraided S
  rw [pageBraid_restWord S c obj hobj h (rightColour S c obj hobj h 9)
    (rightColour S c obj hobj h 10)]
  refine (congrArg (fun z => z.hom)
    (sideRightPicture_sweep (rightColour S c obj hobj h) _ _ _)).trans
    (congrArg (_ ≫ ·) ?_)
  have key : ∀ (X₀ X₁ X₂ X₃ X₄ X₅ : C) {A₀ A₁ A₂ A₃ A₄ A₅ : C} (a : A₀ ⟶ A₁) (b : A₁ ⟶ A₂)
      (g : A₂ ⟶ A₃) (b' : A₃ ⟶ A₄) (a' : A₄ ⟶ A₅),
      X₀ ◁ X₁ ◁ X₂ ◁ X₃ ◁ X₄ ◁ X₅ ◁ a ≫ X₀ ◁ X₁ ◁ X₂ ◁ X₃ ◁ X₄ ◁ X₅ ◁ b ≫
          X₀ ◁ X₁ ◁ X₂ ◁ X₃ ◁ X₄ ◁ X₅ ◁ g ≫ X₀ ◁ X₁ ◁ X₂ ◁ X₃ ◁ X₄ ◁ X₅ ◁ b' ≫
          X₀ ◁ X₁ ◁ X₂ ◁ X₃ ◁ X₄ ◁ X₅ ◁ a' =
        X₀ ◁ X₁ ◁ X₂ ◁ X₃ ◁ X₄ ◁ X₅ ◁ (a ≫ b ≫ g ≫ b' ≫ a') := by simp
  exact key _ _ _ _ _ _ _ _ _ _ _

/-- The picture of the excursion above on the right is the excursion. -/
theorem highRightRest_highRight :
    (highRightRest S c obj hobj h).hom ≫ pageBraid S c d obj hobj r ⟨[s], last⟩ h =
      pageBraid S c d obj hobj r ⟨[s], last⟩ h ≫ highRight S c obj hobj h := by
  let _ := GModular.neutralBraided S
  rw [pageBraid_restWord S c obj hobj h (rightColour S c obj hobj h 9)
    (rightColour S c obj hobj h 10)]
  refine (congrArg (fun z => z.hom)
    (highRightPicture_sweep (rightColour S c obj hobj h) _ _ _)).trans
    (congrArg (_ ≫ ·) ?_)
  have key : ∀ (X₀ X₁ X₂ : C) {A₀ A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ A₉ : C} (a : A₀ ⟶ A₁) (b₁ : A₁ ⟶ A₂)
      (b₂ : A₂ ⟶ A₃) (b₃ : A₃ ⟶ A₄) (g : A₄ ⟶ A₅) (e₁ : A₅ ⟶ A₆) (e₂ : A₆ ⟶ A₇) (e₃ : A₇ ⟶ A₈)
      (a' : A₈ ⟶ A₉),
      X₀ ◁ X₁ ◁ X₂ ◁ a ≫ (X₀ ◁ X₁ ◁ X₂ ◁ b₁ ≫ X₀ ◁ X₁ ◁ X₂ ◁ b₂ ≫ X₀ ◁ X₁ ◁ X₂ ◁ b₃) ≫
          X₀ ◁ X₁ ◁ X₂ ◁ g ≫
          (X₀ ◁ X₁ ◁ X₂ ◁ e₁ ≫ X₀ ◁ X₁ ◁ X₂ ◁ e₂ ≫ X₀ ◁ X₁ ◁ X₂ ◁ e₃) ≫ X₀ ◁ X₁ ◁ X₂ ◁ a' =
        X₀ ◁ X₁ ◁ X₂ ◁ (a ≫ b₁ ≫ b₂ ≫ b₃ ≫ g ≫ e₁ ≫ e₂ ≫ e₃ ≫ a') := by simp
  exact key _ _ _ _ _ _ _ _ _ _ _ _

end OneSlot

/-! ### The picture of an open book -/

/-- **The picture of all excursions at rest**, the first one on top. -/
def staticPicture : ∀ (R : Row G ι) (h : IsRow d r R),
    pictureObj S c d obj hobj r R h ⟶ pictureObj S c d obj hobj r R h
  | ⟨[], _⟩, h => middlePicture S c obj hobj h ≫ rightCornerPicture S c d obj hobj r _ h ≫
      leftCornerPicture S c d obj hobj r _ h
  | ⟨[_], _⟩, h => highRightRest S c obj hobj h ≫ sideRightRest S c obj hobj h ≫
      lowLeftRest S c obj hobj h ≫ sideLeftRest S c obj hobj h ≫ highLeftRest S c obj hobj h ≫
      lowRightRest S c obj hobj h ≫ rightCornerPicture S c d obj hobj r _ h ≫
      leftCornerPicture S c d obj hobj r _ h
  | ⟨_ :: _ :: _, _⟩, h => rightCornerPicture S c d obj hobj r _ h ≫
      leftCornerPicture S c d obj hobj r _ h

/-- **The picture of the excursions conjugated by the layered braid is the static part of the
book.** -/
theorem staticPicture_staticMap : ∀ (R : Row G ι) (h : IsRow d r R),
    (staticPicture S c d obj hobj r R h).hom ≫ pageBraid S c d obj hobj r R h =
      pageBraid S c d obj hobj r R h ≫ staticMap d r S c obj hobj R h
  | ⟨[], _⟩, h => by
    simp only [staticPicture, staticMap, ObjectProperty.FullSubcategory.comp_hom, Category.assoc,
      leftCornerPicture_leftCorner, reassoc_of% rightCornerPicture_rightCorner,
      reassoc_of% middlePicture_middleExcursion]
  | ⟨[_], _⟩, h => by
    simp only [staticPicture, staticMap, ObjectProperty.FullSubcategory.comp_hom, Category.assoc,
      leftCornerPicture_leftCorner, reassoc_of% rightCornerPicture_rightCorner,
      reassoc_of% lowRightRest_lowRight, reassoc_of% highLeftRest_highLeft,
      reassoc_of% sideLeftRest_sideLeft, reassoc_of% lowLeftRest_lowLeft,
      reassoc_of% sideRightRest_sideRight, reassoc_of% highRightRest_highRight]
  | ⟨_ :: _ :: _, _⟩, h => by
    simp only [staticPicture, staticMap, ObjectProperty.FullSubcategory.comp_hom, Category.assoc,
      leftCornerPicture_leftCorner, reassoc_of% rightCornerPicture_rightCorner]

/-- **The picture of an open book**: that of the word under that of the excursions at rest. -/
def bookPicture (w : List (ℕ × Bool)) (R : ℕ → Row G ι) (h : ∀ j, IsRow d r (R j))
    (hc : ∀ j (hj : j < w.length), IsCrossing d r w[j] (R j) (R (j + 1))) :
    pictureObj S c d obj hobj r (R w.length) (h _) ⟶ pictureObj S c d obj hobj r (R 0) (h 0) :=
  wordPicture S c d obj hobj r w R h hc ≫ staticPicture S c d obj hobj r (R 0) (h 0)

/-- **The picture of an open book conjugated by the layered braids is the morphism of the book.** -/
theorem bookPicture_bookMap (w : List (ℕ × Bool)) (R : ℕ → Row G ι) (h : ∀ j, IsRow d r (R j))
    (hc : ∀ j (hj : j < w.length), IsCrossing d r w[j] (R j) (R (j + 1))) :
    (bookPicture S c d obj hobj r w R h hc).hom ≫ pageBraid S c d obj hobj r (R 0) (h 0) =
      pageBraid S c d obj hobj r (R w.length) (h _) ≫ bookMap d r S c obj hobj w R h hc := by
  rw [bookPicture, bookMap, ObjectProperty.FullSubcategory.comp_hom, Category.assoc,
    staticPicture_staticMap, reassoc_of% wordPicture_wordMap S c d obj hobj r w R h hc]

/-- The picture of a closed book is, between one layered braid, the morphism of the book. -/
theorem closedBookPicture_bookMap (w : List (ℕ × Bool)) (R : ℕ → Row G ι)
    (h : ∀ j, IsRow d r (R j))
    (hc : ∀ j (hj : j < w.length), IsCrossing d r w[j] (R j) (R (j + 1)))
    (hend : R w.length = R 0) :
    (eqToHom (pictureObj_congr S c d obj hobj r hend.symm (h 0) (h w.length)) ≫
        bookPicture S c d obj hobj r w R h hc).hom ≫ pageBraid S c d obj hobj r (R 0) (h 0) =
      pageBraid S c d obj hobj r (R 0) (h 0) ≫
        eqToHom (pageObj_congr d r S c obj hobj hend.symm (h 0) (h w.length)) ≫
          bookMap d r S c obj hobj w R h hc := by
  rw [ObjectProperty.FullSubcategory.comp_hom, Category.assoc, bookPicture_bookMap,
    reassoc_of% pageBraid_congr S c d obj hobj r hend.symm (h 0) (h w.length)]

end DefectTQFT.BookPage

end
