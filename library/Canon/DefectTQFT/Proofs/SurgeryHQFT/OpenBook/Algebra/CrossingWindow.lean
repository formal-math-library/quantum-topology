/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.CrossingMaps
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.PageWindow
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookColourHalf
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookColourNeutral
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookWindowBack

/-!
# The programme of a crossing carries one window to the other

With the colours of a row each of the nine flips of a crossing carries its two cells to the two
new ones times the dimension of the edge that disappears.  So the programme carries the window of
a row to that of the crossed row, followed by the crossing of what the two slots leave behind.

## Main definitions

* `DefectTQFT.BookPage.crossDims`, `crossDimsBack`: the products of the nine dimensions.

## Main results

* `DefectTQFT.BookPage.windowProgramme_windowMap`, `windowProgrammeBack_windowMap`: the
  programme and the programme run backwards.
-/

open CategoryTheory MonoidalCategory TensorCat
open DefectTQFT.BookCells DefectTQFT.NeutralBraiding

noncomputable section

universe w w' v u

namespace DefectTQFT.BookPage

variable {k : Type w} [Field k] {G : Type w'} [Group G] {ι : Type} {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RightRigidCategory C] [PivotalCategoryB C]
  (S : BraidedGCrossed k G C) (c : ∀ g, (S.grading.component g).FullSubcategory)
  (d : ι → G) (obj : ι → C) (hobj : ∀ a, S.grading.component 1 (obj a))

omit [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- The degree of a path with one more edge. -/
theorem path_mem_cons {x : C} {l : List C} {m n : G} (hx : S.grading.component m x)
    (hl : S.grading.component n (path l)) : S.grading.component (m * n) (path (x :: l)) :=
  S.grading.tensor_mem hx hl

omit [PivotalCategoryB C] in
include hobj in
/-- What a slot leaves behind has the degree of its label. -/
theorem leftObj_mem (a : ι) : S.grading.component (d a) (leftObj S c d obj a) := by
  have h := S.grading.tensor_mem (hobj a) (S.grading.tensor_mem (c (d a)).property
    (S.grading.of_exactPairing_right (c 1).obj ((c 1).objᘁ : C) (c 1).property))
  simpa [leftObj, slotObj] using h

variable {u ut : G} {a b : Block G ι} {g q qt : G}

omit [PivotalCategoryB C] in
/-- The degrees of the paths at the saddles of a crossing. -/
theorem saddlePaths_mem (h : IsWindow d u ut a b g q qt) :
    S.grading.component b.leg (path [col S c a.leg, ((col S c b.gap)ᘁ : C)]) ∧
      S.grading.component b.leg (path [col S c a.leg, col S c 1, ((col S c b.gap)ᘁ : C)]) ∧
      S.grading.component (strandDegree d (a.leg, a.lab) * b.leg)
        (path [col S c a.leg, col S c (d a.lab), ((col S c b.gap)ᘁ : C)]) ∧
      S.grading.component (strandDegree d (a.leg, a.lab) * b.leg)
        (path [col S c a.leg, col S c (crossGap d a b)]) := by
  have hd := path_mem_cons S
    (S.grading.of_exactPairing_right _ ((col S c b.gap)ᘁ : C) (c b.gap).property) (l := [])
    S.grading.unit_mem
  rw [mul_one] at hd
  have hx := fun m => (c m).property
  have hL : strandDegree d (a.leg, a.lab) * b.leg = a.leg * crossGap d a b :=
    (mul_inv_cancel_left _ _).symm
  have hb : a.leg * b.gap⁻¹ = b.leg := (eq_mul_inv_of_mul_eq h.middle_leg.symm).symm
  rw [hL]
  refine ⟨?_, ?_, ?_, path_mem_cons S (hx a.leg) (path_mem S c _)⟩
  · simpa only [hb] using path_mem_cons S (hx a.leg) hd
  · simpa only [one_mul, hb] using path_mem_cons S (hx a.leg) (path_mem_cons S (hx 1) hd)
  · simpa only [eq_mul_inv_of_mul_eq h.crossGap_mul.symm] using
      path_mem_cons S (hx a.leg) (path_mem_cons S (hx (d a.lab)) hd)

/-- The dimensions of the edges that disappear in the nine flips of a crossing. -/
def crossDims (t : Fin 9 → Tetra G) : k :=
  let f := fun g => PivotalCategoryB.scalarDim k (col S c g)
  f (t 0).g01 * f (t 1).g23 * f (t 2).g03 * f (t 3).g03 * f (t 4).g12 * f (t 5).g02 *
    f (t 6).g12 * f (t 7).g13 * f (t 8).g12

/-- The dimensions of the edges that disappear when the nine flips are undone. -/
def crossDimsBack (t : Fin 9 → Tetra G) : k :=
  let f := fun g => PivotalCategoryB.scalarDim k (col S c g)
  f (t 0).g23 * f (t 1).g01 * f (t 2).g12 * f (t 3).g12 * f (t 4).g03 * f (t 5).g13 *
    f (t 6).g03 * f (t 7).g02 * f (t 8).g03

variable [MonoidalLinear k C] [IsSpherical C]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The loop of a colour is its dimension. -/
theorem loop_eq_scalarDim (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) (x : C) :
    η_ x (xᘁ : C) ≫ leftEv x = PivotalCategoryB.scalarDim k x • 𝟙 (𝟙_ C) := by
  have h := PivotalCategoryB.rightTrace_leftDualPairing_id_of_isSpherical k hunit x
  rwa [Pivotal.rightTrace, id_whiskerRight, Category.id_comp] at h

/-- **The programme of a crossing carries one window to the other.** -/
theorem windowProgramme_windowMap (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hnd : IsNonDegenerate C) (h : IsWindow d u ut a b g q qt) (R : C) :
    path [col S c u, col S c ut] ◁ windowProgramme S c d obj hobj h R ≫
        windowMap S c d obj hobj u ut a b g q qt h.left_leg h.middle_leg h.right_leg R ≫
          crossFront S (S.map_component a.leg (d a.lab) _ (leftObj_mem S c d obj hobj a.lab))
            (leftObj S c d obj b.lab) b.leg [col S c q, col S c qt] ▷ R =
      crossDims S c (crossTetra d u ut a b g q qt) •
        windowMap S c d obj hobj u ut (crossLeft d a b) (crossRight d a b) (crossNext a q) q qt
          h.cross.left_leg h.cross.middle_leg h.cross.right_leg R := by
  let x := col S c
  let N := NeutralBraiding.ofCrossed S
  let ac := crossGap d a b
  let be := b.gap⁻¹
  let qb := crossNext a q
  let cp := (crossLeft d a b).gap
  let aN := (crossRight d a b).top
  let f := crossTetra_face h
  have h1 : N.mem (𝟙_ C) := S.grading.unit_mem
  have hx := fun m => (c m).property
  have hmul := fun {m n e : G} (he : e = m * n) => (he ▸ hx e : S.grading.component (m * n) (x e))
  have hT := fun {m n e : G} (he : e = m * n) =>
    TensorCat.Grading.turn_mem S.grading (hx m) (hx n) (x02 := x e) (hmul he)
  have hP := fun {m n e : G} (he : e = m * n) =>
    TensorCat.Grading.reversedColour_mem S.grading (hx m) (hx n) (x02 := x e) (hmul he)
  have hd := fun m => loop_eq_scalarDim hunit (x m)
  obtain ⟨hBbcb, hBab'cb, hBabcb, hBac⟩ := saddlePaths_mem S c d h
  have saddles := saddleProgramme_windowRun S
    (Zi := leftObj S c d obj a.lab) (Zj := leftObj S c d obj b.lab)
    (path_mem S c a.leg) (path_mem S c b.leg) hBbcb hBab'cb hBabcb hBac
    (S.map_component a.leg (d a.lab) _ (leftObj_mem S c d obj hobj a.lab))
    (fallEdge (x u) (x a.leg) (x a.gap)) (face_mem S c h.left_leg)
    (riseEdge (x a.top) (x a.gap) (x ut))
    (fallEdge (x a.top) (x (d a.lab)) (x a.behindTop))
    (slotCell S (x (d a.lab)) (x 1) (obj a.lab) (hobj a.lab)) (hobj a.lab)
    (riseEdge (x a.leg) (x a.leg) (x 1)) (faceDual_mem S c (mul_one a.leg).symm)
    (fallEdge (x a.leg) (x b.leg) (x b.gap)) (face_mem S c h.middle_leg)
    (riseEdge (x b.top) (x b.gap) (x a.behindTop))
    (fallEdge (x b.top) (x (d b.lab)) (x b.behindTop))
    (slotCell S (x (d b.lab)) (x 1) (obj b.lab) (hobj b.lab)) (hobj b.lab)
    (riseEdge (x b.leg) (x b.leg) (x 1)) (faceDual_mem S c (mul_one b.leg).symm)
    (fallEdge (x b.leg) (x q) (x g)) (face_mem S c h.right_leg)
    (riseEdge (x qt) (x g) (x b.behindTop))
    (bendEdge (x b.top) (x b.gap) (x a.behindTop))
    (shutEdge N (x a.leg) (x b.leg) (x b.gap) (face_mem S c h.middle_leg))
    (fallEdge (x a.top) (x ac) (x b.top))
    (openEdge N (x (d a.lab)) (x ac) (x b.gap) (faceDual_mem S c h.crossGap_mul))
    (closeEdge (x 1) (x b.gap) (x be))
    (riseEdge (x b.leg) (x a.leg) (x be))
    (fallEdge (x 1) (x b.gap) (x be)) (face_mem S c (mul_inv_cancel _).symm)
    (riseEdge (x (d a.lab)) (x ac) (x b.gap)) (faceDual_mem S c h.crossGap_mul)
    (faceDual_mem S c (eq_mul_inv_of_mul_eq h.middle_leg.symm))
    _ _ (pairCell_bend_shut N (x b.leg) (x a.leg) (x b.gap) (x b.top) (x a.behindTop) _)
    (pairCell_open_close N (x ac) (x (d a.lab)) (x b.gap) (x 1) (x be) _ (hP h.crossGap_mul))
    (colour_saddle N (x ac) (x (d a.lab)) (x a.top) (x b.gap) (x b.top) (x a.behindTop)
      (face_mem S c (f 1)) (faceDual_mem S c (f 1)) h1 (hP h.crossGap_mul) (hd a.behindTop))
    (colour_saddleTurned N (x b.leg) (x a.leg) (x b.leg) (x b.gap) (x 1) (x be)
      (face_mem S c (f 0)) (faceDual_mem S c (f 0)) h1 (hP h.middle_leg) hnd (hT h.middle_leg).1
      (hT h.middle_leg).2.1 (hT h.middle_leg).2.2 (hd b.leg)) R
  have flips := flipProgramme_saddleRun S
    (Zi := leftObj S c d obj a.lab) (Zj := leftObj S c d obj b.lab)
    (path_mem S c a.leg) hBac (path_mem S c (crossLeg d a b))
    (fallEdge (x u) (x a.leg) (x a.gap)) (face_mem S c h.left_leg)
    (riseEdge (x a.top) (x a.gap) (x ut))
    (fallEdge (x a.top) (x ac) (x b.top))
    (fallEdge (x b.top) (x (d b.lab)) (x b.behindTop))
    (slotCell S (x (d b.lab)) (x 1) (obj b.lab) (hobj b.lab)) (hobj b.lab)
    (fallEdge (x 1) (x b.gap) (x be)) (face_mem S c (mul_inv_cancel _).symm)
    (riseEdge (x (d a.lab)) (x ac) (x b.gap)) (faceDual_mem S c h.crossGap_mul)
    (slotCell S (x (d a.lab)) (x 1) (obj a.lab) (hobj a.lab)) (hobj a.lab)
    (riseEdge (x a.leg) (x a.leg) (x 1)) (faceDual_mem S c (mul_one a.leg).symm)
    (riseEdge (x b.leg) (x a.leg) (x be))
    (faceDual_mem S c (eq_mul_inv_of_mul_eq h.middle_leg.symm))
    (fallEdge (x b.leg) (x q) (x g)) (face_mem S c h.right_leg)
    (riseEdge (x qt) (x g) (x b.behindTop))
    (fallEdge (x a.gap) (x ac) (x cp)) (face_mem S c (f 2))
    (riseEdge (x b.top) (x cp) (x ut))
    (fallEdge (x a.leg) (x q) (x qb)) (face_mem S c (f 3))
    (riseEdge (x g) (x qb) (x be)) (faceDual_mem S c (f 5))
    (riseEdge (x ac) (x ac) (x 1)) (faceDual_mem S c (mul_one ac).symm)
    (fallEdge (x ac) (x (d a.lab)) (x be)) (face_mem S c (f 6))
    (riseEdge (x (be * b.behindTop)) (x be) (x b.behindTop))
    (riseEdge (x qt) (x qb) (x (be * b.behindTop)))
    (riseEdge (x aN) (x ac) (x b.behindTop))
    (fallEdge (x aN) (x (d a.lab)) (x (be * b.behindTop)))
    (fallEdge (x u) (x (crossLeg d a b)) (x cp)) (face_mem S c h.cross.left_leg)
    (fallEdge (x (crossLeg d a b)) (x a.leg) (x ac)) (face_mem S c (f 7))
    (riseEdge (x (crossLeg d a b)) (x (crossLeg d a b)) (x 1))
    (faceDual_mem S c (mul_one _).symm)
    (fallEdge (x (crossLeg d a b)) (x a.leg) (x ac)) (face_mem S c (f 7))
    _ _ _ _ _ _ _
    (colour_turnLeftNeg N (x ac) (x a.gap) (x a.top) (x cp) (x b.top) (x ut) _ (hd a.top))
    (colour_turnLeftNeg N (x q) (x a.leg) (x b.leg) (x qb) (x g) (x be) _ (hd b.leg))
    (colour_turnRightNeg N (x ac) (x (d a.lab)) (x ac) (x b.gap) (x 1) (x be)
      (face_mem S c (f 4)) _ h1 (hP h.crossGap_mul) (hd b.gap))
    (colour_halfTurnedNeg N (x qb) (x g) (x qt) (x be) (x (be * b.behindTop)) (x b.behindTop)
      (face_mem S c (f 5)) _ h1 (hP h.crossNext_mul) (hd g))
    (colour_turnRight N (x (d a.lab)) (x ac) (x aN) (x be) (x (be * b.behindTop))
      (x b.behindTop) _ (hd be))
    (colour_uprightNeg N (x a.leg) (x (crossLeg d a b)) (x u) (x ac) (x a.gap) (x cp) _
      (hd a.gap))
    (colour_turnRight N (x a.leg) (x (crossLeg d a b)) (x (crossLeg d a b)) (x ac) (x ac) (x 1)
      _ (hd ac)) R
  dsimp only [windowProgramme]
  refine (congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_comp _ _ _)).trans
    ((Category.assoc _ _ _).trans ?_)
  refine ((congrArg (_ ≫ ·) saddles).trans ?_)
  refine (Linear.comp_smul ..).trans ((congrArg (_ • ·) flips).trans ?_)
  refine (smul_smul _ _ _).trans (congrArg₂ (· • ·) ?_ rfl)
  simp only [crossDims, crossTetra]
  ring!

/-- **The programme run backwards carries the other window to the first.** -/
theorem windowProgrammeBack_windowMap (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hnd : IsNonDegenerate C) (h : IsWindow d u ut a b g q qt) (R : C) :
    path [col S c u, col S c ut] ◁ windowProgrammeBack S c d obj hobj h R ≫
        windowMap S c d obj hobj u ut (crossLeft d a b) (crossRight d a b) (crossNext a q) q qt
          h.cross.left_leg h.cross.middle_leg h.cross.right_leg R =
      crossDimsBack S c (crossTetra d u ut a b g q qt) •
        (windowMap S c d obj hobj u ut a b g q qt h.left_leg h.middle_leg h.right_leg R ≫
          crossFront S (S.map_component a.leg (d a.lab) _ (leftObj_mem S c d obj hobj a.lab))
            (leftObj S c d obj b.lab) b.leg [col S c q, col S c qt] ▷ R) := by
  let x := col S c
  let N := NeutralBraiding.ofCrossed S
  let ac := crossGap d a b
  let be := b.gap⁻¹
  let qb := crossNext a q
  let cp := (crossLeft d a b).gap
  let aN := (crossRight d a b).top
  let f := crossTetra_face h
  have h1 : N.mem (𝟙_ C) := S.grading.unit_mem
  have hx := fun m => (c m).property
  have hmul := fun {m n e : G} (he : e = m * n) => (he ▸ hx e : S.grading.component (m * n) (x e))
  have hC := fun {m n e : G} (he : e = m * n) =>
    TensorCat.Grading.curl_mem S.grading (hx m) (hx n) (x02 := x e) (hmul he)
  have hP := fun {m n e : G} (he : e = m * n) =>
    TensorCat.Grading.reversedColour_mem S.grading (hx m) (hx n) (x02 := x e) (hmul he)
  have hd := fun m => loop_eq_scalarDim hunit (x m)
  obtain ⟨hBbcb, hBab'cb, hBabcb, hBac⟩ := saddlePaths_mem S c d h
  have saddles := saddleProgrammeBack_saddleRun S
    (Zi := leftObj S c d obj a.lab) (Zj := leftObj S c d obj b.lab)
    (path_mem S c a.leg) (path_mem S c b.leg) hBbcb hBab'cb hBabcb hBac
    (S.map_component a.leg (d a.lab) _ (leftObj_mem S c d obj hobj a.lab))
    (fallEdge (x u) (x a.leg) (x a.gap)) (face_mem S c h.left_leg)
    (riseEdge (x a.top) (x a.gap) (x ut))
    (fallEdge (x a.top) (x (d a.lab)) (x a.behindTop))
    (slotCell S (x (d a.lab)) (x 1) (obj a.lab) (hobj a.lab)) (hobj a.lab)
    (riseEdge (x a.leg) (x a.leg) (x 1)) (faceDual_mem S c (mul_one a.leg).symm)
    (fallEdge (x a.leg) (x b.leg) (x b.gap)) (face_mem S c h.middle_leg)
    (riseEdge (x b.top) (x b.gap) (x a.behindTop))
    (fallEdge (x b.top) (x (d b.lab)) (x b.behindTop))
    (slotCell S (x (d b.lab)) (x 1) (obj b.lab) (hobj b.lab)) (hobj b.lab)
    (riseEdge (x b.leg) (x b.leg) (x 1)) (faceDual_mem S c (mul_one b.leg).symm)
    (fallEdge (x b.leg) (x q) (x g)) (face_mem S c h.right_leg)
    (riseEdge (x qt) (x g) (x b.behindTop))
    (bendEdge (x b.top) (x b.gap) (x a.behindTop))
    (shutEdge N (x a.leg) (x b.leg) (x b.gap) (face_mem S c h.middle_leg))
    (fallEdge (x a.top) (x ac) (x b.top))
    (openEdge N (x (d a.lab)) (x ac) (x b.gap) (faceDual_mem S c h.crossGap_mul))
    (closeEdge (x 1) (x b.gap) (x be))
    (riseEdge (x b.leg) (x a.leg) (x be))
    (fallEdge (x 1) (x b.gap) (x be)) (face_mem S c (mul_inv_cancel _).symm)
    (riseEdge (x (d a.lab)) (x ac) (x b.gap)) (faceDual_mem S c h.crossGap_mul)
    (faceDual_mem S c (eq_mul_inv_of_mul_eq h.middle_leg.symm))
    _ _ (pairCell_bend_shut N (x b.leg) (x a.leg) (x b.gap) (x b.top) (x a.behindTop) _)
    (pairCell_open_close N (x ac) (x (d a.lab)) (x b.gap) (x 1) (x be) _ (hP h.crossGap_mul))
    (colour_saddleNeg N (x ac) (x (d a.lab)) (x a.top) (x b.gap) (x b.top) (x a.behindTop)
      (face_mem S c (f 1)) (faceDual_mem S c (f 1)) h1 (hP h.crossGap_mul) hnd
      (hC h.crossGap_mul).1 (hC h.crossGap_mul).2.1 (hC h.crossGap_mul).2.2 (hd ac))
    (colour_saddleTurnedNeg N (x b.leg) (x a.leg) (x b.leg) (x b.gap) (x 1) (x be)
      (face_mem S c (f 0)) h1 (hP h.middle_leg) (hd be)) R
  have flips := flipProgrammeBack_windowRun S
    (Zi := leftObj S c d obj a.lab) (Zj := leftObj S c d obj b.lab)
    (path_mem S c a.leg) hBac (path_mem S c (crossLeg d a b))
    (fallEdge (x u) (x a.leg) (x a.gap)) (face_mem S c h.left_leg)
    (riseEdge (x a.top) (x a.gap) (x ut))
    (fallEdge (x a.top) (x ac) (x b.top))
    (fallEdge (x b.top) (x (d b.lab)) (x b.behindTop))
    (slotCell S (x (d b.lab)) (x 1) (obj b.lab) (hobj b.lab)) (hobj b.lab)
    (fallEdge (x 1) (x b.gap) (x be)) (face_mem S c (mul_inv_cancel _).symm)
    (riseEdge (x (d a.lab)) (x ac) (x b.gap)) (faceDual_mem S c h.crossGap_mul)
    (slotCell S (x (d a.lab)) (x 1) (obj a.lab) (hobj a.lab)) (hobj a.lab)
    (riseEdge (x a.leg) (x a.leg) (x 1)) (faceDual_mem S c (mul_one a.leg).symm)
    (riseEdge (x b.leg) (x a.leg) (x be))
    (faceDual_mem S c (eq_mul_inv_of_mul_eq h.middle_leg.symm))
    (fallEdge (x b.leg) (x q) (x g)) (face_mem S c h.right_leg)
    (riseEdge (x qt) (x g) (x b.behindTop))
    (fallEdge (x a.gap) (x ac) (x cp)) (face_mem S c (f 2))
    (riseEdge (x b.top) (x cp) (x ut))
    (fallEdge (x a.leg) (x q) (x qb)) (face_mem S c (f 3))
    (riseEdge (x g) (x qb) (x be)) (faceDual_mem S c (f 5))
    (riseEdge (x ac) (x ac) (x 1)) (faceDual_mem S c (mul_one ac).symm)
    (fallEdge (x ac) (x (d a.lab)) (x be)) (face_mem S c (f 6))
    (riseEdge (x (be * b.behindTop)) (x be) (x b.behindTop))
    (riseEdge (x qt) (x qb) (x (be * b.behindTop)))
    (riseEdge (x aN) (x ac) (x b.behindTop))
    (fallEdge (x aN) (x (d a.lab)) (x (be * b.behindTop)))
    (fallEdge (x u) (x (crossLeg d a b)) (x cp)) (face_mem S c h.cross.left_leg)
    (fallEdge (x (crossLeg d a b)) (x a.leg) (x ac)) (face_mem S c (f 7))
    (riseEdge (x (crossLeg d a b)) (x (crossLeg d a b)) (x 1))
    (faceDual_mem S c (mul_one _).symm)
    (fallEdge (x (crossLeg d a b)) (x a.leg) (x ac)) (face_mem S c (f 7))
    _ _ _ _ _ _ _
    (colour_turnRight N (x ac) (x a.gap) (x a.top) (x cp) (x b.top) (x ut) _ (hd cp))
    (colour_turnRight N (x q) (x a.leg) (x b.leg) (x qb) (x g) (x be) _ (hd qb))
    (colour_turnLeft N (x ac) (x (d a.lab)) (x ac) (x b.gap) (x 1) (x be)
      (face_mem S c (f 4)) _ h1 (hP h.crossGap_mul) (hd ac))
    (colour_halfTurned N (x qb) (x g) (x qt) (x be) (x (be * b.behindTop)) (x b.behindTop)
      (face_mem S c (f 5)) _ h1 (hP h.crossNext_mul) (hd (be * b.behindTop)))
    (colour_turnLeftNeg N (x (d a.lab)) (x ac) (x aN) (x be) (x (be * b.behindTop))
      (x b.behindTop) _ (hd aN))
    (colour_upright N (x a.leg) (x (crossLeg d a b)) (x u) (x ac) (x a.gap) (x cp) _
      (hd (crossLeg d a b)))
    (colour_turnLeftNeg N (x a.leg) (x (crossLeg d a b)) (x (crossLeg d a b)) (x ac) (x ac) (x 1)
      _ (hd (crossLeg d a b))) R
  dsimp only [windowProgrammeBack]
  refine (congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_comp _ _ _)).trans
    ((Category.assoc _ _ _).trans ?_)
  refine ((congrArg (_ ≫ ·) flips).trans ?_)
  refine (Linear.comp_smul ..).trans ((congrArg (_ • ·) saddles).trans ?_)
  refine (smul_smul _ _ _).trans (congrArg₂ (· • ·) ?_ rfl)
  simp only [crossDimsBack, crossTetra]
  ring!

end DefectTQFT.BookPage

end
