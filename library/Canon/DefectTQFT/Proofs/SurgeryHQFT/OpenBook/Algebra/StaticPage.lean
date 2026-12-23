/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.StaticMaps
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.CrossingWindow
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookExcursions

/-!
# The excursions at rest keep the contraction of a page

A flip and the same flip undone carry two cells of the sweep to themselves, times the dimensions
of the two diagonals.  An excursion moves a triangle next to its partner before and moves it back
afterwards, so all excursions at rest together keep the contraction of a page, times the product
of all those dimensions.

## Main definitions

* `DefectTQFT.BookPage.cornerDims`, `DefectTQFT.BookPage.staticDims`: the products of dimensions.
* `DefectTQFT.BookPage.slotPage`: the contraction of a row with one slot, on flat paths.

## Main results

* `DefectTQFT.BookPage.staticMap_pageMap`: the excursions keep the contraction up to that factor.
-/

open CategoryTheory MonoidalCategory TensorCat
open DefectTQFT.BookCells DefectTQFT.NeutralBraiding

noncomputable section

universe w w' v u

namespace DefectTQFT.BookPage

variable {k : Type w} [Field k] {G : Type w'} [Group G] {ι : Type}
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]
  (S : BraidedGCrossed k G C) (c : ∀ g, (S.grading.component g).FullSubcategory)

/-- The two loops of a corner excursion: the diagonal that is flipped and the one in between. -/
def cornerDims (T : Tetra G) : k :=
  PivotalCategoryB.scalarDim k (col S c T.g12) * PivotalCategoryB.scalarDim k (col S c T.g03)

/-- The loops of the excursions at rest. -/
def staticDims (d : ι → G) (r : Rim G) : Row G ι → k
  | ⟨[], last⟩ =>
    let f := fun g => PivotalCategoryB.scalarDim k (col S c g)
    let m := middleTetra r last
    f m.g12 * f m.g03 * cornerDims S c (rightTetra r last r.wt) *
      cornerDims S c (leftTetra r r.bg last)
  | ⟨[s], last⟩ =>
    let f := fun g => PivotalCategoryB.scalarDim k (col S c g)
    let L := cornerDims S c (leftTetra r s.leg s.gap)
    let R := cornerDims S c (rightTetra r last s.behindTop)
    f (highRightTetra d r s last).g02 * f (highRightTetra d r s last).g13 * R *
      (f (sideRightTetra r s last).g03 * f (sideRightTetra r s last).g12 * R) *
      (f (lowLeftTetra r s).g02 * f (lowLeftTetra r s).g13 * L) *
      (f (sideLeftTetra r s).g03 * f (sideLeftTetra r s).g12 * L) *
      (f (highLeftTetra d r s).g03 * f (highLeftTetra d r s).g12) *
      (f (lowRightTetra r s last).g03 * f (lowRightTetra r s last).g12) * R * L
  | ⟨s :: s' :: l, last⟩ =>
    cornerDims S c (rightTetra r last ((s :: s' :: l).getLast (by simp)).behindTop) *
      cornerDims S c (leftTetra r s.leg s.gap)

variable [MonoidalLinear k C] [IsSpherical C]

/-! ### A flip and back on two cells -/

section Pairs

variable (T : Tetra G) (h : T.g02 = T.g01 * T.g12)
  (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))

omit [PivotalCategoryB C] [MonoidalLinear k C] [IsSpherical C] in
include h in
/-- The reversed colour of a triangle with product degrees has degree one. -/
theorem faceReversed_mem :
    S.grading.component 1 ((((col S c T.g12)ᘁ : C) ⊗ ((col S c T.g01)ᘁ : C)) ⊗
      (((col S c T.g02)ᘁ : C)ᘁ : C)) :=
  TensorCat.Grading.reversedColour_mem S.grading (c T.g01).property (c T.g12).property
    (h ▸ (c T.g02).property)

include hunit in
/-- The corner flip and back. -/
theorem cornerPair_pairCell :
    path [col S c T.g01, col S c T.g13] ◁ cornerPair S c T h ≫
        pairCell (riseEdge (col S c T.g03) (col S c T.g01) (col S c T.g13))
          (fallEdge (col S c T.g03) (col S c T.g02) (col S c T.g23)) =
      cornerDims S c T • pairCell (riseEdge (col S c T.g03) (col S c T.g01) (col S c T.g13))
          (fallEdge (col S c T.g03) (col S c T.g02) (col S c T.g23)) := by
  rw [show cornerDims S c T = PivotalCategoryB.scalarDim k (col S c T.g03) *
    PivotalCategoryB.scalarDim k (col S c T.g12) from mul_comm _ _]
  exact whiskerLeft_comp_sweep
    (colour_turnLeft (.ofCrossed S) _ (col S c T.g02) _ (col S c T.g12) _ (col S c T.g23)
      (face_mem S c h) (faceDual_mem S c h) S.grading.unit_mem (faceReversed_mem S c T h)
      (loop_eq_scalarDim hunit _))
    (colour_turnRightNeg (.ofCrossed S) _ (col S c T.g02) _ (col S c T.g12) _ (col S c T.g23)
      (face_mem S c h) (faceDual_mem S c h) S.grading.unit_mem (faceReversed_mem S c T h)
      (loop_eq_scalarDim hunit _))

include hunit in
/-- A middle flip and back. -/
theorem negativeLeft_positiveRight_pairCell :
    path [col S c T.g02, col S c T.g23] ◁ (negativeLeft S c T h ≫ positiveRight S c T h) ≫
        pairCell (before (.ofCrossed S) (fallEdge (col S c T.g02) (col S c T.g01) (col S c T.g12))
            (face_mem S c h) [col S c T.g23])
          (behind [col S c T.g01] (riseEdge (col S c T.g13) (col S c T.g12) (col S c T.g23))) =
      (PivotalCategoryB.scalarDim k (col S c T.g12) *
          PivotalCategoryB.scalarDim k (col S c T.g03)) •
        pairCell (before (.ofCrossed S) (fallEdge (col S c T.g02) (col S c T.g01) (col S c T.g12))
            (face_mem S c h) [col S c T.g23])
          (behind [col S c T.g01] (riseEdge (col S c T.g13) (col S c T.g12) (col S c T.g23))) :=
  whiskerLeft_comp_sweep
    (colour_turnRight (.ofCrossed S) _ _ (col S c T.g03) _ _ _ (face_mem S c h)
      (loop_eq_scalarDim hunit _))
    (colour_turnLeftNeg (.ofCrossed S) _ _ (col S c T.g03) _ _ _ (face_mem S c h)
      (loop_eq_scalarDim hunit _))

include hunit in
/-- The same flips in the other order. -/
theorem positiveRight_negativeLeft_pairCell :
    path [col S c T.g02, col S c T.g23] ◁ (positiveRight S c T h ≫ negativeLeft S c T h) ≫
        pairCell (riseEdge (col S c T.g03) (col S c T.g02) (col S c T.g23))
          (fallEdge (col S c T.g03) (col S c T.g01) (col S c T.g13)) =
      (PivotalCategoryB.scalarDim k (col S c T.g03) *
          PivotalCategoryB.scalarDim k (col S c T.g12)) •
        pairCell (riseEdge (col S c T.g03) (col S c T.g02) (col S c T.g23))
          (fallEdge (col S c T.g03) (col S c T.g01) (col S c T.g13)) :=
  whiskerLeft_comp_sweep
    (colour_turnLeftNeg (.ofCrossed S) _ _ _ (col S c T.g12) _ _ (face_mem S c h)
      (loop_eq_scalarDim hunit _))
    (colour_turnRight (.ofCrossed S) _ _ _ (col S c T.g12) _ _ (face_mem S c h)
      (loop_eq_scalarDim hunit _))

include hunit in
/-- A flip turned half round and back. -/
theorem positiveHalf_negativeHalf_pairCell :
    path [col S c T.g01, col S c T.g12, col S c T.g23] ◁
          (positiveHalf S c T h ≫ negativeHalf S c T h) ≫
        pairCell (before (.ofCrossed S) (riseEdge (col S c T.g02) (col S c T.g01) (col S c T.g12))
            (faceDual_mem S c h) [col S c T.g23])
          (riseEdge (col S c T.g03) (col S c T.g02) (col S c T.g23)) =
      (PivotalCategoryB.scalarDim k (col S c T.g02) *
          PivotalCategoryB.scalarDim k (col S c T.g13)) •
        pairCell (before (.ofCrossed S) (riseEdge (col S c T.g02) (col S c T.g01) (col S c T.g12))
            (faceDual_mem S c h) [col S c T.g23])
          (riseEdge (col S c T.g03) (col S c T.g02) (col S c T.g23)) :=
  whiskerLeft_comp_sweep
    (colour_halfTurnedNeg (.ofCrossed S) _ _ _ _ (col S c T.g13) _ (face_mem S c h)
      (faceDual_mem S c h) S.grading.unit_mem (faceReversed_mem S c T h)
      (loop_eq_scalarDim hunit _))
    (colour_halfTurned (.ofCrossed S) _ _ _ _ (col S c T.g13) _ (face_mem S c h)
      (faceDual_mem S c h) S.grading.unit_mem (faceReversed_mem S c T h)
      (loop_eq_scalarDim hunit _))

include hunit in
/-- An upright flip and back. -/
theorem positive_negative_pairCell :
    path [col S c T.g03] ◁ (positive S c T h ≫ negative S c T h) ≫
        pairCell (fallEdge (col S c T.g03) (col S c T.g01) (col S c T.g13))
          (behind [col S c T.g01] (fallEdge (col S c T.g13) (col S c T.g12) (col S c T.g23))) =
      (PivotalCategoryB.scalarDim k (col S c T.g13) *
          PivotalCategoryB.scalarDim k (col S c T.g02)) •
        pairCell (fallEdge (col S c T.g03) (col S c T.g01) (col S c T.g13))
          (behind [col S c T.g01] (fallEdge (col S c T.g13) (col S c T.g12) (col S c T.g23))) :=
  whiskerLeft_comp_sweep
    (colour_uprightNeg (.ofCrossed S) _ (col S c T.g02) _ _ _ _ (face_mem S c h)
      (loop_eq_scalarDim hunit _))
    (colour_upright (.ofCrossed S) _ (col S c T.g02) _ _ _ _ (face_mem S c h)
      (loop_eq_scalarDim hunit _))

end Pairs

variable (d : ι → G) (r : Rim G) {last : G} (obj : ι → C)
  (hobj : ∀ a, S.grading.component 1 (obj a))
  (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))

/-! ### The corners -/

omit [MonoidalLinear k C] [IsSpherical C] in
/-- What is done to the further objects may be done after a gap. -/
@[reassoc]
theorem whiskerLeft_gapMap (u g m ut mt : G) (h : u = m * g) {R R' : C} (f : R ⟶ R') :
    path [col S c u, col S c ut] ◁
        (triangle ((col S c u)ᘁ) (col S c m) (col S c g) ◁
          ((triangle ((col S c mt)ᘁ) (col S c g) (col S c ut))ᘁ : C) ◁ f) ≫
        gapMap S c u g m ut mt h R' =
      gapMap S c u g m ut mt h R ≫ path [col S c m, col S c mt] ◁ f := by
  rw [gapMap, gapMap]
  exact (whiskerLeft_sweep_assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (whiskerLeft_sweep _ _)).trans (Category.assoc _ _ _).symm)

omit [MonoidalLinear k C] [IsSpherical C] in
/-- What is done to the further objects may be done after a slot. -/
@[reassoc]
theorem whiskerLeft_slotMap (a : ι) (m mt bt : G) {R R' : C} (f : R ⟶ R') :
    path [col S c m, col S c mt] ◁
        (triangle ((col S c mt)ᘁ) (col S c (d a)) (col S c bt) ◁
          obj a ◁ ((triangle ((col S c m)ᘁ) (col S c m) (col S c 1))ᘁ : C) ◁ f) ≫
        slotMap S c d obj hobj a m mt bt R' =
      slotMap S c d obj hobj a m mt bt R ≫
        (S.action.F m).obj (leftObj S c d obj a) ◁ path [col S c m, col S c bt] ◁ f := by
  rw [slotMap, slotMap]
  simp only [Category.assoc]
  refine (whiskerLeft_sweep_assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (whiskerLeft_sweep_assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (associator_naturality_right_assoc _ _ _ _).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) ?_
  exact (whiskerLeft_comp _ _ _).symm.trans
    ((congrArg (_ ◁ ·) (whiskerLeft_sweep _ _)).trans (whiskerLeft_comp _ _ _))

include hunit in
/-- The excursion at the left corner keeps the contraction up to its loops. -/
theorem leftCorner_pageMap (R : Row G ι) (h : IsRow d r R) :
    path [col S c r.bv, col S c r.vw, col S c r.wt] ◁ leftCorner d r S c obj hobj R h ≫
        pageMap S c d r obj hobj R h (𝟙_ C) =
      cornerDims S c (leftTetra r (nextLeg r R.blocks) (nextGap R.last R.blocks)) •
        pageMap S c d r obj hobj R h (𝟙_ C) := by
  let T := leftTetra r (nextLeg r R.blocks) (nextGap R.last R.blocks)
  have flip := before_flip (.ofCrossed S)
    (cornerPair_pairCell S c T (mul_inv_cancel_left _ _).symm hunit)
    (faceDual_mem S c h.1) (face_mem S c h.2.gap_eq) (faceDual_mem S c h.1)
    (face_mem S c h.2.gap_eq) [col S c r.wt]
  rw [pageMap_eq, gapMap, Category.assoc]
  exact couponFront_sweep_then flip _ _

include hunit in
/-- The excursion at the right corner in the rest of a row keeps its contraction up to its
loops. -/
theorem rightCornerRest_tailMap : ∀ (u ut : G) (l : List (Block G ι))
    (h : IsRowFrom d r last u ut l),
    path [col S c u, col S c ut] ◁ rightCornerRest S c obj hobj u ut l h ≫
        gapMap S c u (nextGap last l) (nextLeg r l) ut (nextTop r l) h.gap_eq _ ≫
          tailMap S c d r obj hobj u ut l h (𝟙_ C) =
      cornerDims S c (rightTetra r last ((l.map Block.behindTop).getLastD ut)) •
        (gapMap S c u (nextGap last l) (nextLeg r l) ut (nextTop r l) h.gap_eq _ ≫
          tailMap S c d r obj hobj u ut l h (𝟙_ C))
  | u, ut, [], h => by
    let T := rightTetra r last ut
    have flip := behind_flip [col S c r.bg]
      (cornerPair_pairCell S c T (mul_inv_cancel_left _ _).symm hunit)
    rw [tailMap_nil]
    refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
      (((whiskerLeft_sweep_assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (couponFront_sweep_then flip (𝟙_ C) _)).trans
          (Linear.comp_smul ..))).trans (congrArg (_ • ·) (Category.assoc _ _ _).symm))
  | u, ut, s :: l, h => by
    rw [List.map_cons, List.getLastD_cons, tailMap_cons]
    refine (whiskerLeft_gapMap_assoc S c _ _ _ _ _ _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (whiskerLeft_slotMap_assoc S c d obj hobj _ _ _ _ _ _)).trans ?_
    refine (congrArg (fun z => _ ≫ _ ≫ z) ((whiskerLeft_comp_assoc _ _ _ _).symm.trans
      (congrArg (fun z => _ ◁ z ≫ _)
        (rightCornerRest_tailMap s.leg s.behindTop l h.2.2.2)))).trans ?_
    exact (congrArg (fun z => _ ≫ _ ≫ z)
      ((congrArg (· ≫ _) (MonoidalLinear.whiskerLeft_smul ..)).trans (Linear.smul_comp ..))).trans
        ((congrArg (_ ≫ ·) (Linear.comp_smul ..)).trans (Linear.comp_smul ..))

include hunit in
/-- The excursion at the right corner keeps the contraction up to its loops. -/
theorem rightCorner_pageMap (R : Row G ι) (h : IsRow d r R) :
    path [col S c r.bv, col S c r.vw, col S c r.wt] ◁ rightCorner d r S c obj hobj R h ≫
        pageMap S c d r obj hobj R h (𝟙_ C) =
      cornerDims S c (rightTetra r R.last ((R.blocks.map Block.behindTop).getLastD r.wt)) •
        pageMap S c d r obj hobj R h (𝟙_ C) := by
  rw [pageMap_eq]
  exact (whiskerLeft_sweep_assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (rightCornerRest_tailMap S c d r obj hobj hunit r.bw r.wt R.blocks h.2)).trans
      (Linear.comp_smul ..))

include hunit in
/-- Without slots: the excursion in the middle keeps the contraction up to its loops. -/
theorem middleExcursion_pageMap (h : IsRow d r (⟨[], last⟩ : Row G ι)) :
    path [col S c r.bv, col S c r.vw, col S c r.wt] ◁ middleExcursion d r last S c obj hobj h ≫
        pageMap S c d r obj hobj ⟨[], last⟩ h (𝟙_ C) =
      (PivotalCategoryB.scalarDim k (col S c (middleTetra r last).g12) *
          PivotalCategoryB.scalarDim k (col S c (middleTetra r last).g03)) •
        pageMap S c d r obj hobj ⟨[], last⟩ h (𝟙_ C) := by
  have flip := negativeLeft_positiveRight_pairCell S c (middleTetra r last) h.2.1 hunit
  rw [pageMap_eq, gapMap, Category.assoc]
  exact (whiskerLeft_sweep_assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (couponFront_sweep_then flip _ _)).trans (Linear.comp_smul ..))

/-! ### One slot -/

section OneSlot

variable {d r} {s : Block G ι} (h : IsRow d r (⟨[s], last⟩ : Row G ι))

/-- The nine cells of a row with one slot, what the slot leaves behind in front. -/
def slotPage (R : C) :
    path [col S c r.bv, col S c r.vw, col S c r.wt] ⊗ (pageRun d r S c obj hobj ⟨[s], last⟩ h).obj R ⟶
      path [(S.action.F s.leg).obj (leftObj S c d obj s.lab), col S c r.bg, col S c r.gf,
        col S c r.ft] ⊗ R :=
  let N := NeutralBraiding.ofCrossed S
  let x := col S c
  let Z := (S.action.F s.leg).obj (leftObj S c d obj s.lab)
  sweep (before N (riseEdge (x r.bw) (x r.bv) (x r.vw)) (faceDual_mem S c h.1) [x r.wt]) _ ≫
    sweep (before N (fallEdge (x r.bw) (x s.leg) (x s.gap)) (face_mem S c h.2.1) [x r.wt]) _ ≫
    sweep (behind [x s.leg] (riseEdge (x s.top) (x s.gap) (x r.wt))) _ ≫
    sweep (behind [x s.leg] (fallEdge (x s.top) (x (d s.lab)) (x s.behindTop))) _ ≫
    sweep (carry S (P := [x s.leg]) (before N (slotCell S (x (d s.lab)) (x 1) (obj s.lab)
      (hobj s.lab)) (hobj s.lab) [x s.behindTop]) (path_mem S c s.leg)) _ ≫
    sweep (behind [Z] (before N (riseEdge (x s.leg) (x s.leg) (x 1))
      (faceDual_mem S c (mul_one s.leg).symm) [x s.behindTop])) _ ≫
    sweep (behind [Z] (before N (fallEdge (x s.leg) (x r.bg) (x last))
      (face_mem S c h.2.2.2.2.1) [x s.behindTop])) _ ≫
    sweep (behind [Z, x r.bg] (riseEdge (x r.gt) (x last) (x s.behindTop))) _ ≫
    sweep (behind [Z, x r.bg] (fallEdge (x r.gt) (x r.gf) (x r.ft))) R

omit [MonoidalLinear k C] [IsSpherical C] in
/-- With one slot the contraction is the nine cells, bracketed. -/
theorem pageMap_eq_slotPage (R : C) :
    pageMap S c d r obj hobj ⟨[s], last⟩ h R =
      slotPage S c obj hobj h R ≫ (α_ _ _ R).hom ≫
        (S.action.F s.leg).obj (leftObj S c d obj s.lab) ◁
          (λ_ (path [col S c r.bg, col S c r.gf, col S c r.ft])).inv ▷ R ≫
        (α_ _ _ _).inv ≫ (α_ _ _ _).inv ▷ R := by
  rw [pageMap_eq, tailMap_cons, tailMap_nil]
  exact sweep_flatten _ _ _ _ _ _ _ _ _ _ _

include hunit in
/-- The excursion below on the right keeps the cells up to its loops. -/
theorem lowRight_slotPage :
    path [col S c r.bv, col S c r.vw, col S c r.wt] ◁ lowRight S c obj hobj h ≫
        slotPage S c obj hobj h (𝟙_ C) =
      (PivotalCategoryB.scalarDim k (col S c (lowRightTetra r s last).g03) *
          PivotalCategoryB.scalarDim k (col S c (lowRightTetra r s last).g12)) •
        slotPage S c obj hobj h (𝟙_ C) := by
  let N := NeutralBraiding.ofCrossed S
  have hR := faceDual_mem S c (mul_one s.leg).symm
  have hF := face_mem S c (show s.leg = r.bg * last from h.2.2.2.2.1)
  have flip := behind_flip [(S.action.F s.leg).obj (leftObj S c d obj s.lab)]
    (before_flip N (positiveRight_negativeLeft_pairCell S c
      (lowRightTetra r s last) (mul_inv_cancel_left _ _).symm hunit) hR hF hR hF
      [col S c s.behindTop])
  exact whiskerLeft_sweep_smul _ (whiskerLeft_sweep_smul _ (whiskerLeft_sweep_smul _
    (whiskerLeft_sweep_smul _ (whiskerLeft_sweep_smul _ (couponFront_sweep_then flip _ _)))))

include hunit in
/-- The excursion above on the left keeps the cells up to its loops. -/
theorem highLeft_slotPage :
    path [col S c r.bv, col S c r.vw, col S c r.wt] ◁ highLeft S c obj hobj h ≫
        slotPage S c obj hobj h (𝟙_ C) =
      (PivotalCategoryB.scalarDim k (col S c (highLeftTetra d r s).g03) *
          PivotalCategoryB.scalarDim k (col S c (highLeftTetra d r s).g12)) •
        slotPage S c obj hobj h (𝟙_ C) := by
  have flip := behind_flip [col S c s.leg] (positiveRight_negativeLeft_pairCell S c
    (highLeftTetra d r s) (mul_inv_cancel_left _ _).symm hunit)
  exact whiskerLeft_sweep_smul _ (whiskerLeft_sweep_smul _ (couponFront_sweep_then flip _ _))

omit [MonoidalLinear k C] [IsSpherical C] in
include h in
/-- The edge between the left corner and the gap before the slot. -/
theorem vw_eq : r.vw = r.bv⁻¹ * s.leg * s.gap := by
  rw [mul_assoc, ← h.2.1, h.1, inv_mul_cancel_left]

include hunit in
/-- The excursion at the left upper corner keeps the cells up to its loops. -/
theorem sideLeft_slotPage :
    path [col S c r.bv, col S c r.vw, col S c r.wt] ◁ sideLeft S c obj hobj h ≫
        slotPage S c obj hobj h (𝟙_ C) =
      (PivotalCategoryB.scalarDim k (col S c (sideLeftTetra r s).g03) *
          PivotalCategoryB.scalarDim k (col S c (sideLeftTetra r s).g12) *
          cornerDims S c (leftTetra r s.leg s.gap)) •
        slotPage S c obj hobj h (𝟙_ C) := by
  let N := NeutralBraiding.ofCrossed S
  let x := col S c
  let T := leftTetra r s.leg s.gap
  let x12 := x (r.bv⁻¹ * s.leg)
  have e : s.leg = r.bv * (r.bv⁻¹ * s.leg) := (mul_inv_cancel_left _ _).symm
  have hB := faceDual_mem S c e
  have hP := faceReversed_mem S c T e
  have h0 := faceDual_mem S c h.1
  have hF := face_mem S c h.2.1
  have hV := face_mem S c (vw_eq h)
  have hd := fun g => loop_eq_scalarDim hunit (x g)
  have eA := before_behind N (x r.bv) (fallEdge (x r.vw) x12 (x s.gap)) hV [x r.wt]
  have eB := before_before_two N (q := x s.gap) (riseEdge (x s.leg) (x r.bv) x12) hB [x r.wt]
  have hp := (before_flip N
    (colour_turnLeft N (x r.bv) (x s.leg) (x r.bw) x12 (x r.vw) (x s.gap) (face_mem S c e) hB
      S.grading.unit_mem hP (hd r.bw)) h0 hF hV hB [x r.wt]).trans
    (congrArg₂ (fun y z => _ • pairCell y z) eA eB)
  have hq := before_flip N
    (colour_turnRightNeg N (x r.bv) (x s.leg) (x r.bw) x12 (x r.vw) (x s.gap)
      (face_mem S c e) hB S.grading.unit_mem hP (hd (r.bv⁻¹ * s.leg))) hV hB h0 hF [x r.wt]
  simp only [behind_cons, behind_nil, List.cons_append, List.nil_append] at hq
  rw [eA, eB] at hq
  have hx := path_interchange N (R := [x s.gap, x r.wt]) (riseEdge (x s.leg) (x r.bv) x12)
    (riseEdge (x s.top) (x s.gap) (x r.wt)) hB
  have hf := behind_flip [x r.bv]
    (negativeLeft_positiveRight_pairCell S c (sideLeftTetra r s) (vw_eq h) hunit)
  refine (couponFront_sweep_conj N hp hx hf hq _).trans (congrArg (· • _) ?_)
  simp only [sideLeftTetra, cornerDims, leftTetra, x]
  ring

include hunit in
/-- The excursion below on the left keeps the cells up to its loops. -/
theorem lowLeft_slotPage :
    path [col S c r.bv, col S c r.vw, col S c r.wt] ◁ lowLeft S c obj hobj h ≫
        slotPage S c obj hobj h (𝟙_ C) =
      (PivotalCategoryB.scalarDim k (col S c (lowLeftTetra r s).g02) *
          PivotalCategoryB.scalarDim k (col S c (lowLeftTetra r s).g13) *
          cornerDims S c (leftTetra r s.leg s.gap)) •
        slotPage S c obj hobj h (𝟙_ C) := by
  let N := NeutralBraiding.ofCrossed S
  let x := col S c
  let T := leftTetra r s.leg s.gap
  let x12 := x (r.bv⁻¹ * s.leg)
  let Z := (S.action.F s.leg).obj (leftObj S c d obj s.lab)
  have e : s.leg = r.bv * (r.bv⁻¹ * s.leg) := (mul_inv_cancel_left _ _).symm
  have hB := faceDual_mem S c e
  have hP := faceReversed_mem S c T e
  have h0 := faceDual_mem S c h.1
  have hF := face_mem S c h.2.1
  have hV := face_mem S c (vw_eq h)
  have hC := faceDual_mem S c (mul_one s.leg).symm
  have hU : S.grading.component s.leg (path [x r.bv, x12]) := by
    have := path_mem_cons S (c r.bv).property (path_mem S c (r.bv⁻¹ * s.leg))
    rwa [mul_inv_cancel_left] at this
  have hd := fun g => loop_eq_scalarDim hunit (x g)
  have eA := before_behind N (x r.bv) (fallEdge (x r.vw) x12 (x s.gap)) hV [x r.wt]
  have eB := before_before_two N (q := x s.gap) (riseEdge (x s.leg) (x r.bv) x12) hB [x r.wt]
  have eC := before_before_two N (q := x 1) (riseEdge (x s.leg) (x r.bv) x12) hB [x s.behindTop]
  have hp := (before_flip N
    (colour_turnLeft N (x r.bv) (x s.leg) (x r.bw) x12 (x r.vw) (x s.gap) (face_mem S c e) hB
      S.grading.unit_mem hP (hd r.bw)) h0 hF hV hB [x r.wt]).trans
    (congrArg₂ (fun y z => _ • pairCell y z) eA eB)
  have hq := before_flip N
    (colour_turnRightNeg N (x r.bv) (x s.leg) (x r.bw) x12 (x r.vw) (x s.gap)
      (face_mem S c e) hB S.grading.unit_mem hP (hd (r.bv⁻¹ * s.leg))) hV hB h0 hF [x r.wt]
  simp only [behind_cons, behind_nil, List.cons_append, List.nil_append] at hq
  rw [eA, eB] at hq
  have hx₂ := path_interchange N (R := [x s.gap, x r.wt]) (riseEdge (x s.leg) (x r.bv) x12)
    (riseEdge (x s.top) (x s.gap) (x r.wt)) hB
  have hx₃ := path_interchange N (R := [x s.top]) (riseEdge (x s.leg) (x r.bv) x12)
    (fallEdge (x s.top) (x (d s.lab)) (x s.behindTop)) hB
  have hx₄ := carry_interchange S (R := [x (d s.lab), x s.behindTop])
    (riseEdge (x s.leg) (x r.bv) x12) hB
    (before N (slotCell S (x (d s.lab)) (x 1) (obj s.lab) (hobj s.lab)) (hobj s.lab)
      [x s.behindTop]) hU (path_mem S c s.leg)
  have hf := before_flip N
    (positiveHalf_negativeHalf_pairCell S c (lowLeftTetra r s) e hunit) hB hC hB hC [x s.behindTop]
  refine (couponFront_sweep_conj_three N hp hx₂ hx₃ hx₄
    (behind_flip [Z] (flip_congr hf eC rfl)) hq _).trans
    (congrArg (· • _) ?_)
  simp only [lowLeftTetra, cornerDims, leftTetra, x]
  ring

include hunit in
/-- The excursion at the right lower corner keeps the cells up to its loops. -/
theorem sideRight_slotPage :
    path [col S c r.bv, col S c r.vw, col S c r.wt] ◁ sideRight S c obj hobj h ≫
        slotPage S c obj hobj h (𝟙_ C) =
      (PivotalCategoryB.scalarDim k (col S c (sideRightTetra r s last).g03) *
          PivotalCategoryB.scalarDim k (col S c (sideRightTetra r s last).g12) *
          cornerDims S c (rightTetra r last s.behindTop)) •
        slotPage S c obj hobj h (𝟙_ C) := by
  let N := NeutralBraiding.ofCrossed S
  let x := col S c
  let T := rightTetra r last s.behindTop
  let x12 := x (last⁻¹ * r.gf)
  let Z := (S.action.F s.leg).obj (leftObj S c d obj s.lab)
  have e : r.gf = last * (last⁻¹ * r.gf) := (mul_inv_cancel_left _ _).symm
  have f : s.leg = r.bg * last := h.2.2.2.2.1
  have hD := faceDual_mem S c e
  have hG := face_mem S c f
  have hP := faceReversed_mem S c T e
  have hd := fun g => loop_eq_scalarDim hunit (x g)
  have hp := behind_flip [Z, x r.bg]
    (colour_turnLeft N (x last) (x r.gf) (x r.gt) x12 (x s.behindTop) (x r.ft) (face_mem S c e) hD
      S.grading.unit_mem hP (hd r.gt))
  have hq := behind_flip [Z, x r.bg]
    (colour_turnRightNeg N (x last) (x r.gf) (x r.gt) x12 (x s.behindTop) (x r.ft)
      (face_mem S c e) hD S.grading.unit_mem hP (hd (last⁻¹ * r.gf)))
  have hx := behind_exchange [Z] (path_interchange N (R := [x s.behindTop])
    (fallEdge (x s.leg) (x r.bg) (x last)) (fallEdge (x s.behindTop) x12 (x r.ft)) hG)
  have hf := before_flip N
    (negativeLeft_positiveRight_pairCell S c (sideRightTetra r s last) f hunit)
    hG hD hG hD [x r.ft]
  have eC := before_before_one N (q := x12) (fallEdge (x s.leg) (x r.bg) (x last)) hG [x r.ft]
  have eD := before_behind N (x r.bg) (riseEdge (x r.gf) (x last) x12) hD [x r.ft]
  refine (whiskerLeft_sweep_smul _ (whiskerLeft_sweep_smul _ (whiskerLeft_sweep_smul _
    (whiskerLeft_sweep_smul _ (whiskerLeft_sweep_smul _ (whiskerLeft_sweep_smul _
      (couponFront_sweep_conj_swap N hD hp hx (behind_flip [Z] (flip_congr hf eC eD)) hq
        (𝟙_ C)))))))).trans (congrArg (· • _) ?_)
  simp only [sideRightTetra, cornerDims, rightTetra, x]
  ring

include hunit in
/-- The excursion above on the right keeps the cells up to its loops. -/
theorem highRight_slotPage :
    path [col S c r.bv, col S c r.vw, col S c r.wt] ◁ highRight S c obj hobj h ≫
        slotPage S c obj hobj h (𝟙_ C) =
      (PivotalCategoryB.scalarDim k (col S c (highRightTetra d r s last).g02) *
          PivotalCategoryB.scalarDim k (col S c (highRightTetra d r s last).g13) *
          cornerDims S c (rightTetra r last s.behindTop)) •
        slotPage S c obj hobj h (𝟙_ C) := by
  let N := NeutralBraiding.ofCrossed S
  let x := col S c
  let T := rightTetra r last s.behindTop
  let x12 := x (last⁻¹ * r.gf)
  let Z := (S.action.F s.leg).obj (leftObj S c d obj s.lab)
  let σ := slotCell S (x (d s.lab)) (x 1) (obj s.lab) (hobj s.lab)
  have e : r.gf = last * (last⁻¹ * r.gf) := (mul_inv_cancel_left _ _).symm
  have hD := faceDual_mem S c e
  have hG := face_mem S c (show s.leg = r.bg * last from h.2.2.2.2.1)
  have hB := faceDual_mem S c (mul_one s.leg).symm
  have hP := faceReversed_mem S c T e
  have hd := fun g => loop_eq_scalarDim hunit (x g)
  have hp := behind_flip [Z, x r.bg]
    (colour_turnLeft N (x last) (x r.gf) (x r.gt) x12 (x s.behindTop) (x r.ft) (face_mem S c e) hD
      S.grading.unit_mem hP (hd r.gt))
  have hq := behind_flip [Z, x r.bg]
    (colour_turnRightNeg N (x last) (x r.gf) (x r.gt) x12 (x s.behindTop) (x r.ft)
      (face_mem S c e) hD S.grading.unit_mem hP (hd (last⁻¹ * r.gf)))
  let ψ := fallEdge (x s.behindTop) x12 (x r.ft)
  have hx₃ := behind_exchange [Z] (path_interchange N (R := [x s.behindTop])
    (fallEdge (x s.leg) (x r.bg) (x last)) ψ hG)
  have hx₂ := behind_exchange [Z] (path_interchange N (R := [x s.behindTop])
    (riseEdge (x s.leg) (x s.leg) (x 1)) ψ hB)
  have hx₁ := (congrArg (fun y => pairCell y _)
      (before_carry S σ (hobj s.lab) (path_mem S c s.leg) [x s.behindTop]).symm).trans
    (path_interchange N (carry S (P := [x s.leg]) σ (path_mem S c s.leg)) ψ (hobj s.lab))
  have hf := behind_flip [x s.leg]
    (positive_negative_pairCell S c (highRightTetra d r s last) rfl hunit)
  refine (whiskerLeft_sweep_smul _ (whiskerLeft_sweep_smul _ (whiskerLeft_sweep_smul _
    (couponFront_sweep_conj_last N hp hx₃ hx₂ hx₁ hf hq (𝟙_ C))))).trans
      (congrArg (· • _) ?_)
  simp only [highRightTetra, cornerDims, rightTetra, x]
  ring

omit [MonoidalLinear k C] [IsSpherical C] in
/-- What keeps the cells of a row with one slot keeps its contraction. -/
theorem pageMap_of_slotPage {f : pageObj d r S c obj hobj ⟨[s], last⟩ h ⟶
      pageObj d r S c obj hobj ⟨[s], last⟩ h} {a : k}
    (hf : path [col S c r.bv, col S c r.vw, col S c r.wt] ◁ f ≫ slotPage S c obj hobj h (𝟙_ C) =
      a • slotPage S c obj hobj h (𝟙_ C)) :
    path [col S c r.bv, col S c r.vw, col S c r.wt] ◁ f ≫
        pageMap S c d r obj hobj ⟨[s], last⟩ h (𝟙_ C) =
      a • pageMap S c d r obj hobj ⟨[s], last⟩ h (𝟙_ C) := by
  rw [pageMap_eq_slotPage]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) hf).trans (Linear.smul_comp ..))

end OneSlot

include hunit in
/-- **The excursions at rest keep the contraction of a page**, up to their loops. -/
theorem staticMap_pageMap : ∀ (R : Row G ι) (h : IsRow d r R),
    path [col S c r.bv, col S c r.vw, col S c r.wt] ◁ staticMap d r S c obj hobj R h ≫
        pageMap S c d r obj hobj R h (𝟙_ C) =
      staticDims S c d r R • pageMap S c d r obj hobj R h (𝟙_ C)
  | ⟨[], last⟩, h => by
    have hl := leftCorner_pageMap S c d r obj hobj hunit _ h
    have hr := rightCorner_pageMap S c d r obj hobj hunit _ h
    refine (whiskerLeft_comp_sweep (whiskerLeft_comp_sweep hl hr)
      (middleExcursion_pageMap S c d r obj hobj hunit h)).trans (congrArg (· • _) ?_)
    simp only [staticDims, nextLeg, nextGap, List.map_nil, List.getLastD_nil]
    ring
  | ⟨[s], last⟩, h => by
    have hl := leftCorner_pageMap S c d r obj hobj hunit _ h
    have hr := rightCorner_pageMap S c d r obj hobj hunit _ h
    have h₁ := pageMap_of_slotPage S c obj hobj h (lowRight_slotPage S c obj hobj hunit h)
    have h₂ := pageMap_of_slotPage S c obj hobj h (highLeft_slotPage S c obj hobj hunit h)
    have h₃ := pageMap_of_slotPage S c obj hobj h (sideLeft_slotPage S c obj hobj hunit h)
    have h₄ := pageMap_of_slotPage S c obj hobj h (lowLeft_slotPage S c obj hobj hunit h)
    have h₅ := pageMap_of_slotPage S c obj hobj h (sideRight_slotPage S c obj hobj hunit h)
    have h₆ := pageMap_of_slotPage S c obj hobj h (highRight_slotPage S c obj hobj hunit h)
    refine (whiskerLeft_comp_sweep (whiskerLeft_comp_sweep (whiskerLeft_comp_sweep
      (whiskerLeft_comp_sweep (whiskerLeft_comp_sweep (whiskerLeft_comp_sweep
        (whiskerLeft_comp_sweep hl hr) h₁) h₂) h₃) h₄) h₅) h₆).trans (congrArg (· • _) ?_)
    simp only [staticDims, nextLeg, nextGap, List.map_cons, List.map_nil, List.getLastD_cons,
      List.getLastD_nil]
    ring
  | ⟨s :: s' :: l, last⟩, h => by
    have hl := leftCorner_pageMap S c d r obj hobj hunit _ h
    have hr := rightCorner_pageMap S c d r obj hobj hunit _ h
    refine (whiskerLeft_comp_sweep hl hr).trans (congrArg (· • _) ?_)
    have e : ((s :: s' :: l).map Block.behindTop).getLastD r.wt =
        ((s :: s' :: l).getLast (by simp)).behindTop := by
      rw [List.getLastD_eq_getLast?, List.getLast?_map, List.getLast?_eq_some_getLast (by simp)]
      rfl
    simp only [staticDims, nextLeg, nextGap, e]
    ring

end DefectTQFT.BookPage

end
