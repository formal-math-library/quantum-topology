/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.CutFlags
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.FlipPairs

/-!
# The excursions at rest absorb the cuts of the corners

The excursion at each corner absorbs the cut of the diagonal there.  For a row of at least two
slots these two are all the excursions at rest; without slots a third one, in the middle, absorbs
the cut across the gap.

## Main definitions

* `DefectTQFT.BookPage.Cuts.clearLast`: the cuts left by the right corner.

## Main results

* `DefectTQFT.BookPage.leftCorner_absorbs`, `rightCorner_absorbs`: the two corners.
* `DefectTQFT.BookPage.staticMap_absorbs_of_two`, `staticMap_absorbs_zero`: at least two slots,
  none.
* `DefectTQFT.BookPage.cutPage_congr`: only the cuts at the slots of a row matter.
-/

open CategoryTheory MonoidalCategory TensorCat
open DefectTQFT.BookCells DefectTQFT.NeutralBraiding
open DefectTQFT.BookCells.Run (Absorbs)

noncomputable section

universe w w' v u

namespace DefectTQFT.BookPage

/-- The cuts of a row of `n` slots left by the excursion at the right corner. -/
def Cuts.clearLast (n : ℕ) (F : Cuts) : Cuts :=
  ⟨F.corner, F.gap, F.top && decide (n ≠ 0), fun j =>
    { F.blocks j with top := (F.blocks j).top && decide (j + 1 ≠ n) }⟩

/-- The right corner behind the first slot. -/
theorem Cuts.tail_clearLast (n : ℕ) (F : Cuts) :
    (F.clearLast (n + 1)).tail = F.tail.clearLast n := by
  simp [Cuts.tail, Cuts.clearLast, eq_comm]

variable {k : Type w} [Field k] {G : Type w'} [Group G] {ι : Type} {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C]
  (S : BraidedGCrossed k G C) (c : ∀ g, (S.grading.component g).FullSubcategory)
  (hdim : ∀ g, ∃ a : k, η_ (col S c g) ((col S c g)ᘁ : C) ≫ leftEv (col S c g) = a • 𝟙 (𝟙_ C))
  (κ : ∀ g, EdgeCut S (col S c g)) (d : ι → G) (r : Rim G) (obj : ι → C)
  (hobj : ∀ a, S.grading.component 1 (obj a))

omit [Preadditive C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] in
/-- A coupon in front of equal objects. -/
theorem couponFront_congr {A B A' B' X Y : C} (f : A' ⊗ B' ⟶ A ⊗ B) (e : X = Y)
    (p : A' ⊗ (B' ⊗ Y) = A' ⊗ (B' ⊗ X)) (q : A ⊗ (B ⊗ X) = A ⊗ (B ⊗ Y)) :
    couponFront f Y = eqToHom p ≫ couponFront f X ≫ eqToHom q := by
  subst e; simp

omit [MonoidalLinear k C] in
/-- The cuts behind the last slot do not matter. -/
theorem cutTail_congr_of_lt {last : G} : ∀ (u ut : G) (l : List (Block G ι))
    (h : IsRowFrom d r last u ut l) {F F' : ℕ → SlotCuts} (_ : ∀ j < l.length, F j = F' j),
    cutTail S c κ d r obj hobj F u ut l h = cutTail S c κ d r obj hobj F' u ut l h
  | _, _, [], _, _, _, _ => rfl
  | _, _, s :: l, h, _, _, e => by
    simp only [cutTail]
    rw [e 0 (by simp), cutTail_congr_of_lt s.leg s.behindTop l h.2.2.2
      (fun j hj => e (j + 1) (by simpa using hj))]

omit [MonoidalLinear k C] in
/-- **Only the cuts at the slots of a row matter.** -/
theorem cutPage_congr {F F' : Cuts} (R : Row G ι) (h : IsRow d r R) (hc : F.corner = F'.corner)
    (hg : F.gap = F'.gap) (ht : F.top = F'.top)
    (hb : ∀ j < R.blocks.length, F.blocks j = F'.blocks j) :
    cutPage S c κ d r obj hobj F R h = cutPage S c κ d r obj hobj F' R h := by
  simp only [cutPage, cutRest]
  rw [hc, hg, ht, cutTail_congr_of_lt S c κ d r obj hobj r.bw r.wt R.blocks h.2 hb]

include hdim in
/-- **The excursion at the left corner absorbs the cut of the diagonal there.** -/
theorem leftCorner_absorbs (F : Cuts) (R : Row G ι) (h : IsRow d r R) :
    Absorbs (𝟙_ C) (cutPage S c κ d r obj hobj F R h)
      (cutPage S c κ d r obj hobj { F with corner := false } R h)
      (leftCorner d r S c obj hobj R h) := by
  let x := col S c
  let m := nextLeg r R.blocks
  let g := nextGap R.last R.blocks
  have hR := faceDual_mem S c h.1
  have hF := face_mem S c h.2.gap_eq
  have t := ((cornerPair_cut S c hdim (leftTetra r m g) (mul_inv_cancel_left _ _).symm
      (cutAt S c κ F.corner r.bw)).postCut (cutCarry S (cutEdge (cutAt S c κ F.gap g).map [])
        (component_path_singleton S (c m).property))).beforeEdges
    (.ofCrossed S) hR hF hR hF [x r.wt]
  refine Absorbs.congr (g := ?g) ?a (obj_cutPage S c κ d r obj hobj
      { F with corner := false } R h (𝟙_ C)).symm (obj_cutPage S c κ d r obj hobj F R h (𝟙_ C)) ?_
  case a => exact (t.similar (.refl _) (.refl _)
      ((Step.sim_riseHigh_trivial (riseStep S x r.bw r.bv r.vw) (cutAt S c κ false r.bw)
        rfl).before _ hR _) (.refl _)).absorbs _
  exact couponFront_congr _
    (congrArg (_ ⊗ ·) (obj_cutTail S c κ d r obj hobj F.blocks r.bw r.wt R.blocks h.2 (𝟙_ C)))
    _ _

include hdim in
/-- The excursion at the right corner in the rest of a row. -/
theorem rightCornerRest_absorbs {last : G} : ∀ (u ut : G) (l : List (Block G ι))
    (h : IsRowFrom d r last u ut l) (F : Cuts),
    Absorbs (𝟙_ C) (cutRest S c κ d r obj hobj F.gap F.top F.blocks u ut l h)
      (cutRest S c κ d r obj hobj (F.clearLast l.length).gap (F.clearLast l.length).top
        (F.clearLast l.length).blocks u ut l h)
      (rightCornerRest S c obj hobj u ut l h)
  | u, ut, [], h, F => by
    let x := col S c
    have hb := path_mem S c r.bg
    have t := ((cornerPair_cut S c hdim (rightTetra r last ut) (mul_inv_cancel_left _ _).symm
        (cutAt S c κ F.top r.gt)).carryEdges S (P := [x r.bg]) hb).similar (.refl _) (.refl _)
      ((Step.sim_riseHigh_trivial (riseStep S x r.gt last ut) (cutAt S c κ false r.gt)
        rfl).carry S hb) (.refl _)
    simp only [Cuts.clearLast, List.length_nil, ne_eq, not_true_eq_false, decide_false,
      Bool.and_false]
    exact (t.absorbs _).cons _
  | u, ut, s :: l, h, F => by
    have ih := rightCornerRest_absorbs s.leg s.behindTop l h.2.2.2 F.tail
    rw [← Cuts.tail_clearLast] at ih
    have e : (F.clearLast (s :: l).length).top = F.top := by simp [Cuts.clearLast]
    rw [e]
    exact ((((ih.cons _).cons _).cons _).cons _).cons _

include hdim in
/-- **The excursion at the right corner absorbs the cut of the diagonal there.** -/
theorem rightCorner_absorbs (F : Cuts) (R : Row G ι) (h : IsRow d r R) :
    Absorbs (𝟙_ C) (cutPage S c κ d r obj hobj F R h)
      (cutPage S c κ d r obj hobj (F.clearLast R.blocks.length) R h)
      (rightCorner d r S c obj hobj R h) :=
  (rightCornerRest_absorbs S c hdim κ d r obj hobj r.bw r.wt R.blocks h.2 F).cons _

include hdim in
/-- **The excursions at rest of a row with at least two slots.** -/
theorem staticMap_absorbs_of_two (F : Cuts) : ∀ (R : Row G ι) (h : IsRow d r R),
    2 ≤ R.blocks.length →
    Absorbs (𝟙_ C) (cutPage S c κ d r obj hobj F R h)
      (cutPage S c κ d r obj hobj (Cuts.clearLast R.blocks.length { F with corner := false }) R h)
      (staticMap d r S c obj hobj R h)
  | ⟨a :: b :: l, last⟩, h, _ =>
    (leftCorner_absorbs S c hdim κ d r obj hobj F _ h).trans
      (rightCorner_absorbs S c hdim κ d r obj hobj { F with corner := false } _ h)
  | ⟨[], _⟩, _, hn => absurd hn (by simp)
  | ⟨[_], _⟩, _, hn => absurd hn (by simp)

include hdim in
/-- **The excursions at rest of a row without slots absorb all its cuts.** -/
theorem staticMap_absorbs_zero {last : G} (F : Cuts) (h : IsRow d r (⟨[], last⟩ : Row G ι)) :
    Absorbs (𝟙_ C) (cutPage S c κ d r obj hobj F ⟨[], last⟩ h)
      (cutPage S c κ d r obj hobj noCuts ⟨[], last⟩ h)
      (staticMap d r S c obj hobj ⟨[], last⟩ h) := by
  let x := col S c
  have hG := face_mem S c h.2.1
  have hb := path_mem S c r.bg
  have t := (middle_cutHigh S c hdim (middleTetra r last) h.2.1
      (cutAt S c κ F.gap last)).similar (.refl _)
    ((Step.sim_riseHigh_trivial (riseStep S x r.gt last r.wt) (cutAt S c κ false r.gt)
      rfl).carry S hb)
    ((Step.sim_fallHigh_trivial (fallStep S x r.bw r.bg last) (c r.bg).property
      (cutAt S c κ false last) rfl).before _ hG [x r.wt])
    ((Step.sim_riseHigh_trivial (riseStep S x r.gt last r.wt) (cutAt S c κ false r.gt)
      rfl).carry S hb)
  have hm : Absorbs (𝟙_ C)
      (cutPage S c κ d r obj hobj ⟨false, F.gap, false, F.blocks⟩ ⟨[], last⟩ h)
      (cutPage S c κ d r obj hobj noCuts ⟨[], last⟩ h)
      (middleExcursion d r last S c obj hobj h) := (t.absorbs _).cons _
  refine Absorbs.congr (((leftCorner_absorbs S c hdim κ d r obj hobj F _ h).trans
    (rightCorner_absorbs S c hdim κ d r obj hobj { F with corner := false } _ h)).trans
      (by simpa [Cuts.clearLast] using hm)) rfl rfl ?_
  simp [staticMap]

end DefectTQFT.BookPage

end
