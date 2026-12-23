/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.CrossingMaps

/-!
# The excursions at rest on the objects of a page

With the slots at rest a flip is made and undone.  At the two corners it meets neighbouring
objects of the sweep; for the further excursions of rows with at most one slot one object first
passes others, the bottom of the page in front and the top at the back.

## Main definitions

* `DefectTQFT.BookPage.pageObj`: the objects of a page.
* `DefectTQFT.BookPage.leftCorner`, `rightCorner`: the excursions at the corners.
* `DefectTQFT.BookPage.staticMap`: all excursions at rest, the first one on top.
-/

open CategoryTheory MonoidalCategory TensorCat
open DefectTQFT.BookCells DefectTQFT.NeutralBraiding

noncomputable section

universe w w' v u

namespace DefectTQFT.BookPage

variable {k : Type w} [Field k] {G : Type w'} [Group G] {ι : Type}

/-! ### The tetrahedra -/

/-- The tetrahedron at the left corner, before a row with the edge `leg` to the first corner. -/
def leftTetra (r : Rim G) (leg gap : G) : Tetra G :=
  ⟨r.bv, leg, r.bw, r.bv⁻¹ * leg, r.vw, gap⟩

/-- The tetrahedron at the right corner, after a row with the edge `last` across its last gap and
the edge `ut` to the top before it. -/
def rightTetra (r : Rim G) (last ut : G) : Tetra G :=
  ⟨last, r.gf, r.gt, last⁻¹ * r.gf, ut, r.ft⟩

/-- The tetrahedron in the middle of a row without slots. -/
def middleTetra (r : Rim G) (last : G) : Tetra G :=
  ⟨r.bg, r.bw, r.bg * r.gt, last, r.gt, r.wt⟩

variable (d : ι → G) (r : Rim G) (s : Block G ι) (last : G)

/-- With one slot: below on the right. -/
def lowRightTetra : Tetra G :=
  ⟨r.bg, s.leg, s.leg, r.bg⁻¹ * s.leg, last, 1⟩

/-- With one slot: above on the left. -/
def highLeftTetra : Tetra G :=
  ⟨d s.lab, s.gap, s.top, (d s.lab)⁻¹ * s.gap, s.behindTop, r.wt⟩

/-- With one slot, after the left corner: at the left upper corner. -/
def sideLeftTetra : Tetra G :=
  ⟨r.bv⁻¹ * s.leg, r.vw, r.vw * r.wt, s.gap, s.top, r.wt⟩

/-- With one slot, after the left corner: below on the left. -/
def lowLeftTetra : Tetra G :=
  ⟨r.bv, s.leg, s.leg, r.bv⁻¹ * s.leg, r.bv⁻¹ * s.leg, 1⟩

/-- With one slot, after the right corner: at the right lower corner. -/
def sideRightTetra : Tetra G :=
  ⟨r.bg, s.leg, r.bg * r.gf, last, r.gf, last⁻¹ * r.gf⟩

/-- With one slot, after the right corner: above on the right. -/
def highRightTetra : Tetra G :=
  ⟨d s.lab, d s.lab * (last⁻¹ * r.gf), s.top, last⁻¹ * r.gf, s.behindTop, r.ft⟩

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]
  (S : BraidedGCrossed k G C) (c : ∀ g, (S.grading.component g).FullSubcategory)
  (obj : ι → C) (hobj : ∀ a, S.grading.component 1 (obj a))

/-- The objects of a page. -/
abbrev pageObj (R : Row G ι) (h : IsRow d r R) : C :=
  (pageRun d r S c obj hobj R h).obj (𝟙_ C)

/-- A positive corner flip and back. -/
def cornerPair (T : Tetra G) (h : T.g02 = T.g01 * T.g12) :
    ((T013 S c T)ᘁ : C) ⊗ T023 S c T ⟶ ((T013 S c T)ᘁ : C) ⊗ T023 S c T :=
  negativeRight S c T h ≫ positiveLeft S c T h

/-- **The excursion at the left corner.** -/
def leftCorner (R : Row G ι) (h : IsRow d r R) :
    pageObj d r S c obj hobj R h ⟶ pageObj d r S c obj hobj R h :=
  couponFront (cornerPair S c (leftTetra r (nextLeg r R.blocks) (nextGap R.last R.blocks))
    (mul_inv_cancel_left _ _).symm) _

variable {d r last} in
/-- The excursion at the right corner in the rest of a row. -/
def rightCornerRest : ∀ (u ut : G) (l : List (Block G ι)) (h : IsRowFrom d r last u ut l),
    (restRun S c d obj hobj r u ut l h).obj (𝟙_ C) ⟶ (restRun S c d obj hobj r u ut l h).obj (𝟙_ C)
  | _, ut, [], _ =>
    _ ◁ couponFront (cornerPair S c (rightTetra r last ut) (mul_inv_cancel_left _ _).symm) _
  | _, _, s :: l, h => _ ◁ _ ◁ _ ◁ _ ◁ _ ◁ rightCornerRest s.leg s.behindTop l h.2.2.2

/-- **The excursion at the right corner.** -/
def rightCorner (R : Row G ι) (h : IsRow d r R) :
    pageObj d r S c obj hobj R h ⟶ pageObj d r S c obj hobj R h :=
  _ ◁ rightCornerRest S c obj hobj r.bw r.wt R.blocks h.2

/-- Without slots: the excursion in the middle. -/
def middleExcursion (h : IsRow d r (⟨[], last⟩ : Row G ι)) :
    pageObj d r S c obj hobj ⟨[], last⟩ h ⟶ pageObj d r S c obj hobj ⟨[], last⟩ h :=
  let f : (middleTetra r last).g02 = (middleTetra r last).g01 * (middleTetra r last).g12 := h.2.1
  _ ◁ couponFront (negativeLeft S c (middleTetra r last) f ≫
    positiveRight S c (middleTetra r last) f) _

/-! ### One slot -/

section OneSlot

variable {d r s last} (h : IsRow d r ⟨[s], last⟩)

/-- The excursion below on the right. -/
def lowRight : pageObj d r S c obj hobj ⟨[s], last⟩ h ⟶ pageObj d r S c obj hobj ⟨[s], last⟩ h :=
  let f : (lowRightTetra r s last).g02 =
      (lowRightTetra r s last).g01 * (lowRightTetra r s last).g12 := (mul_inv_cancel_left _ _).symm
  _ ◁ _ ◁ _ ◁ _ ◁ _ ◁ couponFront (positiveRight S c (lowRightTetra r s last) f ≫
    negativeLeft S c (lowRightTetra r s last) f) _

/-- The excursion above on the left. -/
def highLeft : pageObj d r S c obj hobj ⟨[s], last⟩ h ⟶ pageObj d r S c obj hobj ⟨[s], last⟩ h :=
  let f : (highLeftTetra d r s).g02 = (highLeftTetra d r s).g01 * (highLeftTetra d r s).g12 :=
    (mul_inv_cancel_left _ _).symm
  _ ◁ _ ◁ couponFront (positiveRight S c (highLeftTetra d r s) f ≫
    negativeLeft S c (highLeftTetra d r s) f) _

/-- The excursion at the left upper corner. -/
def sideLeft : pageObj d r S c obj hobj ⟨[s], last⟩ h ⟶ pageObj d r S c obj hobj ⟨[s], last⟩ h :=
  let e : s.leg = r.bv * (r.bv⁻¹ * s.leg) := (mul_inv_cancel_left _ _).symm
  let f : r.vw = r.bv⁻¹ * s.leg * s.gap := by
    rw [mul_assoc, ← h.2.1, h.1, inv_mul_cancel_left]
  couponFront (negativeRight S c (leftTetra r s.leg s.gap) e) _ ≫
    _ ◁ swapFront (NeutralBraiding.ofCrossed S) (faceDual_mem S c e) _ _ ≫
    couponFront (negativeLeft S c (sideLeftTetra r s) f ≫
      positiveRight S c (sideLeftTetra r s) f) _ ≫
    _ ◁ swapFrontInv (NeutralBraiding.ofCrossed S) (faceDual_mem S c e) _ _ ≫
    couponFront (positiveLeft S c (leftTetra r s.leg s.gap) e) _

/-- The excursion below on the left. -/
def lowLeft : pageObj d r S c obj hobj ⟨[s], last⟩ h ⟶ pageObj d r S c obj hobj ⟨[s], last⟩ h :=
  let N := NeutralBraiding.ofCrossed S
  let e : s.leg = r.bv * (r.bv⁻¹ * s.leg) := (mul_inv_cancel_left _ _).symm
  let hB := faceDual_mem S c e
  couponFront (negativeRight S c (leftTetra r s.leg s.gap) e) _ ≫
    _ ◁ swapFront N hB _ _ ≫ _ ◁ _ ◁ swapFront N hB _ _ ≫ _ ◁ _ ◁ _ ◁ swapFront N hB _ _ ≫
    _ ◁ _ ◁ _ ◁ _ ◁ couponFront (positiveHalf S c (lowLeftTetra r s) e ≫
      negativeHalf S c (lowLeftTetra r s) e) _ ≫
    _ ◁ _ ◁ _ ◁ swapFrontInv N hB _ _ ≫ _ ◁ _ ◁ swapFrontInv N hB _ _ ≫
    _ ◁ swapFrontInv N hB _ _ ≫
    couponFront (positiveLeft S c (leftTetra r s.leg s.gap) e) _

/-- The excursion at the right lower corner. -/
def sideRight : pageObj d r S c obj hobj ⟨[s], last⟩ h ⟶ pageObj d r S c obj hobj ⟨[s], last⟩ h :=
  let N := NeutralBraiding.ofCrossed S
  let e : r.gf = last * (last⁻¹ * r.gf) := (mul_inv_cancel_left _ _).symm
  let f : s.leg = r.bg * last := h.2.2.2.2.1
  let hD := faceDual_mem S c e
  _ ◁ _ ◁ _ ◁ _ ◁ _ ◁ _ ◁
    (_ ◁ couponFront (negativeRight S c (rightTetra r last s.behindTop) e) _ ≫
      _ ◁ swapFrontInv N hD _ _ ≫
      couponFront (negativeLeft S c (sideRightTetra r s last) f ≫
        positiveRight S c (sideRightTetra r s last) f) _ ≫
      _ ◁ swapFront N hD _ _ ≫
      _ ◁ couponFront (positiveLeft S c (rightTetra r last s.behindTop) e) _)

/-- The excursion above on the right. -/
def highRight : pageObj d r S c obj hobj ⟨[s], last⟩ h ⟶ pageObj d r S c obj hobj ⟨[s], last⟩ h :=
  let N := NeutralBraiding.ofCrossed S
  let e : r.gf = last * (last⁻¹ * r.gf) := (mul_inv_cancel_left _ _).symm
  let hi : N.mem (obj s.lab) := hobj s.lab
  let hB := faceDual_mem S c (mul_one s.leg).symm
  let hG := face_mem S c (show s.leg = r.bg * last from h.2.2.2.2.1)
  _ ◁ _ ◁ _ ◁
    (_ ◁ _ ◁ _ ◁ _ ◁ couponFront (negativeRight S c (rightTetra r last s.behindTop) e) _ ≫
      _ ◁ _ ◁ _ ◁ swapFront N hG _ _ ≫ _ ◁ _ ◁ swapFront N hB _ _ ≫ _ ◁ swapFront N hi _ _ ≫
      couponFront (positive S c (highRightTetra d r s last) rfl ≫
        negative S c (highRightTetra d r s last) rfl) _ ≫
      _ ◁ swapFrontInv N hi _ _ ≫ _ ◁ _ ◁ swapFrontInv N hB _ _ ≫
      _ ◁ _ ◁ _ ◁ swapFrontInv N hG _ _ ≫
      _ ◁ _ ◁ _ ◁ _ ◁ couponFront (positiveLeft S c (rightTetra r last s.behindTop) e) _)

end OneSlot

/-- **All excursions at rest**, the first one on top. -/
def staticMap : ∀ (R : Row G ι) (h : IsRow d r R),
    pageObj d r S c obj hobj R h ⟶ pageObj d r S c obj hobj R h
  | ⟨[], _⟩, h => middleExcursion d r _ S c obj hobj h ≫ rightCorner d r S c obj hobj _ h ≫
      leftCorner d r S c obj hobj _ h
  | ⟨[_], _⟩, h => highRight S c obj hobj h ≫ sideRight S c obj hobj h ≫
      lowLeft S c obj hobj h ≫ sideLeft S c obj hobj h ≫ highLeft S c obj hobj h ≫
      lowRight S c obj hobj h ≫ rightCorner d r S c obj hobj _ h ≫
      leftCorner d r S c obj hobj _ h
  | ⟨_ :: _ :: _, _⟩, h => rightCorner d r S c obj hobj _ h ≫ leftCorner d r S c obj hobj _ h

end DefectTQFT.BookPage

end
