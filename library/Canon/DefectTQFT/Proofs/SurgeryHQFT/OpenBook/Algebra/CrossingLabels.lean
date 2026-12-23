/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.CrossingMaps
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookWindowCoupons

/-!
# The window of two slots with the names of its corners

A window of a row has the degrees of the edges of a crossing, the lower sides of its slits of
degree one.  The programme of the crossing in the row is then that of the window with colours.

## Main definitions

* `DefectTQFT.BookPage.IsWindow.labels`: the degrees named by their corners.

## Main results

* `DefectTQFT.BookPage.windowProgramme_eq`, `windowProgrammeBack_eq`: the programmes.
-/

open CategoryTheory MonoidalCategory TensorCat
open DefectTQFT.BookCells DefectTQFT.NeutralBraiding

noncomputable section

universe w w' v u

namespace DefectTQFT.BookPage

variable {G : Type w'} [Group G] {ι : Type} {d : ι → G} {u ut : G} {a b : Block G ι} {g q qt : G}

/-- The degrees of a window named by the corners of the crossing. -/
@[simps]
def IsWindow.labels (h : IsWindow d u ut a b g q qt) : WindowLabels G where
  Bp := u
  pT := ut
  Ba := a.leg
  ap := a.gap
  aT := a.top
  ab := d a.lab
  ab' := 1
  bT := a.behindTop
  Bb := a.leg
  Bc := b.leg
  cb := b.gap
  cT := b.top
  ce := d b.lab
  ce' := 1
  eT := b.behindTop
  Be := b.leg
  Bq := q
  qe := g
  qT := qt
  tri₀ := h.left_leg
  tri₁ := h.left_top
  tri₂ := (mul_one _).symm
  tri₃ := h.left_slot
  tri₄ := h.middle_leg
  tri₅ := h.middle_top
  tri₆ := (mul_one _).symm
  tri₇ := h.right_slot
  tri₈ := h.right_leg
  tri₉ := h.right_top
  ac := crossGap d a b
  be := b.gap⁻¹
  cp := (crossLeft d a b).gap
  qb := crossNext a q
  ae := crossGap d a b
  aN := (crossRight d a b).top
  bN := (crossRight d a b).behindTop
  Bn := crossLeg d a b
  En := crossLeg d a b
  tri_ac' := h.crossGap_mul
  tri_be := (mul_inv_cancel _).symm
  tri_cp := (mul_inv_cancel_left _ _).symm
  tri_qb := (mul_inv_cancel_left _ _).symm
  tri_ae' := (mul_one _).symm
  tri_bN' := rfl
  tri_aN' := by
    show d a.lab * (b.gap⁻¹ * b.behindTop) = crossGap d a b * b.behindTop
    rw [h.crossGap_mul]; group
  tri_Bn := (mul_inv_cancel_left _ _).symm
  tri_En' := (mul_inv_cancel_left _ _).symm

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]
  (S : BraidedGCrossed k G C) (c : ∀ g, (S.grading.component g).FullSubcategory)
  (obj : ι → C) (hobj : ∀ a, S.grading.component 1 (obj a))

/-- The programme of a crossing in a row is that of its window. -/
theorem windowProgramme_eq (h : IsWindow d u ut a b g q qt) (R : C) :
    windowProgramme S c d obj hobj h R =
      h.labels.forward S (fun x => (c x).property) (hobj a.lab) (obj b.lab) R :=
  rfl

/-- The programme of a crossing run backwards is that of its window. -/
theorem windowProgrammeBack_eq (h : IsWindow d u ut a b g q qt) (R : C) :
    windowProgrammeBack S c d obj hobj h R =
      h.labels.backward S (fun x => (c x).property) (hobj a.lab) (obj b.lab) R :=
  rfl

end DefectTQFT.BookPage

end
