/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookColourHalf
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookCut

/-!
# Upright flips that create a cut edge

An upright coupon followed by the sweep of its two new triangles, with the new edge cut between
them, is the sweep of the old triangles and the loop of the cut.

## Main results

* `DefectTQFT.BookCells.cut_upright`, `cut_uprightNeg`: the positive and the negative coupon.
-/

open CategoryTheory MonoidalCategory Autonomous DefectTQFT.NeutralBraiding

noncomputable section

universe v u

namespace DefectTQFT.BookCells

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (N : NeutralBraiding C)

/-- **A positive coupon with the new edge cut.** -/
theorem upright_tetra_cut {x01 x02 x02' x03 x03' x12 x13 x13' x23 Q : C}
    (ev03 : x03 ⊗ x03' ⟶ 𝟙_ C) (ev13 : x13 ⊗ x13' ⟶ 𝟙_ C)
    (ev02 : x02 ⊗ x02' ⟶ 𝟙_ C) (cv02 : 𝟙_ C ⟶ x02 ⊗ x02') (κ : x02 ⟶ Q ⊗ x02) {ω : 𝟙_ C ⟶ Q}
    (hω : cv02 ≫ κ ▷ x02' ≫ (α_ Q x02 x02').hom ≫ Q ◁ ev02 ≫ (ρ_ Q).hom = ω)
    (h : N.mem (triangle x02' x01 x12)) :
    x03 ◁ N.tetra x03' x01 x12 x23 ev13 cv02 h ≫
        pairCell (fallCell ev03 (x02 ⊗ x23) ≫ κ ▷ x23 ≫ (α_ Q x02 x23).hom)
          (leftCell (rightCell N (fallCell ev02 (x01 ⊗ x12)) h x23) Q) =
      pairCell (fallCell ev03 (x01 ⊗ x13))
          (leftCell (fallCell ev13 (x12 ⊗ x23)) x01 ≫ (α_ x01 x12 x23).inv) ≫
        (λ_ ((x01 ⊗ x12) ⊗ x23)).inv ≫ ω ▷ ((x01 ⊗ x12) ⊗ x23) := by
  rw [pairCell_lower]
  let T : C := triangle x02' x01 x12
  let i : (x01 ⊗ x12) ⊗ x23 ⟶ (x02 ⊗ x23) ⊗ T := N.insert cv02 (x01 ⊗ x12) x23 h
  let F : (x02 ⊗ x23) ⊗ T ⟶ Q ⊗ ((x01 ⊗ x12) ⊗ x23) :=
    (κ ▷ x23 ≫ (α_ Q x02 x23).hom) ▷ T ≫
      leftCell (rightCell N (fallCell ev02 (x01 ⊗ x12)) h x23) Q
  have hF : i ≫ F = (λ_ ((x01 ⊗ x12) ⊗ x23)).inv ≫ ω ▷ ((x01 ⊗ x12) ⊗ x23) := by
    calc _ = 𝟙 _ ⊗≫ cv02 ▷ (x01 ⊗ x12 ⊗ x23) ⊗≫
          (x02 ◁ (N.β T h x23).hom ≫ κ ▷ (x23 ⊗ T)) ⊗≫
          (Q ⊗ x02) ◁ (N.β T h x23).inv ⊗≫
          Q ◁ ev02 ▷ ((x01 ⊗ x12) ⊗ x23) ⊗≫ 𝟙 _ := by
          simp only [i, F, NeutralBraiding.insert, leftCell, rightCell, fallCell, T]; monoidal
      _ = 𝟙 _ ⊗≫ cv02 ▷ (x01 ⊗ x12 ⊗ x23) ⊗≫ κ ▷ (T ⊗ x23) ⊗≫
          (Q ⊗ x02) ◁ ((N.β T h x23).hom ≫ (N.β T h x23).inv) ⊗≫
          Q ◁ ev02 ▷ ((x01 ⊗ x12) ⊗ x23) ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (cv02 ≫ κ ▷ x02' ≫ (α_ Q x02 x02').hom ≫ Q ◁ ev02 ≫ (ρ_ Q).hom) ▷
            ((x01 ⊗ x12) ⊗ x23) := by rw [Iso.hom_inv_id]; monoidal
      _ = _ := by rw [hω]; monoidal
  rw [← hF]
  calc _ = 𝟙 _ ⊗≫ x03 ◁ lowerContraction x03' x01 x12 x23 ev13 ⊗≫
        ((x03 ⊗ x03') ◁ i ≫ ev03 ▷ ((x02 ⊗ x23) ⊗ T)) ⊗≫ F := by
        simp only [tetra, lowerContraction, pairCell, fallCell, i, F, T]; monoidal
    _ = _ := by
        rw [whisker_exchange]
        simp only [fallCell, lowerContraction]; monoidal

/-- **A negative coupon with the new edge cut.** -/
theorem upright_tetraNeg_cut {x01 x02 x02' x03 x03' x12 x13 x13' x23 Q : C}
    (ev03 : x03 ⊗ x03' ⟶ 𝟙_ C) (ev13 : x13 ⊗ x13' ⟶ 𝟙_ C) (cv13 : 𝟙_ C ⟶ x13 ⊗ x13')
    (ev02 : x02 ⊗ x02' ⟶ 𝟙_ C) (κ : x13 ⟶ Q ⊗ x13) {ω : 𝟙_ C ⟶ Q}
    (hω : cv13 ≫ κ ▷ x13' ≫ (α_ Q x13 x13').hom ≫ Q ◁ ev13 ≫ (ρ_ Q).hom = ω)
    (h : N.mem (triangle x02' x01 x12)) :
    x03 ◁ N.tetraNeg x03' x01 x12 x23 ev02 cv13 h ≫
        pairCell (fallCell ev03 (x01 ⊗ x13) ≫ x01 ◁ κ)
          (leftCell (leftCell (fallCell ev13 (x12 ⊗ x23)) Q) x01) =
      pairCell (fallCell ev03 (x02 ⊗ x23)) (rightCell N (fallCell ev02 (x01 ⊗ x12)) h x23) ≫
        (α_ x01 x12 x23).hom ≫ x01 ◁ ((λ_ (x12 ⊗ x23)).inv ≫ ω ▷ (x12 ⊗ x23)) := by
  let T : C := triangle x13' x12 x23
  let u : (x02 ⊗ x23) ⊗ triangle x02' x01 x12 ⟶ (x01 ⊗ x12) ⊗ x23 :=
    N.uninsert ev02 (x01 ⊗ x12) x23 h
  let F : (x01 ⊗ x13) ⊗ T ⟶ x01 ⊗ (Q ⊗ (x12 ⊗ x23)) :=
    (x01 ◁ κ) ▷ T ≫ leftCell (leftCell (fallCell ev13 (x12 ⊗ x23)) Q) x01
  have hF : (α_ x01 x12 x23).hom ≫ split cv13 x01 (x12 ⊗ x23) ≫ F =
      (α_ x01 x12 x23).hom ≫ x01 ◁ ((λ_ (x12 ⊗ x23)).inv ≫ ω ▷ (x12 ⊗ x23)) := by
    rw [← hω]
    simp only [F, NeutralBraiding.split, leftCell, fallCell, T]; monoidal
  calc _ = 𝟙 _ ⊗≫ ((x03 ⊗ x03') ◁ (u ⊗≫ split cv13 x01 (x12 ⊗ x23)) ≫
        ev03 ▷ ((x01 ⊗ x13) ⊗ T)) ⊗≫ F := by
        simp only [tetraNeg, NeutralBraiding.split, pairCell, fallCell, F, u, T]; monoidal
    _ = 𝟙 _ ⊗≫ ev03 ▷ ((x02 ⊗ x23) ⊗ triangle x02' x01 x12) ⊗≫ u ⊗≫
        ((α_ x01 x12 x23).hom ≫ split cv13 x01 (x12 ⊗ x23) ≫ F) := by
        rw [whisker_exchange]; monoidal
    _ = _ := by
        rw [hF]
        simp only [pairCell, rightCell, fallCell, NeutralBraiding.uninsert, u]; monoidal

variable [RightRigidCategory C] [PivotalCategoryB C] (x01 x02 x03 x12 x13 x23 : C) {Q : C}

/-- **A positive coupon with colours and its new edge cut.** -/
theorem cut_upright (h : N.mem (triangle (x02ᘁ : C) x01 x12)) (κ : x02 ⟶ Q ⊗ x02) :
    path [x03] ◁ N.tetra (x03ᘁ : C) x01 x12 x23 (leftEv x13) (η_ x02 (x02ᘁ : C)) h ≫
        pairCell (fallEdge x03 x02 x23 ≫ cutEdge κ [x23])
          (behind [Q] (before N (fallEdge x02 x01 x12) h [x23])) =
      pairCell (fallEdge x03 x01 x13) (behind [x01] (fallEdge x13 x12 x23)) ≫
        insertFront (cutLoop κ) [x01, x12, x23] := by
  have H := upright_tetra_cut (x01 := x01) (x12 := x12) (x23 := x23) N (leftEv x03) (leftEv x13)
    (leftEv x02) (η_ x02 (x02ᘁ : C)) κ (ω := cutLoop κ) rfl h
  calc _ = (ρ_ x03).hom ▷ _ ≫ (x03 ◁ N.tetra (x03ᘁ : C) x01 x12 x23 (leftEv x13)
          (η_ x02 (x02ᘁ : C)) h ≫
        pairCell (fallCell (leftEv x03) (x02 ⊗ x23) ≫ κ ▷ x23 ≫ (α_ Q x02 x23).hom)
          (leftCell (rightCell N (fallCell (leftEv x02) (x01 ⊗ x12)) h x23) Q)) ≫
        Q ◁ (threeLeft x01 x12 x23).inv := by
        rw [before_fallEdge]
        simp only [behind_cons, behind_nil, pairCell, fallEdge, leftCell, cutEdge,
          threeLeft, threeRight, path, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv]
        monoidal
    _ = _ := by
        rw [H, behind_fallEdge]
        simp only [pairCell, fallEdge, leftCell, insertFront,
          threeLeft, threeRight, path, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv]
        monoidal

/-- **A negative coupon with colours and its new edge cut.** -/
theorem cut_uprightNeg (h : N.mem (triangle (x02ᘁ : C) x01 x12)) (κ : x13 ⟶ Q ⊗ x13) :
    path [x03] ◁ N.tetraNeg (x03ᘁ : C) x01 x12 x23 (leftEv x02) (η_ x13 (x13ᘁ : C)) h ≫
        pairCell (fallEdge x03 x01 x13 ≫ x01 ◁ cutEdge κ [])
          (behind [x01, Q] (fallEdge x13 x12 x23)) =
      pairCell (fallEdge x03 x02 x23) (before N (fallEdge x02 x01 x12) h [x23]) ≫
        x01 ◁ insertFront (cutLoop κ) [x12, x23] := by
  have H := upright_tetraNeg_cut (x01 := x01) (x12 := x12) (x23 := x23) N (leftEv x03)
    (leftEv x13) (η_ x13 (x13ᘁ : C)) (leftEv x02) κ (ω := cutLoop κ) rfl h
  calc _ = (ρ_ x03).hom ▷ _ ≫ (x03 ◁ N.tetraNeg (x03ᘁ : C) x01 x12 x23 (leftEv x02)
          (η_ x13 (x13ᘁ : C)) h ≫
        pairCell (fallCell (leftEv x03) (x01 ⊗ x13) ≫ x01 ◁ κ)
          (leftCell (leftCell (fallCell (leftEv x13) (x12 ⊗ x23)) Q) x01)) ≫
        x01 ◁ Q ◁ x12 ◁ (ρ_ x23).inv := by
        simp only [behind_cons, behind_nil, pairCell, fallEdge, leftCell, cutEdge, path]
        monoidal
    _ = _ := by
        rw [H, before_fallEdge]
        simp only [pairCell, fallEdge, rightCell, insertFront, threeRight, path,
          whiskerLeftIso_inv]
        monoidal

end DefectTQFT.BookCells

end
