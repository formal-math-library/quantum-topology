/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.FlipTurnMiddle
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.MoveLoop

/-!
# A flip with the right legs crossing

A coupon whose two right legs exchange their levels carries the fall of a triangle followed by a
bend to the fall of another followed by an opening, times a loop.  The same holds of such a coupon
turned half round.

The pairings are arbitrary, with only the zigzags that are used; for the saddle turned half round
the two ways of turning the edge `12` round are to be inverse, as they are in a spherical category.

## Main definitions

* `DefectTQFT.BookCells.bendCell`, `openCell`, `closeCell`, `shutCell`: the cells beside a
  saddle.

## Main results

* `DefectTQFT.BookCells.saddle_tetra_slide`: the saddle of a positive coupon before its bend.
* `DefectTQFT.BookCells.saddle_tetra_cut`, `saddle_tetra`: the saddle with a cut, and without.
* `DefectTQFT.BookCells.saddleTurned_tetra`: the same saddle turned half round.
-/

open CategoryTheory MonoidalCategory DefectTQFT.NeutralBraiding

noncomputable section

universe w v u

namespace DefectTQFT.BookCells

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (N : NeutralBraiding C)
  {x01 x01' x02 x02' x03 x03' x12 x12' x13 x13' x23 x23' q02 q03 q13 : C}

/-- The short edge `23` and the reversed triangle `123` give the path back along `12` and on
along `13`. -/
def bendCell (ev12 : x12 ⊗ x12' ⟶ 𝟙_ C) (cvL12 : 𝟙_ C ⟶ x12' ⊗ x12) (ev23 : x23 ⊗ x23' ⟶ 𝟙_ C)
    (p13 : q13 ⟶ x13) : x23 ⊗ ((x23' ⊗ x12') ⊗ q13) ⟶ x12' ⊗ x13 :=
  𝟙 _ ⊗≫ cvL12 ▷ (x23 ⊗ ((x23' ⊗ x12') ⊗ q13)) ⊗≫ x12' ◁ riseCell ev12 ev23 p13

/-- The edges `01`, `13` and the reversed triangle `012` give the path along `02`, back along
`12` and on along `13`. -/
def openCell (ev01 : x01 ⊗ x01' ⟶ 𝟙_ C) (p02 : q02 ⟶ x02) (ev12 : x12 ⊗ x12' ⟶ 𝟙_ C)
    (cv12 : 𝟙_ C ⟶ x12 ⊗ x12') (h' : N.mem ((x12' ⊗ x01') ⊗ q02)) :
    (x01 ⊗ x13) ⊗ ((x12' ⊗ x01') ⊗ q02) ⟶ x02 ⊗ (x12' ⊗ x13) :=
  rightCell N (((ρ_ x01).inv ≫ x01 ◁ cv12 ≫ (α_ x01 x12 x12').inv) ▷ _ ≫
    rightCell N (riseCell ev01 ev12 p02) h' x12') h' x13 ≫ (α_ x02 x12' x13).hom

/-- The path back along `12` and on along `13` and the triangle `123` give the short edge `23`. -/
def closeCell (eR12 : x12' ⊗ x12 ⟶ 𝟙_ C) (ev13 : x13 ⊗ x13' ⟶ 𝟙_ C) :
    (x12' ⊗ x13) ⊗ triangle x13' x12 x23 ⟶ x23 :=
  𝟙 _ ⊗≫ x12' ◁ fallCell ev13 (x12 ⊗ x23) ⊗≫ eR12 ▷ x23 ⊗≫ 𝟙 x23

/-- The path along `02`, back along `12` and on along `13` and the triangle `012` give the edges
`01`, `13`. -/
def shutCell (ev02 : x02 ⊗ x02' ⟶ 𝟙_ C) (ev12 : x12 ⊗ x12' ⟶ 𝟙_ C)
    (h : N.mem (triangle x02' x01 x12)) :
    (x02 ⊗ (x12' ⊗ x13)) ⊗ triangle x02' x01 x12 ⟶ x01 ⊗ x13 :=
  rightCell N (fallCell ev02 (x01 ⊗ x12)) h (x12' ⊗ x13) ⊗≫ x01 ◁ ev12 ▷ x13 ⊗≫ 𝟙 (x01 ⊗ x13)

/-- An inserted pair whose inserted triangle is evaluated with the reversed one is the rise of
that triangle. -/
theorem insert_evThreeRight (ev01 : x01 ⊗ x01' ⟶ 𝟙_ C) (ev12 : x12 ⊗ x12' ⟶ 𝟙_ C)
    (cv02 : 𝟙_ C ⟶ x02 ⊗ x02') (eQ02 : x02' ⊗ q02 ⟶ 𝟙_ C) (p02 : q02 ⟶ x02)
    (z02 : (𝟙 q02 ⊗≫ cv02 ▷ q02 ⊗≫ x02 ◁ eQ02 ⊗≫ 𝟙 x02) = p02)
    (h1 : N.mem (𝟙_ C)) (h : N.mem (triangle x02' x01 x12))
    (h' : N.mem ((x12' ⊗ x01') ⊗ q02)) :
    (N.insert cv02 (x01 ⊗ x12) x23 h ▷ ((x12' ⊗ x01') ⊗ q02) ⊗≫
      (x02 ⊗ x23) ◁ evThreeRight eQ02 ev01 ev12 ⊗≫ 𝟙 (x02 ⊗ x23)) =
      rightCell N (riseCell ev01 ev12 p02) h' x23 := by
  let P' : C := (x12' ⊗ x01') ⊗ q02
  let U : C := x01 ⊗ x12
  let E : triangle x02' x01 x12 ⊗ P' ⟶ 𝟙_ C := evThreeRight eQ02 ev01 ev12
  let r : U ⊗ P' ⟶ q02 := 𝟙 _ ⊗≫ x01 ◁ ev12 ▷ (x01' ⊗ q02) ⊗≫ ev01 ▷ q02 ⊗≫ 𝟙 q02
  calc _ = 𝟙 _ ⊗≫ cv02 ▷ ((U ⊗ x23) ⊗ P') ⊗≫
        x02 ◁ ((N.β (triangle x02' x01 x12) h x23).hom ▷ P' ≫
          (α_ x23 (triangle x02' x01 x12) P').hom ≫ x23 ◁ E ≫ (ρ_ x23).hom) ⊗≫ 𝟙 _ := by
        simp only [NeutralBraiding.insert, U, P', E]; monoidal
    _ = 𝟙 _ ⊗≫ (cv02 ▷ (U ⊗ (x23 ⊗ P')) ≫
          (x02 ⊗ x02') ◁ (U ◁ (N.β P' h' x23).inv)) ⊗≫ x02 ◁ E ▷ x23 ⊗≫ 𝟙 _ := by
        rw [N.β_turn h1 h h' E x23]
        simp only [U]; monoidal
    _ = 𝟙 _ ⊗≫ U ◁ (N.β P' h' x23).inv ⊗≫
          (cv02 ▷ (U ⊗ P') ≫ (x02 ⊗ x02') ◁ r) ▷ x23 ⊗≫ x02 ◁ eQ02 ▷ x23 ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        simp only [E, r, U, P', evThreeRight]; monoidal
    _ = 𝟙 _ ⊗≫ U ◁ (N.β P' h' x23).inv ⊗≫ r ▷ x23 ⊗≫
          (𝟙 q02 ⊗≫ cv02 ▷ q02 ⊗≫ x02 ◁ eQ02 ⊗≫ 𝟙 x02) ▷ x23 ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by
        rw [z02]
        simp only [rightCell, riseCell, r, U, P']; monoidal

/-- A bend is the return of the short edge `23`, when the pair of `12` straightens. -/
theorem bendCell_eq (ev12 : x12 ⊗ x12' ⟶ 𝟙_ C) (cvL12 : 𝟙_ C ⟶ x12' ⊗ x12)
    (ev23 : x23 ⊗ x23' ⟶ 𝟙_ C) (p13 : q13 ⟶ x13)
    (z12 : (𝟙 x12' ⊗≫ cvL12 ▷ x12' ⊗≫ x12' ◁ ev12 ⊗≫ 𝟙 x12') = 𝟙 x12') :
    bendCell ev12 cvL12 ev23 p13 = 𝟙 _ ⊗≫ ev23 ▷ (x12' ⊗ q13) ⊗≫ x12' ◁ p13 := by
  calc _ = 𝟙 _ ⊗≫ (cvL12 ▷ ((x23 ⊗ x23') ⊗ (x12' ⊗ q13)) ≫
          (x12' ⊗ x12) ◁ (ev23 ▷ (x12' ⊗ q13))) ⊗≫
        x12' ◁ ev12 ▷ q13 ⊗≫ x12' ◁ p13 := by
        simp only [bendCell, riseCell]; monoidal
    _ = 𝟙 _ ⊗≫ ev23 ▷ (x12' ⊗ q13) ⊗≫
          (𝟙 x12' ⊗≫ cvL12 ▷ x12' ⊗≫ x12' ◁ ev12 ⊗≫ 𝟙 x12') ▷ q13 ⊗≫ x12' ◁ p13 := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by rw [z12]; monoidal

/-- An inserted pair of `23` returned by any pairing comes out in front of the path. -/
theorem slide_bend {X : C} (ev13 : x13 ⊗ x13' ⟶ 𝟙_ C) (cQ13 : 𝟙_ C ⟶ x13' ⊗ q13)
    (p13 : q13 ⟶ x13) (z13 : (𝟙 x13 ⊗≫ x13 ◁ cQ13 ⊗≫ ev13 ▷ q13 ⊗≫ p13) = 𝟙 x13)
    (cv23 : 𝟙_ C ⟶ x23 ⊗ x23') (ev : x23 ⊗ x23' ⟶ X) {ω : 𝟙_ C ⟶ X} (hω : cv23 ≫ ev = ω) :
    (𝟙 (x12' ⊗ x13) ⊗≫ cv23 ▷ (x12' ⊗ x13) ⊗≫
      (x23 ⊗ x23' ⊗ x12') ◁
        (𝟙 _ ⊗≫ x13 ◁ cQ13 ⊗≫ ev13 ▷ q13 ⊗≫ 𝟙 q13 : x13 ⟶ q13) ⊗≫
      ev ▷ (x12' ⊗ q13) ⊗≫ (X ⊗ x12') ◁ p13 ⊗≫ 𝟙 (X ⊗ (x12' ⊗ x13))) =
      (λ_ (x12' ⊗ x13)).inv ≫ ω ▷ (x12' ⊗ x13) := by
  let s : x13 ⟶ q13 := 𝟙 _ ⊗≫ x13 ◁ cQ13 ⊗≫ ev13 ▷ q13 ⊗≫ 𝟙 q13
  calc _ = 𝟙 _ ⊗≫ (cv23 ▷ (x12' ⊗ x13) ≫ (x23 ⊗ x23') ◁ (x12' ◁ s)) ⊗≫
        ev ▷ (x12' ⊗ q13) ⊗≫ (X ⊗ x12') ◁ p13 ⊗≫ 𝟙 _ := by simp only [s]; monoidal
    _ = 𝟙 _ ⊗≫ x12' ◁ s ⊗≫ ((cv23 ≫ ev) ▷ (x12' ⊗ q13) ≫ X ◁ (x12' ◁ p13)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ x12' ◁ (𝟙 x13 ⊗≫ x13 ◁ cQ13 ⊗≫ ev13 ▷ q13 ⊗≫ p13) ⊗≫
          ω ▷ (x12' ⊗ x13) := by
        rw [hω, ← whisker_exchange]; simp only [s]; monoidal
    _ = _ := by rw [z13]; monoidal

/-- **The saddle of a positive coupon before its bend**: it carries the fall of `023` to the fall
of `013` and an opening, and inserts a pair of `23`. -/
theorem saddle_tetra_slide (ev01 : x01 ⊗ x01' ⟶ 𝟙_ C) (ev12 : x12 ⊗ x12' ⟶ 𝟙_ C)
    (cv12 : 𝟙_ C ⟶ x12 ⊗ x12') (cv23 : 𝟙_ C ⟶ x23 ⊗ x23') (ev03 : x03 ⊗ x03' ⟶ 𝟙_ C)
    (cv02 : 𝟙_ C ⟶ x02 ⊗ x02') (eQ02 : x02' ⊗ q02 ⟶ 𝟙_ C) (p02 : q02 ⟶ x02)
    (ev13 : x13 ⊗ x13' ⟶ 𝟙_ C) (cQ13 : 𝟙_ C ⟶ x13' ⊗ q13)
    (z02 : (𝟙 q02 ⊗≫ cv02 ▷ q02 ⊗≫ x02 ◁ eQ02 ⊗≫ 𝟙 x02) = p02)
    (h1 : N.mem (𝟙_ C)) (h : N.mem (triangle x02' x01 x12))
    (h' : N.mem ((x12' ⊗ x01') ⊗ q02)) {Y : C} (b : x23 ⊗ ((x23' ⊗ x12') ⊗ q13) ⟶ Y) :
    x03 ◁ BookPicture.saddle (N.tetra x03' x01 x12 x23 ev13 cv02 h)
        (N.β ((x12' ⊗ x01') ⊗ q02) h' (triangle x13' x12 x23)).hom
        (coevThreeRight cQ13 cv12 cv23) (evThreeRight eQ02 ev01 ev12) ≫
      pairCell (fallCell ev03 (x02 ⊗ x23)) (leftCell b x02) =
    pairCell (fallCell ev03 (x01 ⊗ x13)) (openCell N ev01 p02 ev12 cv12 h') ≫
      x02 ◁ (𝟙 (x12' ⊗ x13) ⊗≫ cv23 ▷ (x12' ⊗ x13) ⊗≫
        (x23 ⊗ x23' ⊗ x12') ◁
          (𝟙 _ ⊗≫ x13 ◁ cQ13 ⊗≫ ev13 ▷ q13 ⊗≫ 𝟙 q13 : x13 ⟶ q13) ⊗≫ b) := by
  let P' : C := (x12' ⊗ x01') ⊗ q02
  let Q : C := (x23' ⊗ x12') ⊗ q13
  let U : C := x01 ⊗ x12
  let R : U ⊗ P' ⟶ x02 := riseCell ev01 ev12 p02
  let cv : 𝟙_ C ⟶ triangle x13' x12 x23 ⊗ Q := coevThreeRight cQ13 cv12 cv23
  let K : x13 ⟶ (x12 ⊗ x23) ⊗ Q := 𝟙 _ ⊗≫ x13 ◁ cv ⊗≫ ev13 ▷ ((x12 ⊗ x23) ⊗ Q) ⊗≫ 𝟙 _
  let g : x12' ⊗ x13 ⟶ Y :=
    𝟙 (x12' ⊗ x13) ⊗≫ cv23 ▷ (x12' ⊗ x13) ⊗≫
      (x23 ⊗ x23' ⊗ x12') ◁
        (𝟙 _ ⊗≫ x13 ◁ cQ13 ⊗≫ ev13 ▷ q13 ⊗≫ 𝟙 q13 : x13 ⟶ q13) ⊗≫ b
  let F : (x01 ⊗ x13) ⊗ P' ⟶ x02 ⊗ Y :=
    𝟙 _ ⊗≫ (x01 ⊗ x13 ⊗ P') ◁ cv ⊗≫ (x01 ⊗ x13) ◁ (N.β P' h' (triangle x13' x12 x23)).hom ▷ Q ⊗≫
      x01 ◁ ev13 ▷ ((x12 ⊗ x23) ⊗ P' ⊗ Q) ⊗≫
      (N.insert cv02 (x01 ⊗ x12) x23 h ▷ P' ⊗≫
        (x02 ⊗ x23) ◁ evThreeRight eQ02 ev01 ev12 ⊗≫ 𝟙 (x02 ⊗ x23)) ▷ Q ⊗≫ x02 ◁ b
  -- what follows the two inserted edges
  have hK : (K ⊗≫ x12 ◁ b) = (𝟙 x13 ⊗≫ cv12 ▷ x13 ⊗≫ x12 ◁ g) := by
    let s : x13 ⟶ q13 := 𝟙 _ ⊗≫ x13 ◁ cQ13 ⊗≫ ev13 ▷ q13 ⊗≫ 𝟙 q13
    let cvs : 𝟙_ C ⟶ (x12 ⊗ x23) ⊗ (x23' ⊗ x12') :=
      cv12 ⊗≫ x12 ◁ cv23 ▷ x12' ⊗≫ 𝟙 ((x12 ⊗ x23) ⊗ (x23' ⊗ x12'))
    calc _ = 𝟙 _ ⊗≫ x13 ◁ cQ13 ⊗≫ ((x13 ⊗ x13') ◁ cvs ≫
            ev13 ▷ ((x12 ⊗ x23) ⊗ (x23' ⊗ x12'))) ▷ q13 ⊗≫ x12 ◁ b := by
          simp only [K, cv, cvs, coevThreeRight, Q]; monoidal
      _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ s ≫ cvs ▷ q13) ⊗≫ x12 ◁ b := by
          rw [whisker_exchange]; simp only [s]; monoidal
      _ = _ := by
          rw [whisker_exchange]; simp only [g, s, cvs]; monoidal
  have hF : F = openCell N ev01 p02 ev12 cv12 h' ≫ x02 ◁ g := by
    calc F = 𝟙 _ ⊗≫ (x01 ⊗ x13 ⊗ P') ◁ cv ⊗≫ (x01 ⊗ x13) ◁ (N.β P' h' x13').hom ▷ (x12 ⊗ x23) ▷ Q ⊗≫
          x01 ◁ ((x13 ⊗ x13') ◁ ((N.β P' h' x12).hom ▷ x23) ≫
            ev13 ▷ ((x12 ⊗ P') ⊗ x23)) ▷ Q ⊗≫
          x01 ◁ x12 ◁ (N.β P' h' x23).hom ▷ Q ⊗≫
          (rightCell N R h' x23) ▷ Q ⊗≫ x02 ◁ b := by
          simp only [F]
          rw [insert_evThreeRight N ev01 ev12 cv02 eQ02 p02 z02 h1 h h']
          rw [N.β_tensor_right P' h' x13' (x12 ⊗ x23), N.β_tensor_right P' h' x12 x23]
          have : (x13 ⊗ x13') ◁ ((x12 ◁ (N.β P' h' x23).hom)) ≫
              ev13 ▷ (x12 ⊗ (x23 ⊗ P')) =
              ev13 ▷ (x12 ⊗ (P' ⊗ x23)) ≫ 𝟙_ C ◁ (x12 ◁ (N.β P' h' x23).hom) :=
            whisker_exchange _ _
          calc _ = 𝟙 _ ⊗≫ (x01 ⊗ x13 ⊗ P') ◁ cv ⊗≫
                (x01 ⊗ x13) ◁ (N.β P' h' x13').hom ▷ (x12 ⊗ x23) ▷ Q ⊗≫
                (x01 ⊗ x13 ⊗ x13') ◁ (N.β P' h' x12).hom ▷ x23 ▷ Q ⊗≫
                x01 ◁ ((x13 ⊗ x13') ◁ ((x12 ◁ (N.β P' h' x23).hom)) ≫
                  ev13 ▷ (x12 ⊗ (x23 ⊗ P'))) ▷ Q ⊗≫
                (rightCell N R h' x23) ▷ Q ⊗≫ x02 ◁ b := by
                simp only [R, Q]; monoidal
            _ = _ := by rw [this]; monoidal
      _ = 𝟙 _ ⊗≫ (x01 ⊗ x13 ⊗ P') ◁ cv ⊗≫
          x01 ◁ (x13 ◁ (N.β P' h' x13').hom ≫ (α_ x13 x13' P').inv ≫ ev13 ▷ P' ≫
            (λ_ P').hom) ▷ ((x12 ⊗ x23) ⊗ Q) ⊗≫
          x01 ◁ (N.β P' h' x12).hom ▷ x23 ▷ Q ⊗≫
          U ◁ ((N.β P' h' x23).hom ≫ (N.β P' h' x23).inv) ▷ Q ⊗≫
          (R ▷ (x23 ⊗ Q) ≫ x02 ◁ b) := by
          rw [whisker_exchange]
          simp only [rightCell, U]; monoidal
      _ = 𝟙 _ ⊗≫ x01 ◁ ((x13 ⊗ P') ◁ cv ≫ ((α_ x13 P' _).hom ≫
            (x13 ◁ (α_ P' _ _).inv) ≫ (α_ x13 _ _).inv)) ⊗≫
          x01 ◁ ((α_ x13 P' x13').inv ≫ (N.β P' h' x13).inv ▷ x13' ≫ (α_ P' x13 x13').hom ≫
            P' ◁ ev13 ≫ (ρ_ P').hom) ▷ ((x12 ⊗ x23) ⊗ Q) ⊗≫
          x01 ◁ (N.β P' h' x12).hom ▷ (x23 ⊗ Q) ⊗≫
          ((U ⊗ P') ◁ b ≫ R ▷ Y) := by
          rw [N.β_ev ev13 P' h', ← whisker_exchange, Iso.hom_inv_id]
          simp only [U]; monoidal
      _ = 𝟙 _ ⊗≫ x01 ◁ ((x13 ⊗ P') ◁ cv ≫ (N.β P' h' x13).inv ▷ (triangle x13' x12 x23 ⊗ Q)) ⊗≫
          (x01 ⊗ P') ◁ ev13 ▷ ((x12 ⊗ x23) ⊗ Q) ⊗≫
          x01 ◁ ((N.β P' h' x12).hom ▷ (x23 ⊗ Q) ≫ (x12 ⊗ P') ◁ b) ⊗≫
          R ▷ Y := by
          simp only [U]; monoidal
      _ = 𝟙 _ ⊗≫ x01 ◁ (N.β P' h' x13).inv ⊗≫ (x01 ⊗ P') ◁ (K ⊗≫ x12 ◁ b) ⊗≫
          x01 ◁ (N.β P' h' x12).hom ▷ Y ⊗≫ R ▷ Y := by
          rw [← whisker_exchange (N.β P' h' x12).hom b, whisker_exchange (N.β P' h' x13).inv cv]
          simp only [K]; monoidal
      _ = 𝟙 _ ⊗≫ x01 ◁ (N.β P' h' x13).inv ⊗≫ x01 ◁ P' ◁ cv12 ▷ x13 ⊗≫
          x01 ◁ ((P' ⊗ x12) ◁ g ≫ (N.β P' h' x12).hom ▷ Y) ⊗≫ R ▷ Y := by
          rw [hK]; monoidal
      _ = 𝟙 _ ⊗≫ x01 ◁ (N.β P' h' x13).inv ⊗≫
          x01 ◁ ((ρ_ P').inv ≫ P' ◁ cv12 ≫ (α_ P' x12 x12').inv ≫
            (N.β P' h' x12).hom ▷ x12' ≫ (α_ x12 P' x12').hom) ▷ x13 ⊗≫
          ((U ⊗ P') ◁ g ≫ R ▷ Y) := by
          rw [whisker_exchange]; simp only [U]; monoidal
      _ = _ := by
          rw [N.β_coev cv12 P' h', whisker_exchange]
          simp only [openCell, rightCell, R, U, P']; monoidal
  calc _ = 𝟙 _ ⊗≫ x03 ◁ x03' ◁ (𝟙 ((x01 ⊗ x13) ⊗ P') ⊗≫ (x01 ⊗ x13 ⊗ P') ◁ cv ⊗≫
          (x01 ⊗ x13) ◁ (N.β P' h' (triangle x13' x12 x23)).hom ▷ Q ⊗≫
          x01 ◁ ev13 ▷ ((x12 ⊗ x23) ⊗ P' ⊗ Q) ⊗≫
          (N.insert cv02 (x01 ⊗ x12) x23 h ▷ P' ⊗≫
            (x02 ⊗ x23) ◁ evThreeRight eQ02 ev01 ev12 ⊗≫ 𝟙 (x02 ⊗ x23)) ▷ Q ⊗≫
          𝟙 (x02 ⊗ (x23 ⊗ Q))) ⊗≫
        (ev03 ▷ (x02 ⊗ (x23 ⊗ Q)) ≫ 𝟙_ C ◁ (x02 ◁ b)) ⊗≫ 𝟙 _ := by
        simp only [BookPicture.saddle, tetra, merge, pairCell, fallCell, leftCell, P', Q, cv]
        monoidal
    _ = 𝟙 _ ⊗≫ ((x03 ⊗ x03') ◁ F ≫ ev03 ▷ (x02 ⊗ Y)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        simp only [F]; monoidal
    _ = 𝟙 _ ⊗≫ (ev03 ▷ ((x01 ⊗ x13) ⊗ P') ≫ 𝟙_ C ◁ F) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by
        rw [hF]
        simp only [pairCell, fallCell, g, P']; monoidal

/-- **The saddle of a positive coupon with a cut** on the edge `23` carries the fall of `023` and
a bend to the fall of `013` and an opening, and the loop of the cut. -/
theorem saddle_tetra_cut {X : C} (ev01 : x01 ⊗ x01' ⟶ 𝟙_ C) (ev12 : x12 ⊗ x12' ⟶ 𝟙_ C)
    (cv12 : 𝟙_ C ⟶ x12 ⊗ x12') (cvL12 : 𝟙_ C ⟶ x12' ⊗ x12) (ev23 : x23 ⊗ x23' ⟶ 𝟙_ C)
    (cv23 : 𝟙_ C ⟶ x23 ⊗ x23') (ev03 : x03 ⊗ x03' ⟶ 𝟙_ C) (cv02 : 𝟙_ C ⟶ x02 ⊗ x02')
    (eQ02 : x02' ⊗ q02 ⟶ 𝟙_ C) (p02 : q02 ⟶ x02) (ev13 : x13 ⊗ x13' ⟶ 𝟙_ C)
    (cQ13 : 𝟙_ C ⟶ x13' ⊗ q13) (p13 : q13 ⟶ x13)
    (z02 : (𝟙 q02 ⊗≫ cv02 ▷ q02 ⊗≫ x02 ◁ eQ02 ⊗≫ 𝟙 x02) = p02)
    (z12 : (𝟙 x12' ⊗≫ cvL12 ▷ x12' ⊗≫ x12' ◁ ev12 ⊗≫ 𝟙 x12') = 𝟙 x12')
    (z13 : (𝟙 x13 ⊗≫ x13 ◁ cQ13 ⊗≫ ev13 ▷ q13 ⊗≫ p13) = 𝟙 x13)
    (h1 : N.mem (𝟙_ C)) (h : N.mem (triangle x02' x01 x12))
    (h' : N.mem ((x12' ⊗ x01') ⊗ q02)) (κ : x23 ⟶ X ⊗ x23) {ω : 𝟙_ C ⟶ X}
    (hω : cv23 ≫ κ ▷ x23' ≫ (α_ X x23 x23').hom ≫ X ◁ ev23 ≫ (ρ_ X).hom = ω) :
    x03 ◁ BookPicture.saddle (N.tetra x03' x01 x12 x23 ev13 cv02 h)
        (N.β ((x12' ⊗ x01') ⊗ q02) h' (triangle x13' x12 x23)).hom
        (coevThreeRight cQ13 cv12 cv23) (evThreeRight eQ02 ev01 ev12) ≫
      pairCell (fallCell ev03 (x02 ⊗ x23))
        (leftCell (κ ▷ _ ≫ (α_ X x23 _).hom ≫ X ◁ bendCell ev12 cvL12 ev23 p13) x02) =
    pairCell (fallCell ev03 (x01 ⊗ x13)) (openCell N ev01 p02 ev12 cv12 h') ≫
      x02 ◁ ((λ_ (x12' ⊗ x13)).inv ≫ ω ▷ (x12' ⊗ x13)) := by
  rw [saddle_tetra_slide N ev01 ev12 cv12 cv23 ev03 cv02 eQ02 p02 ev13 cQ13 z02 h1 h h',
    ← slide_bend ev13 cQ13 p13 z13 cv23
      (κ ▷ x23' ≫ (α_ X x23 x23').hom ≫ X ◁ ev23 ≫ (ρ_ X).hom) hω,
    bendCell_eq ev12 cvL12 ev23 p13 z12]
  congr 2
  monoidal

variable {k : Type w} [Semiring k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {d : k}

/-- **The saddle of a positive coupon** carries the fall of `023` and a bend to the fall of `013`
and an opening, times the loop of `23`. -/
theorem saddle_tetra (ev01 : x01 ⊗ x01' ⟶ 𝟙_ C) (ev12 : x12 ⊗ x12' ⟶ 𝟙_ C)
    (cv12 : 𝟙_ C ⟶ x12 ⊗ x12') (cvL12 : 𝟙_ C ⟶ x12' ⊗ x12) (ev23 : x23 ⊗ x23' ⟶ 𝟙_ C)
    (cv23 : 𝟙_ C ⟶ x23 ⊗ x23') (ev03 : x03 ⊗ x03' ⟶ 𝟙_ C) (cv02 : 𝟙_ C ⟶ x02 ⊗ x02')
    (eQ02 : x02' ⊗ q02 ⟶ 𝟙_ C) (p02 : q02 ⟶ x02) (ev13 : x13 ⊗ x13' ⟶ 𝟙_ C)
    (cQ13 : 𝟙_ C ⟶ x13' ⊗ q13) (p13 : q13 ⟶ x13)
    (z02 : (𝟙 q02 ⊗≫ cv02 ▷ q02 ⊗≫ x02 ◁ eQ02 ⊗≫ 𝟙 x02) = p02)
    (z12 : (𝟙 x12' ⊗≫ cvL12 ▷ x12' ⊗≫ x12' ◁ ev12 ⊗≫ 𝟙 x12') = 𝟙 x12')
    (z13 : (𝟙 x13 ⊗≫ x13 ◁ cQ13 ⊗≫ ev13 ▷ q13 ⊗≫ p13) = 𝟙 x13)
    (h1 : N.mem (𝟙_ C)) (h : N.mem (triangle x02' x01 x12))
    (h' : N.mem ((x12' ⊗ x01') ⊗ q02)) (hd : cv23 ≫ ev23 = d • 𝟙 (𝟙_ C)) :
    x03 ◁ BookPicture.saddle (N.tetra x03' x01 x12 x23 ev13 cv02 h)
        (N.β ((x12' ⊗ x01') ⊗ q02) h' (triangle x13' x12 x23)).hom
        (coevThreeRight cQ13 cv12 cv23) (evThreeRight eQ02 ev01 ev12) ≫
      pairCell (fallCell ev03 (x02 ⊗ x23)) (leftCell (bendCell ev12 cvL12 ev23 p13) x02) =
    d • pairCell (fallCell ev03 (x01 ⊗ x13)) (openCell N ev01 p02 ev12 cv12 h') := by
  rw [saddle_tetra_slide N ev01 ev12 cv12 cv23 ev03 cv02 eQ02 p02 ev13 cQ13 z02 h1 h h']
  let g := 𝟙 (x12' ⊗ x13) ⊗≫ cv23 ▷ (x12' ⊗ x13) ⊗≫
    (x23 ⊗ x23' ⊗ x12') ◁ (𝟙 _ ⊗≫ x13 ◁ cQ13 ⊗≫ ev13 ▷ q13 ⊗≫ 𝟙 q13 : x13 ⟶ q13) ⊗≫
    bendCell ev12 cvL12 ev23 p13
  have hg : g = d • 𝟙 (x12' ⊗ x13) := by
    calc g = ((λ_ (x12' ⊗ x13)).inv ≫ (d • 𝟙 (𝟙_ C)) ▷ (x12' ⊗ x13)) ≫
          (λ_ (x12' ⊗ x13)).hom := by
          simp only [g]
          rw [bendCell_eq ev12 cvL12 ev23 p13 z12, ← slide_bend ev13 cQ13 p13 z13 cv23 ev23 hd]
          monoidal
      _ = _ := by simp [MonoidalLinear.smul_whiskerRight, Linear.comp_smul, Linear.smul_comp]
  simp only [g] at hg
  rw [hg]
  simp [MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]

section Turned

omit [Preadditive C] [MonoidalPreadditive C]

/-- A triangle and the reversed one satisfy the zigzag equation. -/
theorem coevThreeRight_evThree (cQ02 : 𝟙_ C ⟶ x02' ⊗ q02) (eP02 : q02 ⊗ x02' ⟶ 𝟙_ C)
    (cv01 : 𝟙_ C ⟶ x01 ⊗ x01') (eR01 : x01' ⊗ x01 ⟶ 𝟙_ C)
    (cv12 : 𝟙_ C ⟶ x12 ⊗ x12') (eR12 : x12' ⊗ x12 ⟶ 𝟙_ C)
    (z02 : (𝟙 x02' ⊗≫ cQ02 ▷ x02' ⊗≫ x02' ◁ eP02 ⊗≫ 𝟙 x02') = 𝟙 x02')
    (z01 : (𝟙 x01 ⊗≫ cv01 ▷ x01 ⊗≫ x01 ◁ eR01 ⊗≫ 𝟙 x01) = 𝟙 x01)
    (z12 : (𝟙 x12 ⊗≫ cv12 ▷ x12 ⊗≫ x12 ◁ eR12 ⊗≫ 𝟙 x12) = 𝟙 x12) :
    (λ_ _).inv ≫ coevThreeRight cQ02 cv01 cv12 ▷ triangle x02' x01 x12 ≫ (α_ _ _ _).hom ≫
      triangle x02' x01 x12 ◁ evThree eP02 eR01 eR12 ≫ (ρ_ _).hom =
      𝟙 (triangle x02' x01 x12) := by
  let D : C := triangle x02' x01 x12
  let P' : C := (x12' ⊗ x01') ⊗ q02
  let I : 𝟙_ C ⟶ (x01 ⊗ x12) ⊗ (x12' ⊗ x01') :=
    cv01 ⊗≫ x01 ◁ cv12 ▷ x01' ⊗≫ 𝟙 ((x01 ⊗ x12) ⊗ (x12' ⊗ x01'))
  calc _ = 𝟙 _ ⊗≫ cQ02 ▷ D ⊗≫ x02' ◁ (I ▷ (q02 ⊗ x02') ≫
          ((x01 ⊗ x12) ⊗ (x12' ⊗ x01')) ◁ eP02) ▷ (x01 ⊗ x12) ⊗≫
        (x02' ⊗ x01 ⊗ x12) ◁ x12' ◁ eR01 ▷ x12 ⊗≫ (x02' ⊗ x01 ⊗ x12) ◁ eR12 ⊗≫ 𝟙 _ := by
        simp only [coevThreeRight, evThree, I, D]; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙 x02' ⊗≫ cQ02 ▷ x02' ⊗≫ x02' ◁ eP02 ⊗≫ 𝟙 x02') ▷ (x01 ⊗ x12) ⊗≫
        x02' ◁ (cv01 ▷ x01 ⊗≫ x01 ◁ ((cv12 ▷ (x01' ⊗ x01)) ≫ (x12 ⊗ x12') ◁ eR01) ⊗≫
          𝟙 ((x01 ⊗ x12) ⊗ x12')) ▷ x12 ⊗≫
        (x02' ⊗ x01 ⊗ x12) ◁ eR12 ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; simp only [I]; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙 x02' ⊗≫ cQ02 ▷ x02' ⊗≫ x02' ◁ eP02 ⊗≫ 𝟙 x02') ▷ (x01 ⊗ x12) ⊗≫
        x02' ◁ (𝟙 x01 ⊗≫ cv01 ▷ x01 ⊗≫ x01 ◁ eR01 ⊗≫ 𝟙 x01) ▷ x12 ⊗≫
        (x02' ⊗ x01) ◁ (𝟙 x12 ⊗≫ cv12 ▷ x12 ⊗≫ x12 ◁ eR12 ⊗≫ 𝟙 x12) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by rw [z02, z01, z12]; monoidal

/-- A coupon turned round by a paired member, with a saddle on it, is the coupon with that member
carried back. -/
theorem saddleTurned_carry {P P' T Q c' a' : C} (h1 : N.mem (𝟙_ C)) (hP : N.mem P)
    (hP' : N.mem P') (cv : 𝟙_ C ⟶ P ⊗ P') (evL : P' ⊗ P ⟶ 𝟙_ C)
    (z : (λ_ P).inv ≫ cv ▷ P ≫ (α_ P P' P).hom ≫ P ◁ evL ≫ (ρ_ P).hom = 𝟙 P)
    (G : c' ⟶ P ⊗ (Q ⊗ a')) (ev : T ⊗ Q ⟶ 𝟙_ C) :
    BookPicture.saddleTurned (𝟙 _ ⊗≫ P' ◁ G ⊗≫ evL ▷ (Q ⊗ a') ⊗≫ 𝟙 (Q ⊗ a'))
        (N.β P' hP' T).hom cv ev =
      (𝟙 _ ⊗≫ T ◁ G ⊗≫ (N.β P hP T).inv ▷ (Q ⊗ a') ⊗≫ P ◁ ev ▷ a' ⊗≫ 𝟙 (P ⊗ a') :
        T ⊗ c' ⟶ P ⊗ a') := by
  let Z : P' ⊗ c' ⟶ Q ⊗ a' := 𝟙 _ ⊗≫ P' ◁ G ⊗≫ evL ▷ (Q ⊗ a') ⊗≫ 𝟙 (Q ⊗ a')
  calc _ = 𝟙 _ ⊗≫ ((λ_ T).inv ≫ cv ▷ T ≫ (α_ P P' T).hom ≫ P ◁ (N.β P' hP' T).hom) ▷ c' ⊗≫
        (P ⊗ T) ◁ Z ⊗≫ P ◁ ev ▷ a' ⊗≫ 𝟙 _ := by
        simp only [BookPicture.saddleTurned, Z]
        monoidal
    _ = 𝟙 _ ⊗≫ T ◁ cv ▷ c' ⊗≫ ((N.β P hP T).inv ▷ (P' ⊗ c') ≫ (P ⊗ T) ◁ Z) ⊗≫
        P ◁ ev ▷ a' ⊗≫ 𝟙 _ := by
        rw [N.β_turn_coev h1 hP hP' cv T]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ (cv ▷ c' ≫ (P ⊗ P') ◁ G) ⊗≫ (T ⊗ P) ◁ evL ▷ (Q ⊗ a') ⊗≫
        (N.β P hP T).inv ▷ (Q ⊗ a') ⊗≫ P ◁ ev ▷ a' ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; simp only [Z]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ G ⊗≫ T ◁ ((λ_ P).inv ≫ cv ▷ P ≫ (α_ P P' P).hom ≫ P ◁ evL ≫
        (ρ_ P).hom) ▷ (Q ⊗ a') ⊗≫
        (N.β P hP T).inv ▷ (Q ⊗ a') ⊗≫ P ◁ ev ▷ a' ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by rw [z]; monoidal

/-- The coupon turned twice: the edges `01`, `12` are opened and their triangle is carried over
`23`. -/
theorem turnRight_tetra_coev (cv01 : 𝟙_ C ⟶ x01 ⊗ x01') (cv02 : 𝟙_ C ⟶ x02 ⊗ x02')
    (eR02 : x02' ⊗ x02 ⟶ 𝟙_ C) (cv12 : 𝟙_ C ⟶ x12 ⊗ x12') (cv23 : 𝟙_ C ⟶ x23 ⊗ x23')
    (eR23 : x23' ⊗ x23 ⟶ 𝟙_ C) (eP03 : q03 ⊗ x03' ⟶ 𝟙_ C) (cQ03 : 𝟙_ C ⟶ x03' ⊗ q03)
    (ev13 : x13 ⊗ x13' ⟶ 𝟙_ C) (cv13 : 𝟙_ C ⟶ x13 ⊗ x13') (cQ13 : 𝟙_ C ⟶ x13' ⊗ q13)
    (z02 : (𝟙 x02' ⊗≫ x02' ◁ cv02 ⊗≫ eR02 ▷ x02' ⊗≫ 𝟙 x02') = 𝟙 x02')
    (z23 : (𝟙 x23' ⊗≫ x23' ◁ cv23 ⊗≫ eR23 ▷ x23' ⊗≫ 𝟙 x23') = 𝟙 x23')
    (z03 : (𝟙 q03 ⊗≫ q03 ◁ cQ03 ⊗≫ eP03 ▷ q03 ⊗≫ 𝟙 q03) = 𝟙 q03)
    (h : N.mem (triangle x02' x01 x12)) :
    (𝟙 _ ⊗≫ ((x23' ⊗ x02') ⊗ q03) ◁ coevThreeRight cQ03 cv01 cv13 ⊗≫
        BookPicture.turnRight (N.tetra x03' x01 x12 x23 ev13 cv02 h)
          (coevThreeRight cQ13 cv12 cv23) (evThree eP03 eR02 eR23) ▷
            ((x13' ⊗ x01') ⊗ q03) ⊗≫
        𝟙 (triangle x02' x01 x12 ⊗ (((x23' ⊗ x12') ⊗ q13) ⊗ ((x13' ⊗ x01') ⊗ q03))) :
      (x23' ⊗ x02') ⊗ q03 ⟶
        triangle x02' x01 x12 ⊗ (((x23' ⊗ x12') ⊗ q13) ⊗ ((x13' ⊗ x01') ⊗ q03))) =
      (𝟙 _ ⊗≫ x23' ◁ (𝟙 _ ⊗≫ x02' ◁ cv01 ⊗≫ (x02' ⊗ x01) ◁ cv12 ▷ x01' ⊗≫
          𝟙 (triangle x02' x01 x12 ⊗ (x12' ⊗ x01')) :
            x02' ⟶ triangle x02' x01 x12 ⊗ (x12' ⊗ x01')) ▷ q03 ⊗≫
        (N.β (triangle x02' x01 x12) h x23').inv ▷ ((x12' ⊗ x01') ⊗ q03) ⊗≫
        (triangle x02' x01 x12 ⊗ (x23' ⊗ x12')) ◁
          (cv13 ≫ (𝟙 _ ⊗≫ x13 ◁ cQ13 ⊗≫ ev13 ▷ q13 ⊗≫ 𝟙 q13 : x13 ⟶ q13) ▷ x13') ▷
            (x01' ⊗ q03) ⊗≫
        𝟙 (triangle x02' x01 x12 ⊗ (((x23' ⊗ x12') ⊗ q13) ⊗ ((x13' ⊗ x01') ⊗ q03)))) := by
  let D : C := triangle x02' x01 x12
  let Q : C := (x23' ⊗ x12') ⊗ q13
  let a' : C := (x13' ⊗ x01') ⊗ q03
  let s : x13 ⟶ q13 := 𝟙 _ ⊗≫ x13 ◁ cQ13 ⊗≫ ev13 ▷ q13 ⊗≫ 𝟙 q13
  let W : 𝟙_ C ⟶ q13 ⊗ x13' := cv13 ≫ s ▷ x13'
  let A : x02' ⟶ D ⊗ (x12' ⊗ x01') :=
    𝟙 _ ⊗≫ x02' ◁ cv01 ⊗≫ (x02' ⊗ x01) ◁ cv12 ▷ x01' ⊗≫ 𝟙 (D ⊗ (x12' ⊗ x01'))
  let cvs : 𝟙_ C ⟶ (x12 ⊗ x23) ⊗ (x23' ⊗ x12') :=
    cv12 ⊗≫ x12 ◁ cv23 ▷ x12' ⊗≫ 𝟙 ((x12 ⊗ x23) ⊗ (x23' ⊗ x12'))
  let Ω₀ : 𝟙_ C ⟶ (x01 ⊗ x12) ⊗ (x23 ⊗ ((Q ⊗ x13') ⊗ x01')) :=
    cv01 ⊗≫ x01 ◁ cv13 ▷ x01' ⊗≫
      (x01 ⊗ x13) ◁ coevThreeRight cQ13 cv12 cv23 ▷ (x13' ⊗ x01') ⊗≫
      x01 ◁ ev13 ▷ (x12 ⊗ x23 ⊗ Q ⊗ x13' ⊗ x01') ⊗≫
      𝟙 ((x01 ⊗ x12) ⊗ (x23 ⊗ ((Q ⊗ x13') ⊗ x01')))
  let Ω : 𝟙_ C ⟶ (x02 ⊗ x23) ⊗ (D ⊗ ((Q ⊗ x13') ⊗ x01')) :=
    Ω₀ ⊗≫ N.insert cv02 (x01 ⊗ x12) x23 h ▷ ((Q ⊗ x13') ⊗ x01') ⊗≫
      𝟙 ((x02 ⊗ x23) ⊗ (D ⊗ ((Q ⊗ x13') ⊗ x01')))
  have hΩ₀ : Ω₀ = 𝟙 _ ⊗≫ cv01 ⊗≫ x01 ◁ cv12 ▷ x01' ⊗≫
      (x01 ⊗ x12) ◁ cv23 ▷ (x12' ⊗ x01') ⊗≫
      ((x01 ⊗ x12) ⊗ (x23 ⊗ (x23' ⊗ x12'))) ◁ W ▷ x01' ⊗≫ 𝟙 _ := by
    calc Ω₀ = 𝟙 _ ⊗≫ cv01 ⊗≫ x01 ◁ cv13 ▷ x01' ⊗≫
          (x01 ⊗ x13) ◁ cQ13 ▷ (x13' ⊗ x01') ⊗≫
          x01 ◁ ((x13 ⊗ x13') ◁ cvs ≫ ev13 ▷ ((x12 ⊗ x23) ⊗ (x23' ⊗ x12'))) ▷
            (q13 ⊗ x13' ⊗ x01') ⊗≫ 𝟙 _ := by
          simp only [Ω₀, cvs, coevThreeRight, Q]; monoidal
      _ = 𝟙 _ ⊗≫ cv01 ⊗≫ x01 ◁ (W ≫ 𝟙 (q13 ⊗ x13')) ▷ x01' ⊗≫
          x01 ◁ cvs ▷ (q13 ⊗ x13' ⊗ x01') ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; simp only [W, s]; monoidal
      _ = 𝟙 _ ⊗≫ cv01 ⊗≫ x01 ◁ (𝟙_ C ◁ W ≫ cvs ▷ (q13 ⊗ x13')) ▷ x01' ⊗≫ 𝟙 _ := by
          monoidal
      _ = _ := by rw [whisker_exchange]; simp only [cvs, Q]; monoidal
  let g : x23' ⊗ (D ⊗ x23) ⟶ 𝟙_ C ⊗ D :=
    𝟙 _ ⊗≫ x23' ◁ (N.β D h x23).hom ⊗≫ eR23 ▷ D ⊗≫ 𝟙 (𝟙_ C ⊗ D)
  calc _ = 𝟙 _ ⊗≫ (x23' ⊗ x02') ◁ q03 ◁ cQ03 ⊗≫
        (x23' ⊗ x02') ◁ ((q03 ⊗ x03') ◁ Ω ≫
          eP03 ▷ ((x02 ⊗ x23) ⊗ (D ⊗ ((Q ⊗ x13') ⊗ x01')))) ▷ q03 ⊗≫
        x23' ◁ eR02 ▷ (x23 ⊗ D ⊗ Q ⊗ a') ⊗≫ eR23 ▷ (D ⊗ Q ⊗ a') ⊗≫ 𝟙 _ := by
        simp only [Ω, Ω₀, BookPicture.turnRight, tetra, merge, coevThreeRight, evThree, D, Q,
          a']
        monoidal
    _ = 𝟙 _ ⊗≫ (x23' ⊗ x02') ◁ (𝟙 q03 ⊗≫ q03 ◁ cQ03 ⊗≫ eP03 ▷ q03 ⊗≫ 𝟙 q03) ⊗≫
        (x23' ⊗ x02') ◁ Ω ▷ q03 ⊗≫
        x23' ◁ eR02 ▷ (x23 ⊗ D ⊗ Q ⊗ a') ⊗≫ eR23 ▷ (D ⊗ Q ⊗ a') ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ x23' ◁ x02' ◁ Ω₀ ▷ q03 ⊗≫
        (x23' ⊗ x02') ◁ cv02 ▷ (x01 ⊗ x12 ⊗ x23 ⊗ Q ⊗ a') ⊗≫
        x23' ◁ ((x02' ⊗ x02) ◁ ((N.β D h x23).hom ▷ (Q ⊗ a')) ≫
          eR02 ▷ ((x23 ⊗ D) ⊗ (Q ⊗ a'))) ⊗≫ eR23 ▷ (D ⊗ Q ⊗ a') ⊗≫ 𝟙 _ := by
        rw [z03]; simp only [Ω, NeutralBraiding.insert, D, a']; monoidal
    _ = 𝟙 _ ⊗≫ x23' ◁ x02' ◁ Ω₀ ▷ q03 ⊗≫
        x23' ◁ (𝟙 x02' ⊗≫ x02' ◁ cv02 ⊗≫ eR02 ▷ x02' ⊗≫ 𝟙 x02') ▷
          (x01 ⊗ x12 ⊗ x23 ⊗ Q ⊗ a') ⊗≫
        x23' ◁ (N.β D h x23).hom ▷ (Q ⊗ a') ⊗≫ eR23 ▷ (D ⊗ Q ⊗ a') ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; simp only [D]; monoidal
    _ = 𝟙 _ ⊗≫ x23' ◁ A ▷ q03 ⊗≫ (x23' ⊗ D) ◁ cv23 ▷ (x12' ⊗ x01' ⊗ q03) ⊗≫
        (((x23' ⊗ (D ⊗ x23)) ⊗ (x23' ⊗ x12')) ◁ (W ▷ (x01' ⊗ q03)) ≫
          g ▷ (x23' ⊗ x12') ▷ ((q13 ⊗ x13') ⊗ (x01' ⊗ q03))) ⊗≫ 𝟙 _ := by
        rw [z02, hΩ₀]; simp only [A, g, D, Q, a']; monoidal
    _ = 𝟙 _ ⊗≫ x23' ◁ A ▷ q03 ⊗≫
        (x23' ◁ ((ρ_ D).inv ≫ D ◁ cv23 ≫ (α_ D x23 x23').inv ≫ (N.β D h x23).hom ▷ x23' ≫
          (α_ x23 D x23').hom) ≫ (α_ x23' x23 (D ⊗ x23')).inv ≫ eR23 ▷ (D ⊗ x23') ≫
            (λ_ (D ⊗ x23')).hom) ▷ ((x12' ⊗ x01') ⊗ q03) ⊗≫
        (D ⊗ (x23' ⊗ x12')) ◁ W ▷ (x01' ⊗ q03) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; simp only [g]; monoidal
    _ = _ := by rw [N.β_mate cv23 eR23 z23 D h]

/-- A triangle evaluated after its reversed edge `13` has been opened. -/
theorem evThreeRight_open (ev12 : x12 ⊗ x12' ⟶ 𝟙_ C) (ev23 : x23 ⊗ x23' ⟶ 𝟙_ C)
    (ev13 : x13 ⊗ x13' ⟶ 𝟙_ C) (eR13 : x13' ⊗ x13 ⟶ 𝟙_ C) (cv13 : 𝟙_ C ⟶ x13 ⊗ x13')
    (cQ13 : 𝟙_ C ⟶ x13' ⊗ q13) (eQ13 : x13' ⊗ q13 ⟶ 𝟙_ C) (p13 : q13 ⟶ x13)
    (z13 : (𝟙 x13 ⊗≫ x13 ◁ cQ13 ⊗≫ ev13 ▷ q13 ⊗≫ p13) = 𝟙 x13)
    (z13R : (𝟙 x13' ⊗≫ x13' ◁ cv13 ⊗≫ eR13 ▷ x13' ⊗≫ 𝟙 x13') = 𝟙 x13')
    (zQ13 : x13' ◁ p13 ≫ eR13 = eQ13) :
    (𝟙 _ ⊗≫ (triangle x13' x12 x23 ⊗ (x23' ⊗ x12')) ◁
        (cv13 ≫ (𝟙 _ ⊗≫ x13 ◁ cQ13 ⊗≫ ev13 ▷ q13 ⊗≫ 𝟙 q13 : x13 ⟶ q13) ▷ x13') ⊗≫
        evThreeRight eQ13 ev12 ev23 ▷ x13' ⊗≫ 𝟙 x13' :
      triangle x13' x12 x23 ⊗ (x23' ⊗ x12') ⟶ x13') =
      𝟙 _ ⊗≫ (x13' ⊗ x12) ◁ ev23 ▷ x12' ⊗≫ x13' ◁ ev12 ⊗≫ 𝟙 _ := by
  let T : C := triangle x13' x12 x23
  let s : x13 ⟶ q13 := 𝟙 _ ⊗≫ x13 ◁ cQ13 ⊗≫ ev13 ▷ q13 ⊗≫ 𝟙 q13
  let W : 𝟙_ C ⟶ q13 ⊗ x13' := cv13 ≫ s ▷ x13'
  let F : T ⊗ (x23' ⊗ x12') ⟶ x13' :=
    𝟙 _ ⊗≫ (x13' ⊗ x12) ◁ ev23 ▷ x12' ⊗≫ x13' ◁ ev12 ⊗≫ 𝟙 _
  calc _ = 𝟙 _ ⊗≫ ((T ⊗ (x23' ⊗ x12')) ◁ W ≫ F ▷ (q13 ⊗ x13')) ⊗≫
        eQ13 ▷ x13' ⊗≫ 𝟙 _ := by
        simp only [F, evThreeRight, T]; monoidal
    _ = 𝟙 _ ⊗≫ F ⊗≫ x13' ◁ cv13 ⊗≫
        x13' ◁ (𝟙 x13 ⊗≫ x13 ◁ cQ13 ⊗≫ ev13 ▷ q13 ⊗≫ p13) ▷ x13' ⊗≫
        eR13 ▷ x13' ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, ← zQ13]; simp only [W, s]; monoidal
    _ = 𝟙 _ ⊗≫ F ⊗≫ (𝟙 x13' ⊗≫ x13' ◁ cv13 ⊗≫ eR13 ▷ x13' ⊗≫ 𝟙 x13') := by
        rw [z13]; monoidal
    _ = _ := by rw [z13R]; simp only [F]; monoidal

/-- An edge goes round a closed pairing of itself once the two ways of turning it round are
inverse. -/
theorem pairing_turn {B : C} (ev12 : x12 ⊗ x12' ⟶ 𝟙_ C) (eR12 : x12' ⊗ x12 ⟶ 𝟙_ C)
    (cv12 : 𝟙_ C ⟶ x12 ⊗ x12')
    (z12R : (𝟙 x12' ⊗≫ x12' ◁ cv12 ⊗≫ eR12 ▷ x12' ⊗≫ 𝟙 x12') = 𝟙 x12')
    (hV : N.mem (B ⊗ x12))
    (hturn : N.turnIn cv12 ev12 B hV ≫ N.turnOut cv12 ev12 B hV = 𝟙 (x12 ⊗ B)) :
    (𝟙 _ ⊗≫ ((x12' ⊗ x12) ⊗ B) ◁ cv12 ⊗≫
      (N.β (B ⊗ x12) hV (x12' ⊗ x12)).inv ▷ x12' ⊗≫
      ((B ⊗ x12) ⊗ x12') ◁ ev12 ⊗≫ B ◁ ev12 ⊗≫ 𝟙 B : (x12' ⊗ x12) ⊗ B ⟶ B) =
      eR12 ▷ B ≫ (λ_ B).hom := by
  let V : C := B ⊗ x12
  let M : C := x12' ⊗ x12
  let G₀ : x12' ⊗ V ⟶ B := 𝟙 _ ⊗≫ (N.β V hV x12').inv ⊗≫ B ◁ ev12 ⊗≫ 𝟙 B
  let u : V ⟶ x12 ⊗ B := N.turnOut cv12 ev12 B hV
  have hu : u = 𝟙 _ ⊗≫ cv12 ▷ V ⊗≫ x12 ◁ G₀ := by
    calc u = 𝟙 _ ⊗≫ ((ρ_ V).inv ≫ V ◁ cv12 ≫ (α_ V x12 x12').inv ≫
          (N.β V hV x12).hom ▷ x12' ≫ (α_ x12 V x12').hom) ⊗≫ (x12 ⊗ B) ◁ ev12 ⊗≫ 𝟙 _ := by
          simp only [u, turnOut, V]; monoidal
      _ = _ := by rw [N.β_coev cv12 V hV]; simp only [G₀, V]; monoidal
  have hG₀ : x12' ◁ u ⊗≫ eR12 ▷ B ⊗≫ 𝟙 B = G₀ := by
    calc _ = 𝟙 _ ⊗≫ x12' ◁ cv12 ▷ V ⊗≫ ((x12' ⊗ x12) ◁ G₀ ≫ eR12 ▷ B) ⊗≫ 𝟙 _ := by
          rw [hu]; monoidal
      _ = 𝟙 _ ⊗≫ (𝟙 x12' ⊗≫ x12' ◁ cv12 ⊗≫ eR12 ▷ x12' ⊗≫ 𝟙 x12') ▷ V ⊗≫ G₀ := by
          rw [whisker_exchange]; monoidal
      _ = _ := by rw [z12R]; monoidal
  calc _ = 𝟙 _ ⊗≫ x12' ◁ (x12 ⊗ B) ◁ cv12 ⊗≫ x12' ◁ (N.β V hV x12).inv ▷ x12' ⊗≫
        ((N.β V hV x12').inv ▷ (x12 ⊗ x12') ≫ (V ⊗ x12') ◁ ev12) ⊗≫ B ◁ ev12 ⊗≫ 𝟙 B := by
        rw [β_inv_tensor_right N hV x12' x12]; simp only [V]; monoidal
    _ = 𝟙 _ ⊗≫ x12' ◁ N.turnIn cv12 ev12 B hV ⊗≫ G₀ := by
        rw [← whisker_exchange]; simp only [G₀, turnIn, V]; monoidal
    _ = 𝟙 _ ⊗≫ x12' ◁ (N.turnIn cv12 ev12 B hV ≫ u) ⊗≫ eR12 ▷ B ⊗≫ 𝟙 B := by
        rw [← hG₀]; monoidal
    _ = _ := by rw [hturn]; monoidal

/-- A shutting of the edges `01`, `12` opened beside a pairing of `12` leaves the loop of `01`,
closed by any morphism of that edge and its dual. -/
theorem shut_cut {Y : C} (eQ : x01 ⊗ x01' ⟶ Y) (cv01 : 𝟙_ C ⟶ x01 ⊗ x01')
    (ev02 : x02 ⊗ x02' ⟶ 𝟙_ C) (ev12 : x12 ⊗ x12' ⟶ 𝟙_ C) (eR12 : x12' ⊗ x12 ⟶ 𝟙_ C)
    (cv12 : 𝟙_ C ⟶ x12 ⊗ x12')
    (z12R : (𝟙 x12' ⊗≫ x12' ◁ cv12 ⊗≫ eR12 ▷ x12' ⊗≫ 𝟙 x12') = 𝟙 x12')
    (h : N.mem (triangle x02' x01 x12)) (hV : N.mem ((x02' ⊗ x01) ⊗ x12))
    (hturn : N.turnIn cv12 ev12 (x02' ⊗ x01) hV ≫ N.turnOut cv12 ev12 (x02' ⊗ x01) hV =
      𝟙 (x12 ⊗ (x02' ⊗ x01))) :
    (𝟙 _ ⊗≫ x02 ◁ (x12' ⊗ x12) ◁ (𝟙 _ ⊗≫ x02' ◁ cv01 ⊗≫ (x02' ⊗ x01) ◁ cv12 ▷ x01' ⊗≫
          𝟙 (triangle x02' x01 x12 ⊗ (x12' ⊗ x01')) :
            x02' ⟶ triangle x02' x01 x12 ⊗ (x12' ⊗ x01')) ⊗≫
        x02 ◁ (N.β (triangle x02' x01 x12) h (x12' ⊗ x12)).inv ▷ (x12' ⊗ x01') ⊗≫
        (x02 ⊗ triangle x02' x01 x12 ⊗ x12') ◁ ev12 ▷ x01' ⊗≫
        (𝟙 _ ⊗≫ ev02 ▷ (x01 ⊗ (x12 ⊗ x12')) ⊗≫ x01 ◁ ev12 ⊗≫ 𝟙 x01 :
          (x02 ⊗ triangle x02' x01 x12) ⊗ x12' ⟶ x01) ▷ x01' ⊗≫ eQ :
      x02 ⊗ ((x12' ⊗ x12) ⊗ x02') ⟶ Y) =
      (𝟙 _ ⊗≫ x02 ◁ eR12 ▷ x02' ⊗≫ ev02 ⊗≫ (cv01 ≫ eQ)) := by
  let D : C := triangle x02' x01 x12
  let B : C := x02' ⊗ x01
  let M : C := x12' ⊗ x12
  let V : C := B ⊗ x12
  have hDV : (N.β D h M).inv =
      M ◁ (α_ x02' x01 x12).inv ≫ (N.β V hV M).inv ≫ (α_ x02' x01 x12).hom ▷ M := by
    rw [← cancel_epi (N.β D h M).hom, Iso.hom_inv_id, ← reassoc_of% N.natural_left h hV
      (α_ x02' x01 x12).inv M, Iso.hom_inv_id_assoc, ← comp_whiskerRight, Iso.inv_hom_id,
      id_whiskerRight]
  have hK : (𝟙 _ ⊗≫ (M ⊗ B) ◁ cv12 ⊗≫ (N.β V hV M).inv ▷ x12' ⊗≫
      (V ⊗ x12') ◁ ev12 ⊗≫ B ◁ ev12 ⊗≫ 𝟙 B : M ⊗ B ⟶ B) = eR12 ▷ B ≫ (λ_ B).hom := by
    rw [← pairing_turn N ev12 eR12 cv12 z12R hV hturn]
    simp only [M, B, V]; monoidal
  calc _ = 𝟙 _ ⊗≫ (x02 ⊗ M ⊗ x02') ◁ cv01 ⊗≫ (x02 ⊗ M ⊗ B) ◁ cv12 ▷ x01' ⊗≫
        x02 ◁ (N.β V hV M).inv ▷ (x12' ⊗ x01') ⊗≫ (x02 ⊗ V ⊗ x12') ◁ ev12 ▷ x01' ⊗≫
        (ev02 ▷ (x01 ⊗ (x12 ⊗ x12')) ≫ 𝟙_ C ◁ (x01 ◁ ev12)) ▷ x01' ⊗≫ eQ := by
        rw [hDV]; simp only [V, B, M]; monoidal
    _ = 𝟙 _ ⊗≫ x02 ◁ ((M ⊗ x02') ◁ cv01) ⊗≫ x02 ◁
          (𝟙 _ ⊗≫ (M ⊗ B) ◁ cv12 ⊗≫ (N.β V hV M).inv ▷ x12' ⊗≫
            (V ⊗ x12') ◁ ev12 ⊗≫ B ◁ ev12 ⊗≫ 𝟙 B : M ⊗ B ⟶ B) ▷ x01' ⊗≫
        ev02 ▷ (x01 ⊗ x01') ⊗≫ eQ := by
        rw [← whisker_exchange]; simp only [V, B]; monoidal
    _ = 𝟙 _ ⊗≫ x02 ◁ ((M ⊗ x02') ◁ cv01 ≫ (eR12 ▷ x02') ▷ (x01 ⊗ x01')) ⊗≫
        ev02 ▷ (x01 ⊗ x01') ⊗≫ eQ := by
        rw [hK]; simp only [B]; monoidal
    _ = 𝟙 _ ⊗≫ x02 ◁ eR12 ▷ x02' ⊗≫ ((x02 ⊗ x02') ◁ cv01 ≫ ev02 ▷ (x01 ⊗ x01')) ⊗≫
        eQ := by
        rw [whisker_exchange]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- **The saddle of a positive coupon turned half round, with the new edge cut**: it carries a
shutting and the rise of `013`, with `01` cut between them, to a closing and the rise of `023`
and the loop of the cut. -/
theorem saddleTurned_tetra_cut (ev01 : x01 ⊗ x01' ⟶ 𝟙_ C) (eR01 : x01' ⊗ x01 ⟶ 𝟙_ C)
    (cv01 : 𝟙_ C ⟶ x01 ⊗ x01') (ev02 : x02 ⊗ x02' ⟶ 𝟙_ C) (eR02 : x02' ⊗ x02 ⟶ 𝟙_ C)
    (cv02 : 𝟙_ C ⟶ x02 ⊗ x02') (cQ02 : 𝟙_ C ⟶ x02' ⊗ q02) (eP02 : q02 ⊗ x02' ⟶ 𝟙_ C)
    (ev12 : x12 ⊗ x12' ⟶ 𝟙_ C) (eR12 : x12' ⊗ x12 ⟶ 𝟙_ C) (cv12 : 𝟙_ C ⟶ x12 ⊗ x12')
    (ev23 : x23 ⊗ x23' ⟶ 𝟙_ C) (eR23 : x23' ⊗ x23 ⟶ 𝟙_ C) (cv23 : 𝟙_ C ⟶ x23 ⊗ x23')
    (eP03 : q03 ⊗ x03' ⟶ 𝟙_ C) (cQ03 : 𝟙_ C ⟶ x03' ⊗ q03) (p03 : q03 ⟶ x03)
    (ev13 : x13 ⊗ x13' ⟶ 𝟙_ C) (eR13 : x13' ⊗ x13 ⟶ 𝟙_ C) (cv13 : 𝟙_ C ⟶ x13 ⊗ x13')
    (cQ13 : 𝟙_ C ⟶ x13' ⊗ q13) (eQ13 : x13' ⊗ q13 ⟶ 𝟙_ C) (p13 : q13 ⟶ x13)
    (z01 : (𝟙 x01 ⊗≫ cv01 ▷ x01 ⊗≫ x01 ◁ eR01 ⊗≫ 𝟙 x01) = 𝟙 x01)
    (z02 : (𝟙 x02' ⊗≫ cQ02 ▷ x02' ⊗≫ x02' ◁ eP02 ⊗≫ 𝟙 x02') = 𝟙 x02')
    (z02R : (𝟙 x02' ⊗≫ x02' ◁ cv02 ⊗≫ eR02 ▷ x02' ⊗≫ 𝟙 x02') = 𝟙 x02')
    (z12 : (𝟙 x12 ⊗≫ cv12 ▷ x12 ⊗≫ x12 ◁ eR12 ⊗≫ 𝟙 x12) = 𝟙 x12)
    (z12R : (𝟙 x12' ⊗≫ x12' ◁ cv12 ⊗≫ eR12 ▷ x12' ⊗≫ 𝟙 x12') = 𝟙 x12')
    (z23 : (𝟙 x23' ⊗≫ x23' ◁ cv23 ⊗≫ eR23 ▷ x23' ⊗≫ 𝟙 x23') = 𝟙 x23')
    (z03 : (𝟙 q03 ⊗≫ q03 ◁ cQ03 ⊗≫ eP03 ▷ q03 ⊗≫ 𝟙 q03) = 𝟙 q03)
    (z13 : (𝟙 x13 ⊗≫ x13 ◁ cQ13 ⊗≫ ev13 ▷ q13 ⊗≫ p13) = 𝟙 x13)
    (z13R : (𝟙 x13' ⊗≫ x13' ◁ cv13 ⊗≫ eR13 ▷ x13' ⊗≫ 𝟙 x13') = 𝟙 x13')
    (zQ13 : x13' ◁ p13 ≫ eR13 = eQ13)
    (h1 : N.mem (𝟙_ C)) (h : N.mem (triangle x02' x01 x12))
    (h' : N.mem ((x12' ⊗ x01') ⊗ q02)) (hV : N.mem ((x02' ⊗ x01) ⊗ x12))
    (hturn : N.turnIn cv12 ev12 (x02' ⊗ x01) hV ≫ N.turnOut cv12 ev12 (x02' ⊗ x01) hV =
      𝟙 (x12 ⊗ (x02' ⊗ x01)))
    {Y : C} (κ : x01 ⟶ Y ⊗ x01) {ω : 𝟙_ C ⟶ Y}
    (hω : cv01 ≫ κ ▷ x01' ≫ (α_ Y x01 x01').hom ≫ Y ◁ ev01 ≫ (ρ_ Y).hom = ω) :
    (x02 ⊗ (x12' ⊗ x13)) ◁ BookPicture.saddleTurned
        (BookPicture.turnRight (BookPicture.turnRight (N.tetra x03' x01 x12 x23 ev13 cv02 h)
          (coevThreeRight cQ13 cv12 cv23) (evThree eP03 eR02 eR23))
          (coevThreeRight cQ03 cv01 cv13) (evThree eP02 eR01 eR12))
        (N.β ((x12' ⊗ x01') ⊗ q02) h' (triangle x13' x12 x23)).hom
        (coevThreeRight cQ02 cv01 cv12) (evThreeRight eQ13 ev12 ev23) ≫
      pairCell (shutCell N ev02 ev12 h ≫ κ ▷ x13 ≫ (α_ Y x01 x13).hom)
        (leftCell (riseCell ev01 ev13 p03) Y) =
    pairCell (leftCell (closeCell eR12 ev13) x02) (riseCell ev02 ev23 p03) ≫
      (λ_ x03).inv ≫ ω ▷ x03 := by
  let T : C := triangle x13' x12 x23
  let D : C := triangle x02' x01 x12
  let M : C := x12' ⊗ x12
  let Q : C := (x23' ⊗ x12') ⊗ q13
  let a' : C := (x13' ⊗ x01') ⊗ q03
  let c' : C := (x23' ⊗ x02') ⊗ q03
  let W : 𝟙_ C ⟶ q13 ⊗ x13' :=
    cv13 ≫ (𝟙 _ ⊗≫ x13 ◁ cQ13 ⊗≫ ev13 ▷ q13 ⊗≫ 𝟙 q13 : x13 ⟶ q13) ▷ x13'
  let A : x02' ⟶ D ⊗ (x12' ⊗ x01') :=
    𝟙 _ ⊗≫ x02' ◁ cv01 ⊗≫ (x02' ⊗ x01) ◁ cv12 ▷ x01' ⊗≫ 𝟙 (D ⊗ (x12' ⊗ x01'))
  let G : c' ⟶ D ⊗ (Q ⊗ a') :=
    𝟙 _ ⊗≫ c' ◁ coevThreeRight cQ03 cv01 cv13 ⊗≫
      BookPicture.turnRight (N.tetra x03' x01 x12 x23 ev13 cv02 h)
        (coevThreeRight cQ13 cv12 cv23) (evThree eP03 eR02 eR23) ▷ a' ⊗≫ 𝟙 (D ⊗ (Q ⊗ a'))
  have hG : G = 𝟙 _ ⊗≫ x23' ◁ A ▷ q03 ⊗≫ (N.β D h x23').inv ▷ ((x12' ⊗ x01') ⊗ q03) ⊗≫
      (D ⊗ (x23' ⊗ x12')) ◁ W ▷ (x01' ⊗ q03) ⊗≫ 𝟙 _ :=
    turnRight_tetra_coev N cv01 cv02 eR02 cv12 cv23 eR23 eP03 cQ03 ev13 cv13 cQ13 z02R z23 z03 h
  have hS : BookPicture.saddleTurned
      (BookPicture.turnRight (BookPicture.turnRight (N.tetra x03' x01 x12 x23 ev13 cv02 h)
        (coevThreeRight cQ13 cv12 cv23) (evThree eP03 eR02 eR23))
        (coevThreeRight cQ03 cv01 cv13) (evThree eP02 eR01 eR12))
      (N.β ((x12' ⊗ x01') ⊗ q02) h' T).hom (coevThreeRight cQ02 cv01 cv12)
      (evThreeRight eQ13 ev12 ev23) =
      (𝟙 _ ⊗≫ T ◁ G ⊗≫ (N.β D h T).inv ▷ (Q ⊗ a') ⊗≫
        D ◁ evThreeRight eQ13 ev12 ev23 ▷ a' ⊗≫ 𝟙 (D ⊗ a') : T ⊗ c' ⟶ D ⊗ a') := by
    refine Eq.trans ?_ ((saddleTurned_carry N h1 h h' _ _
      (coevThreeRight_evThree cQ02 eP02 cv01 eR01 cv12 eR12 z02 z01 z12) G
      (evThreeRight eQ13 ev12 ev23)).trans ?_)
    · congr 1
      simp only [BookPicture.turnRight, G, D, Q, a', c']; monoidal
    · simp only [T, D, Q, a']; monoidal
  let eQ : x01 ⊗ x01' ⟶ Y := κ ▷ x01' ≫ (α_ Y x01 x01').hom ≫ Y ◁ ev01 ≫ (ρ_ Y).hom
  have hQ : cv01 ≫ eQ = ω := hω
  let f : (x12' ⊗ x13) ⊗ (T ⊗ x23') ⟶ M :=
    𝟙 _ ⊗≫ (x12' ⊗ x13 ⊗ x13' ⊗ x12) ◁ ev23 ⊗≫ x12' ◁ ev13 ▷ x12 ⊗≫ 𝟙 M
  let e₀ : (x02 ⊗ D) ⊗ x12' ⟶ x01 :=
    𝟙 _ ⊗≫ ev02 ▷ (x01 ⊗ (x12 ⊗ x12')) ⊗≫ x01 ◁ ev12 ⊗≫ 𝟙 x01
  let R : x02 ⊗ (M ⊗ x02') ⟶ Y :=
    𝟙 _ ⊗≫ x02 ◁ M ◁ A ⊗≫ x02 ◁ (N.β D h M).inv ▷ (x12' ⊗ x01') ⊗≫
      (x02 ⊗ D ⊗ x12') ◁ ev12 ▷ x01' ⊗≫ e₀ ▷ x01' ⊗≫ eQ
  have hR : R = (𝟙 _ ⊗≫ x02 ◁ eR12 ▷ x02' ⊗≫ ev02) ≫ ω := by
    refine (shut_cut N eQ cv01 ev02 ev12 eR12 cv12 z12R h hV hturn).trans ?_
    rw [hQ]; monoidal
  have hcells : pairCell (shutCell N ev02 ev12 h ≫ κ ▷ x13 ≫ (α_ Y x01 x13).hom)
        (leftCell (riseCell ev01 ev13 p03) Y) =
      𝟙 _ ⊗≫ shutCell (x13 := x13) N ev02 ev12 h ▷ a' ⊗≫ x01 ◁ ev13 ▷ (x01' ⊗ q03) ⊗≫ eQ ▷ q03 ⊗≫
        Y ◁ p03 := by
    calc _ = 𝟙 _ ⊗≫ shutCell (x13 := x13) N ev02 ev12 h ▷ a' ⊗≫
          (κ ▷ ((x13 ⊗ x13') ⊗ (x01' ⊗ q03)) ≫ (Y ⊗ x01) ◁ (ev13 ▷ (x01' ⊗ q03))) ⊗≫
          Y ◁ ev01 ▷ q03 ⊗≫ Y ◁ p03 := by
          simp only [pairCell, leftCell, riseCell, a']; monoidal
      _ = _ := by rw [← whisker_exchange]; simp only [eQ, a']; monoidal
  have hn : (N.β D h ((x12' ⊗ x13) ⊗ (T ⊗ x23'))).inv ≫ D ◁ f =
      f ▷ D ≫ (N.β D h M).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, N.natural_right D h f]
  calc _ = (x02 ⊗ (x12' ⊗ x13)) ◁
        (𝟙 _ ⊗≫ T ◁ G ⊗≫ (N.β D h T).inv ▷ (Q ⊗ a') ⊗≫
          D ◁ evThreeRight eQ13 ev12 ev23 ▷ a' ⊗≫ 𝟙 (D ⊗ a') : T ⊗ c' ⟶ D ⊗ a') ≫
        (𝟙 _ ⊗≫ shutCell (x13 := x13) N ev02 ev12 h ▷ a' ⊗≫ x01 ◁ ev13 ▷ (x01' ⊗ q03) ⊗≫ eQ ▷ q03 ⊗≫
          Y ◁ p03 : ((x02 ⊗ (x12' ⊗ x13)) ⊗ (D ⊗ a')) ⟶ Y ⊗ x03) := by
        rw [← hS, hcells]
    _ = 𝟙 _ ⊗≫ ((x02 ⊗ (x12' ⊗ x13)) ⊗ (T ⊗ x23')) ◁ A ▷ q03 ⊗≫
        (x02 ⊗ (x12' ⊗ x13) ⊗ T) ◁ (N.β D h x23').inv ▷ ((x12' ⊗ x01') ⊗ q03) ⊗≫
        ((x02 ⊗ (x12' ⊗ x13)) ◁ ((T ⊗ D) ◁ ((x23' ⊗ x12') ◁ W) ≫
          (N.β D h T).inv ▷ ((x23' ⊗ x12') ⊗ (q13 ⊗ x13')))) ▷ (x01' ⊗ q03) ⊗≫
        (x02 ⊗ (x12' ⊗ x13) ⊗ D) ◁ evThreeRight eQ13 ev12 ev23 ▷ a' ⊗≫
        x02 ◁ (N.β D h (x12' ⊗ x13)).inv ▷ a' ⊗≫ ev02 ▷ (x01 ⊗ x12 ⊗ x12' ⊗ x13 ⊗ a') ⊗≫
        x01 ◁ ev12 ▷ (x13 ⊗ a') ⊗≫ x01 ◁ ev13 ▷ (x01' ⊗ q03) ⊗≫ eQ ▷ q03 ⊗≫ Y ◁ p03 := by
      rw [hG]
      simp only [shutCell, rightCell, fallCell, T, D, Q, a', c']; monoidal
    _ = 𝟙 _ ⊗≫ ((x02 ⊗ (x12' ⊗ x13)) ⊗ (T ⊗ x23')) ◁ A ▷ q03 ⊗≫
        (x02 ⊗ (x12' ⊗ x13) ⊗ T) ◁ (N.β D h x23').inv ▷ ((x12' ⊗ x01') ⊗ q03) ⊗≫
        (x02 ⊗ (x12' ⊗ x13)) ◁ (N.β D h T).inv ▷ ((x23' ⊗ x12') ⊗ x01' ⊗ q03) ⊗≫
        x02 ◁ (((x12' ⊗ x13) ⊗ D) ◁ (𝟙 _ ⊗≫ (T ⊗ (x23' ⊗ x12')) ◁ W ⊗≫
            evThreeRight eQ13 ev12 ev23 ▷ x13' ⊗≫ 𝟙 x13' : T ⊗ (x23' ⊗ x12') ⟶ x13') ≫
          (N.β D h (x12' ⊗ x13)).inv ▷ x13') ▷ (x01' ⊗ q03) ⊗≫
        ev02 ▷ (x01 ⊗ x12 ⊗ x12' ⊗ x13 ⊗ a') ⊗≫
        x01 ◁ ev12 ▷ (x13 ⊗ a') ⊗≫ x01 ◁ ev13 ▷ (x01' ⊗ q03) ⊗≫ eQ ▷ q03 ⊗≫ Y ◁ p03 := by
      rw [whisker_exchange]; simp only [a']; monoidal
    _ = 𝟙 _ ⊗≫ (x02 ◁ ((x12' ⊗ x13) ⊗ (T ⊗ x23')) ◁ A) ▷ q03 ⊗≫
        x02 ◁ ((N.β D h ((x12' ⊗ x13) ⊗ (T ⊗ x23'))).inv ▷ (x12' ⊗ x01')) ▷ q03 ⊗≫
        (x02 ⊗ D ⊗ x12' ⊗ x13) ◁ (𝟙 _ ⊗≫ (x13' ⊗ x12) ◁ ev23 ▷ x12' ⊗≫ x13' ◁ ev12 ⊗≫ 𝟙 _ :
          T ⊗ (x23' ⊗ x12') ⟶ x13') ▷ (x01' ⊗ q03) ⊗≫
        (e₀ ▷ (x13 ⊗ x13') ≫ x01 ◁ ev13) ▷ (x01' ⊗ q03) ⊗≫ eQ ▷ q03 ⊗≫ Y ◁ p03 := by
      rw [whisker_exchange, evThreeRight_open ev12 ev23 ev13 eR13 cv13 cQ13 eQ13 p13 z13 z13R zQ13,
        β_inv_tensor_right N h (x12' ⊗ x13) (T ⊗ x23'), β_inv_tensor_right N h T x23']
      simp only [e₀, a', T, D]; monoidal
    _ = 𝟙 _ ⊗≫ (x02 ◁ ((x12' ⊗ x13) ⊗ (T ⊗ x23')) ◁ A) ▷ q03 ⊗≫
        x02 ◁ ((N.β D h ((x12' ⊗ x13) ⊗ (T ⊗ x23'))).inv ▷ (x12' ⊗ x01')) ▷ q03 ⊗≫
        (x02 ⊗ D ⊗ x12' ⊗ x13 ⊗ x13' ⊗ x12) ◁ ev23 ▷ (x12' ⊗ x01' ⊗ q03) ⊗≫
        (x02 ⊗ D ⊗ x12') ◁ ((x13 ⊗ x13') ◁ ev12 ≫ ev13 ▷ 𝟙_ C) ▷ (x01' ⊗ q03) ⊗≫
        e₀ ▷ (x01' ⊗ q03) ⊗≫ eQ ▷ q03 ⊗≫ Y ◁ p03 := by
      rw [← whisker_exchange]; simp only [T]; monoidal
    _ = 𝟙 _ ⊗≫ (x02 ◁ ((x12' ⊗ x13) ⊗ (T ⊗ x23')) ◁ A) ▷ q03 ⊗≫
        x02 ◁ ((N.β D h ((x12' ⊗ x13) ⊗ (T ⊗ x23'))).inv ≫ D ◁ f) ▷ (x12' ⊗ x01') ▷ q03 ⊗≫
        (x02 ⊗ D ⊗ x12') ◁ ev12 ▷ (x01' ⊗ q03) ⊗≫
        e₀ ▷ (x01' ⊗ q03) ⊗≫ eQ ▷ q03 ⊗≫ Y ◁ p03 := by
      rw [whisker_exchange]; simp only [f, T]; monoidal
    _ = 𝟙 _ ⊗≫ x02 ◁ (((x12' ⊗ x13) ⊗ (T ⊗ x23')) ◁ A ≫
          f ▷ (D ⊗ (x12' ⊗ x01'))) ▷ q03 ⊗≫
        x02 ◁ (N.β D h M).inv ▷ (x12' ⊗ x01') ▷ q03 ⊗≫
        (x02 ⊗ D ⊗ x12') ◁ ev12 ▷ (x01' ⊗ q03) ⊗≫
        e₀ ▷ (x01' ⊗ q03) ⊗≫ eQ ▷ q03 ⊗≫ Y ◁ p03 := by
      rw [hn]; monoidal
    _ = 𝟙 _ ⊗≫ x02 ◁ f ▷ (x02' ⊗ q03) ⊗≫ R ▷ q03 ⊗≫ Y ◁ p03 := by
      rw [whisker_exchange]; simp only [R]; monoidal
    _ = (𝟙 _ ⊗≫ x02 ◁ f ▷ (x02' ⊗ q03) ⊗≫
          (𝟙 _ ⊗≫ x02 ◁ eR12 ▷ x02' ⊗≫ ev02 : x02 ⊗ (M ⊗ x02') ⟶ 𝟙_ C) ▷ q03) ⊗≫
        (ω ▷ q03 ≫ Y ◁ p03) := by
      rw [hR]; monoidal
    _ = _ := by
      rw [← whisker_exchange]
      calc _ = 𝟙 _ ⊗≫ x02 ◁ x12' ◁ ((x13 ⊗ x13') ◁ (x12 ◁ ev23) ≫ ev13 ▷ (x12 ⊗ 𝟙_ C)) ▷
              (x02' ⊗ q03) ⊗≫ x02 ◁ eR12 ▷ (x02' ⊗ q03) ⊗≫ ev02 ▷ q03 ⊗≫ p03 ⊗≫ ω ▷ x03 := by
            simp only [f, M, T]; monoidal
        _ = 𝟙 _ ⊗≫ x02 ◁ x12' ◁ ev13 ▷ ((x12 ⊗ (x23 ⊗ x23')) ⊗ x02' ⊗ q03) ⊗≫
            x02 ◁ ((x12' ⊗ x12) ◁ ev23 ≫ eR12 ▷ 𝟙_ C) ▷ (x02' ⊗ q03) ⊗≫
            ev02 ▷ q03 ⊗≫ p03 ⊗≫ ω ▷ x03 := by
            rw [whisker_exchange]; monoidal
        _ = _ := by
            rw [whisker_exchange]
            simp only [pairCell, leftCell, closeCell, fallCell, riseCell]; monoidal

end Turned

/-- **The saddle of a positive coupon turned half round** carries a shutting and the rise of
`013` to a closing and the rise of `023`, times the loop of `01`. -/
theorem saddleTurned_tetra (ev01 : x01 ⊗ x01' ⟶ 𝟙_ C) (eR01 : x01' ⊗ x01 ⟶ 𝟙_ C)
    (cv01 : 𝟙_ C ⟶ x01 ⊗ x01') (ev02 : x02 ⊗ x02' ⟶ 𝟙_ C) (eR02 : x02' ⊗ x02 ⟶ 𝟙_ C)
    (cv02 : 𝟙_ C ⟶ x02 ⊗ x02') (cQ02 : 𝟙_ C ⟶ x02' ⊗ q02) (eP02 : q02 ⊗ x02' ⟶ 𝟙_ C)
    (ev12 : x12 ⊗ x12' ⟶ 𝟙_ C) (eR12 : x12' ⊗ x12 ⟶ 𝟙_ C) (cv12 : 𝟙_ C ⟶ x12 ⊗ x12')
    (ev23 : x23 ⊗ x23' ⟶ 𝟙_ C) (eR23 : x23' ⊗ x23 ⟶ 𝟙_ C) (cv23 : 𝟙_ C ⟶ x23 ⊗ x23')
    (eP03 : q03 ⊗ x03' ⟶ 𝟙_ C) (cQ03 : 𝟙_ C ⟶ x03' ⊗ q03) (p03 : q03 ⟶ x03)
    (ev13 : x13 ⊗ x13' ⟶ 𝟙_ C) (eR13 : x13' ⊗ x13 ⟶ 𝟙_ C) (cv13 : 𝟙_ C ⟶ x13 ⊗ x13')
    (cQ13 : 𝟙_ C ⟶ x13' ⊗ q13) (eQ13 : x13' ⊗ q13 ⟶ 𝟙_ C) (p13 : q13 ⟶ x13)
    (z01 : (𝟙 x01 ⊗≫ cv01 ▷ x01 ⊗≫ x01 ◁ eR01 ⊗≫ 𝟙 x01) = 𝟙 x01)
    (z02 : (𝟙 x02' ⊗≫ cQ02 ▷ x02' ⊗≫ x02' ◁ eP02 ⊗≫ 𝟙 x02') = 𝟙 x02')
    (z02R : (𝟙 x02' ⊗≫ x02' ◁ cv02 ⊗≫ eR02 ▷ x02' ⊗≫ 𝟙 x02') = 𝟙 x02')
    (z12 : (𝟙 x12 ⊗≫ cv12 ▷ x12 ⊗≫ x12 ◁ eR12 ⊗≫ 𝟙 x12) = 𝟙 x12)
    (z12R : (𝟙 x12' ⊗≫ x12' ◁ cv12 ⊗≫ eR12 ▷ x12' ⊗≫ 𝟙 x12') = 𝟙 x12')
    (z23 : (𝟙 x23' ⊗≫ x23' ◁ cv23 ⊗≫ eR23 ▷ x23' ⊗≫ 𝟙 x23') = 𝟙 x23')
    (z03 : (𝟙 q03 ⊗≫ q03 ◁ cQ03 ⊗≫ eP03 ▷ q03 ⊗≫ 𝟙 q03) = 𝟙 q03)
    (z13 : (𝟙 x13 ⊗≫ x13 ◁ cQ13 ⊗≫ ev13 ▷ q13 ⊗≫ p13) = 𝟙 x13)
    (z13R : (𝟙 x13' ⊗≫ x13' ◁ cv13 ⊗≫ eR13 ▷ x13' ⊗≫ 𝟙 x13') = 𝟙 x13')
    (zQ13 : x13' ◁ p13 ≫ eR13 = eQ13)
    (h1 : N.mem (𝟙_ C)) (h : N.mem (triangle x02' x01 x12))
    (h' : N.mem ((x12' ⊗ x01') ⊗ q02)) (hV : N.mem ((x02' ⊗ x01) ⊗ x12))
    (hturn : N.turnIn cv12 ev12 (x02' ⊗ x01) hV ≫ N.turnOut cv12 ev12 (x02' ⊗ x01) hV =
      𝟙 (x12 ⊗ (x02' ⊗ x01)))
    (hd : cv01 ≫ ev01 = d • 𝟙 (𝟙_ C)) :
    (x02 ⊗ (x12' ⊗ x13)) ◁ BookPicture.saddleTurned
        (BookPicture.turnRight (BookPicture.turnRight (N.tetra x03' x01 x12 x23 ev13 cv02 h)
          (coevThreeRight cQ13 cv12 cv23) (evThree eP03 eR02 eR23))
          (coevThreeRight cQ03 cv01 cv13) (evThree eP02 eR01 eR12))
        (N.β ((x12' ⊗ x01') ⊗ q02) h' (triangle x13' x12 x23)).hom
        (coevThreeRight cQ02 cv01 cv12) (evThreeRight eQ13 ev12 ev23) ≫
      pairCell (shutCell N ev02 ev12 h) (riseCell ev01 ev13 p03) =
    d • pairCell (leftCell (closeCell eR12 ev13) x02) (riseCell ev02 ev23 p03) := by
  have H := saddleTurned_tetra_cut N ev01 eR01 cv01 ev02 eR02 cv02 cQ02 eP02 ev12 eR12 cv12
    ev23 eR23 cv23 eP03 cQ03 p03 ev13 eR13 cv13 cQ13 eQ13 p13 z01 z02 z02R z12 z12R z23 z03
    z13 z13R zQ13 h1 h h' hV hturn (λ_ x01).inv (ω := d • 𝟙 (𝟙_ C)) (by rw [← hd]; monoidal)
  rw [← cancel_mono (λ_ x03).inv]
  calc _ = _ := by simp only [pairCell, leftCell]; monoidal
    _ = _ := H
    _ = _ := by
      simp only [MonoidalLinear.smul_whiskerRight, Linear.comp_smul, Linear.smul_comp]
      congr 1
      monoidal

end DefectTQFT.BookCells
