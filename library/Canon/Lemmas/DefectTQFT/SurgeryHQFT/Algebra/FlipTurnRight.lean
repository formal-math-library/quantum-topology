/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookTriangles

/-!
# A flip with the right leg turned round

A coupon whose top left leg is turned
down and whose bottom right leg is turned up carries the sweep of the two old triangles, a falling
and a rising one, to that of the two new ones, times the loop of the edge that is left.

The pairings are arbitrary, with only the zigzags that are used.

## Main results

* `DefectTQFT.BookCells.turnRight_tetra`: the flip of a positive coupon.
-/

open CategoryTheory MonoidalCategory DefectTQFT.NeutralBraiding

noncomputable section

universe w v u

namespace DefectTQFT.BookCells

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

variable (N : NeutralBraiding C)
  {x01 x02 x02' x03 x03' x12 x12' x13 x13' x23 x23' q03 q13 : C}

variable {k : Type w} [Semiring k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- **A positive coupon with its right leg turned round**, from the triangles `023` backwards
and `013`: it carries the sweep of `012` and `123` backwards to theirs, times the loop of `12`. -/
theorem turnRight_tetra (ev02 : x02 ⊗ x02' ⟶ 𝟙_ C) (eR02 : x02' ⊗ x02 ⟶ 𝟙_ C)
    (cv02 : 𝟙_ C ⟶ x02 ⊗ x02') (ev12 : x12 ⊗ x12' ⟶ 𝟙_ C) (cv12 : 𝟙_ C ⟶ x12 ⊗ x12')
    (ev23 : x23 ⊗ x23' ⟶ 𝟙_ C) (eR23 : x23' ⊗ x23 ⟶ 𝟙_ C) (cv23 : 𝟙_ C ⟶ x23 ⊗ x23')
    (ev03 : x03 ⊗ x03' ⟶ 𝟙_ C) (eR03 : q03 ⊗ x03' ⟶ 𝟙_ C) (p03 : q03 ⟶ x03)
    (ev13 : x13 ⊗ x13' ⟶ 𝟙_ C) (cv13 : 𝟙_ C ⟶ x13' ⊗ q13) (p13 : q13 ⟶ x13)
    (z02 : (𝟙 x02' ⊗≫ x02' ◁ cv02 ⊗≫ eR02 ▷ x02' ⊗≫ 𝟙 x02') = 𝟙 x02')
    (z23 : (𝟙 x23' ⊗≫ x23' ◁ cv23 ⊗≫ eR23 ▷ x23' ⊗≫ 𝟙 x23') = 𝟙 x23')
    (z13 : (𝟙 x13 ⊗≫ x13 ◁ cv13 ⊗≫ ev13 ▷ q13 ⊗≫ p13) = 𝟙 x13)
    (z03 : p03 ▷ x03' ≫ ev03 = eR03)
    {d : k} (hd : cv12 ≫ ev12 = d • 𝟙 (𝟙_ C)) (h : N.mem (triangle x02' x01 x12)) :
    (x02 ⊗ x23) ◁ BookPicture.turnRight (N.tetra x03' x01 x12 x23 ev13 cv02 h)
        (coevThreeRight cv13 cv12 cv23) (evThree eR03 eR02 eR23) ≫
      pairCell (rightCell N (fallCell ev02 (x01 ⊗ x12)) h x23 ≫ (α_ x01 x12 x23).hom)
        (leftCell (riseCell ev12 ev23 p13) x01) =
      d • pairCell (riseCell ev02 ev23 p03) (fallCell ev03 (x01 ⊗ x13)) := by
  -- the merged pair turns the last edge
  have m13 : (𝟙 _ ⊗≫ x13 ◁ cv13 ⊗≫ ev13 ▷ q13 ⊗≫ p13 : x13 ⟶ x13) = 𝟙 x13 := z13
  let core : ((x02 ⊗ x23) ⊗ (x23' ⊗ x02')) ⊗ x01 ⟶ x01 :=
    𝟙 _ ⊗≫ ((x02 ⊗ x23) ⊗ (x23' ⊗ x02') ⊗ x01) ◁ cv12 ⊗≫
      ((x02 ⊗ x23) ⊗ (x23' ⊗ x02') ⊗ x01 ⊗ x12) ◁ cv23 ▷ x12' ⊗≫
      ((x02 ⊗ x23) ⊗ (x23' ⊗ x02')) ◁ cv02 ▷ (x01 ⊗ x12 ⊗ x23 ⊗ x23' ⊗ x12') ⊗≫
      ((x02 ⊗ x23) ⊗ (x23' ⊗ x02') ⊗ x02) ◁ (N.β (triangle x02' x01 x12) h x23).hom ▷ (x23' ⊗
        x12') ⊗≫
      ((x02 ⊗ x23) ⊗ x23') ◁ eR02 ▷ (x23 ⊗ (triangle x02' x01 x12) ⊗ x23' ⊗ x12') ⊗≫
      (x02 ⊗ x23) ◁ eR23 ▷ ((triangle x02' x01 x12) ⊗ x23' ⊗ x12') ⊗≫
      x02 ◁ (N.β (triangle x02' x01 x12) h x23).inv ▷ (x23' ⊗ x12') ⊗≫
      ev02 ▷ ((x01 ⊗ x12) ⊗ x23 ⊗ x23' ⊗ x12') ⊗≫
      (x01 ⊗ x12) ◁ ev23 ▷ x12' ⊗≫ x01 ◁ ev12 ⊗≫ 𝟙 x01
  have hcore : core = d • (𝟙 _ ⊗≫ x02 ◁ ev23 ▷ x02' ▷ x01 ⊗≫ ev02 ▷ x01 ⊗≫ 𝟙 x01) := by
    calc core
        = 𝟙 _ ⊗≫ ((x02 ⊗ x23) ⊗ (x23' ⊗ x02') ⊗ x01) ◁ cv12 ⊗≫
          ((x02 ⊗ x23) ⊗ (x23' ⊗ x02') ⊗ x01 ⊗ x12) ◁ cv23 ▷ x12' ⊗≫
          ((x02 ⊗ x23) ⊗ (x23' ⊗ x02')) ◁ cv02 ▷ (x01 ⊗ x12 ⊗ x23 ⊗ x23' ⊗ x12') ⊗≫
          ((x02 ⊗ x23) ⊗ x23') ◁ ((x02' ⊗ x02) ◁ (N.β (triangle x02' x01 x12) h x23).hom ≫
            eR02 ▷ (x23 ⊗ triangle x02' x01 x12)) ▷ (x23' ⊗ x12') ⊗≫
          (x02 ⊗ x23) ◁ eR23 ▷ (triangle x02' x01 x12 ⊗ x23' ⊗ x12') ⊗≫
          x02 ◁ (N.β (triangle x02' x01 x12) h x23).inv ▷ (x23' ⊗ x12') ⊗≫
          ev02 ▷ ((x01 ⊗ x12) ⊗ x23 ⊗ x23' ⊗ x12') ⊗≫
          (x01 ⊗ x12) ◁ ev23 ▷ x12' ⊗≫ x01 ◁ ev12 ⊗≫ 𝟙 x01 := by
          simp only [core]; monoidal
      _ = 𝟙 _ ⊗≫ ((x02 ⊗ x23) ⊗ (x23' ⊗ x02') ⊗ x01) ◁ cv12 ⊗≫
          ((x02 ⊗ x23) ⊗ x23') ◁ ((x02' ⊗ (x01 ⊗ x12)) ◁ cv23 ≫
            (𝟙 x02' ⊗≫ x02' ◁ cv02 ⊗≫ eR02 ▷ x02' ⊗≫ 𝟙 x02') ▷ (x01 ⊗ x12) ▷ (x23 ⊗ x23')) ▷
              x12' ⊗≫
          (x02 ⊗ x23) ◁ (𝟙 _ ⊗≫ x23' ◁ (N.β (triangle x02' x01 x12) h x23).hom ▷ x23' ⊗≫
              eR23 ▷ (triangle x02' x01 x12 ⊗ x23') ⊗≫ 𝟙 _ :
              x23' ⊗ ((triangle x02' x01 x12 ⊗ x23) ⊗ x23') ⟶
                triangle x02' x01 x12 ⊗ x23') ▷ x12' ⊗≫
          x02 ◁ (N.β (triangle x02' x01 x12) h x23).inv ▷ (x23' ⊗ x12') ⊗≫
          ev02 ▷ ((x01 ⊗ x12) ⊗ x23 ⊗ x23' ⊗ x12') ⊗≫
          (x01 ⊗ x12) ◁ ev23 ▷ x12' ⊗≫ x01 ◁ ev12 ⊗≫ 𝟙 x01 := by
          rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ ((x02 ⊗ x23) ⊗ (x23' ⊗ x02') ⊗ x01) ◁ cv12 ⊗≫
          (x02 ⊗ x23) ◁ (x23' ◁ ((ρ_ (triangle x02' x01 x12)).inv ≫ (triangle x02' x01 x12) ◁ cv23 ≫
              (α_ (triangle x02' x01 x12) x23 x23').inv ≫
                (N.β (triangle x02' x01 x12) h x23).hom ▷ x23' ≫
              (α_ x23 (triangle x02' x01 x12) x23').hom) ≫
                (α_ x23' x23 ((triangle x02' x01 x12) ⊗ x23')).inv ≫
              eR23 ▷ ((triangle x02' x01 x12) ⊗ x23') ≫
                (λ_ ((triangle x02' x01 x12) ⊗ x23')).hom) ▷ x12' ⊗≫
          x02 ◁ (N.β (triangle x02' x01 x12) h x23).inv ▷ (x23' ⊗ x12') ⊗≫
          (ev02 ▷ ((x01 ⊗ x12) ⊗ x23 ⊗ x23') ≫ 𝟙_ C ◁ ((x01 ⊗ x12) ◁ ev23)) ▷ x12' ⊗≫
          x01 ◁ ev12 ⊗≫ 𝟙 x01 := by rw [z02]; monoidal
      _ = 𝟙 _ ⊗≫ ((x02 ⊗ x23) ⊗ (x23' ⊗ x02') ⊗ x01) ◁ cv12 ⊗≫
          (x02 ⊗ x23) ◁ (N.β (triangle x02' x01 x12) h x23').inv ▷ x12' ⊗≫
          x02 ◁ (N.β (triangle x02' x01 x12) h x23).inv ▷ (x23' ⊗ x12') ⊗≫
          ((x02 ⊗ x02') ◁ ((x01 ⊗ x12) ◁ ev23) ≫ ev02 ▷ ((x01 ⊗ x12) ⊗ 𝟙_ C)) ▷ x12' ⊗≫
          x01 ◁ ev12 ⊗≫ 𝟙 x01 := by rw [N.β_mate cv23 eR23 z23 (triangle x02' x01 x12) h,
            whisker_exchange]
      _ = 𝟙 _ ⊗≫ ((x02 ⊗ x23) ⊗ (x23' ⊗ x02') ⊗ x01) ◁ cv12 ⊗≫
          x02 ◁ (x23 ◁ (N.β (triangle x02' x01 x12) h x23').inv ≫
            (α_ x23 (triangle x02' x01 x12) x23').inv ≫
              (N.β (triangle x02' x01 x12) h x23).inv ▷ x23' ≫
                (α_ (triangle x02' x01 x12) x23 x23').hom ≫
              (triangle x02' x01 x12) ◁ ev23 ≫ (ρ_ (triangle x02' x01 x12)).hom) ▷ x12' ⊗≫
          ev02 ▷ ((x01 ⊗ x12) ⊗ x12') ⊗≫ x01 ◁ ev12 ⊗≫ 𝟙 x01 := by
          monoidal
      _ = 𝟙 _ ⊗≫ (((x02 ⊗ x23) ⊗ (x23' ⊗ x02') ⊗ x01) ◁ cv12 ≫
            (𝟙 _ ⊗≫ x02 ◁ ev23 ▷ x02' ▷ x01 ⊗≫ ev02 ▷ x01 ⊗≫ 𝟙 x01) ▷ (x12 ⊗ x12')) ⊗≫
          x01 ◁ ev12 ⊗≫ 𝟙 x01 := by
          rw [pass_pair N ev23 (triangle x02' x01 x12) h]; monoidal
      _ = 𝟙 _ ⊗≫ (𝟙 ((x02 ⊗ x23) ⊗ (x23' ⊗ x02') ⊗ x01) ⊗≫ x02 ◁ ev23 ▷ x02' ▷ x01 ⊗≫
            ev02 ▷ x01 ⊗≫ 𝟙 x01) ⊗≫ x01 ◁ (cv12 ≫ ev12) ⊗≫ 𝟙 x01 := by
          rw [whisker_exchange]; monoidal
      _ = _ := by
          rw [hd]
          simp only [monoidalComp, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul,
            Linear.smul_comp]
          congr 1
          monoidal
  let E : (x12 ⊗ x23) ⊗ (x23' ⊗ x12') ⟶ 𝟙_ C := 𝟙 _ ⊗≫ x12 ◁ ev23 ▷ x12' ⊗≫ ev12
  let cvs : 𝟙_ C ⟶ (x12 ⊗ x23) ⊗ (x23' ⊗ x12') := cv12 ⊗≫ x12 ◁ cv23 ▷ x12' ⊗≫
    𝟙 ((x12 ⊗ x23) ⊗ (x23' ⊗ x12'))
  let ins : x01 ⊗ ((x12 ⊗ x23) ⊗ (x23' ⊗ x12')) ⟶
      (x02 ⊗ x23) ⊗ (triangle x02' x01 x12 ⊗ (x23' ⊗ x12')) :=
    𝟙 _ ⊗≫ cv02 ▷ (x01 ⊗ x12 ⊗ x23 ⊗ x23' ⊗ x12') ⊗≫
      x02 ◁ (N.β (triangle x02' x01 x12) h x23).hom ▷ (x23' ⊗ x12') ⊗≫
      𝟙 ((x02 ⊗ x23) ⊗ (triangle x02' x01 x12 ⊗ (x23' ⊗ x12')))
  let R : x01 ⊗ x13 ⟶ ((x02 ⊗ x23) ⊗ (triangle x02' x01 x12 ⊗ (x23' ⊗ x12'))) ⊗ q13 :=
    𝟙 _ ⊗≫ x01 ◁ (x13 ◁ cv13 ⊗≫ ((x13 ⊗ x13') ◁ cvs ≫
      ev13 ▷ ((x12 ⊗ x23) ⊗ (x23' ⊗ x12'))) ▷ q13 ⊗≫
        𝟙 (((x12 ⊗ x23) ⊗ (x23' ⊗ x12')) ⊗ q13)) ⊗≫ ins ▷ q13
  let post : ((x02 ⊗ x23) ⊗ (x23' ⊗ x02')) ⊗
      (((x02 ⊗ x23) ⊗ (triangle x02' x01 x12 ⊗ (x23' ⊗ x12'))) ⊗ q13) ⟶ x01 ⊗ q13 :=
    𝟙 _ ⊗≫ ((x02 ⊗ x23) ⊗ x23') ◁ eR02 ▷
        (x23 ⊗ triangle x02' x01 x12 ⊗ x23' ⊗ x12' ⊗ q13) ⊗≫
      (x02 ⊗ x23) ◁ eR23 ▷ (triangle x02' x01 x12 ⊗ x23' ⊗ x12' ⊗ q13) ⊗≫
      x02 ◁ (N.β (triangle x02' x01 x12) h x23).inv ▷ (x23' ⊗ x12' ⊗ q13) ⊗≫
      ev02 ▷ ((x01 ⊗ x12) ⊗ x23 ⊗ x23' ⊗ x12' ⊗ q13) ⊗≫
      x01 ◁ E ▷ q13 ⊗≫ 𝟙 (x01 ⊗ q13)
  calc _ = 𝟙 _ ⊗≫ ((x02 ⊗ x23) ⊗ (x23' ⊗ x02')) ◁ ((q03 ⊗ x03') ◁ R ≫
          eR03 ▷ (((x02 ⊗ x23) ⊗ (triangle x02' x01 x12 ⊗ (x23' ⊗ x12'))) ⊗ q13)) ⊗≫
        post ⊗≫ x01 ◁ p13 := by
        simp only [BookPicture.turnRight, coevThreeRight, evThree, tetra, merge,
          NeutralBraiding.insert, pairCell, rightCell, leftCell,
          fallCell, riseCell, R, post, ins, cvs, E]
        monoidal
    _ = 𝟙 _ ⊗≫ ((x02 ⊗ x23) ⊗ (x23' ⊗ x02')) ◁ eR03 ▷ (x01 ⊗ x13) ⊗≫
        ((x02 ⊗ x23) ⊗ (x23' ⊗ x02')) ◁ R ⊗≫ post ⊗≫ x01 ◁ p13 := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ ((x02 ⊗ x23) ⊗ (x23' ⊗ x02')) ◁ eR03 ▷ (x01 ⊗ x13) ⊗≫
        ((((x02 ⊗ x23) ⊗ (x23' ⊗ x02')) ⊗ x01) ◁ (𝟙 x13 ⊗≫ x13 ◁ cv13 ⊗≫ ev13 ▷ q13 ⊗≫
          𝟙 q13) ≫ core ▷ q13) ⊗≫ x01 ◁ p13 := by
        simp only [R]
        rw [whisker_exchange]
        simp only [post, ins, cvs, E, core]
        monoidal
    _ = 𝟙 _ ⊗≫ ((x02 ⊗ x23) ⊗ (x23' ⊗ x02')) ◁ eR03 ▷ (x01 ⊗ x13) ⊗≫
        core ▷ x13 ⊗≫ x01 ◁ (𝟙 x13 ⊗≫ x13 ◁ cv13 ⊗≫ ev13 ▷ q13 ⊗≫ p13) := by
        rw [whisker_exchange]; monoidal
    _ = d • (𝟙 _ ⊗≫ ((x02 ⊗ x23) ⊗ (x23' ⊗ x02')) ◁ eR03 ▷ (x01 ⊗ x13) ⊗≫
          (𝟙 ((x02 ⊗ x23) ⊗ (x23' ⊗ x02') ⊗ x01) ⊗≫ x02 ◁ ev23 ▷ x02' ▷ x01 ⊗≫
            ev02 ▷ x01 ⊗≫ 𝟙 x01) ▷ x13 ⊗≫ 𝟙 (x01 ⊗ x13)) := by
        rw [hcore, m13]
        simp only [monoidalComp, MonoidalLinear.smul_whiskerRight, Linear.comp_smul,
          Linear.smul_comp]
        congr 1
        monoidal
    _ = _ := by
        congr 1
        calc _ = 𝟙 _ ⊗≫ (((x02 ⊗ x23) ⊗ (x23' ⊗ x02')) ◁ (p03 ▷ x03' ≫ ev03) ≫
              (𝟙 _ ⊗≫ x02 ◁ ev23 ▷ x02' ⊗≫ ev02 : (x02 ⊗ x23) ⊗ (x23' ⊗ x02') ⟶ 𝟙_ C) ▷
                𝟙_ C) ▷ (x01 ⊗ x13) ⊗≫ 𝟙 (x01 ⊗ x13) := by rw [z03]; monoidal
          _ = 𝟙 _ ⊗≫ ((𝟙 _ ⊗≫ x02 ◁ ev23 ▷ x02' ⊗≫ ev02 : (x02 ⊗ x23) ⊗ (x23' ⊗ x02') ⟶ 𝟙_ C) ▷
                (q03 ⊗ x03') ≫ 𝟙_ C ◁ (p03 ▷ x03' ≫ ev03)) ▷ (x01 ⊗ x13) ⊗≫ 𝟙 (x01 ⊗ x13) := by
            rw [whisker_exchange]
          _ = _ := by simp only [pairCell, fallCell, riseCell]; monoidal

end DefectTQFT.BookCells
