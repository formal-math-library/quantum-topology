/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookTriangles

/-!
# A flip with the left leg turned round

A coupon whose bottom left leg is turned up and whose top right leg is turned down carries the
sweep of the two old triangles, a rising and a falling one, to that of the two new ones, times
the loop of the long edge, which is left.

The pairings are arbitrary, with only the zigzags that are used.

## Main results

* `DefectTQFT.BookCells.turnLeft_tetraNeg`: the flip of a negative coupon.
-/

open CategoryTheory MonoidalCategory DefectTQFT.NeutralBraiding

noncomputable section

universe w v u

namespace DefectTQFT.BookCells

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (N : NeutralBraiding C)
  {x01 x02 x02' x03 x03' x12 x12' x13 x13' x23 x23' q03 q13 : C}
  {k : Type w} [Semiring k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {d : k}

/-- **A negative coupon with its left leg turned round**, from the triangles `012` and `123`
backwards: it carries the sweep of `023` backwards and `013` to theirs, times the loop of `03`. -/
theorem turnLeft_tetraNeg (ev02 : x02 ⊗ x02' ⟶ 𝟙_ C) (cvL02 : 𝟙_ C ⟶ x02' ⊗ x02)
    (ev12 : x12 ⊗ x12' ⟶ 𝟙_ C)
    (ev23 : x23 ⊗ x23' ⟶ 𝟙_ C) (cvL23 : 𝟙_ C ⟶ x23' ⊗ x23)
    (ev03 : x03 ⊗ x03' ⟶ 𝟙_ C) (p03 : q03 ⟶ x03) (cP03 : 𝟙_ C ⟶ q03 ⊗ x03')
    (cv13 : 𝟙_ C ⟶ x13 ⊗ x13') (eQ13 : x13' ⊗ q13 ⟶ 𝟙_ C) (p13 : q13 ⟶ x13)
    (z02 : (𝟙 x02 ⊗≫ x02 ◁ cvL02 ⊗≫ ev02 ▷ x02 ⊗≫ 𝟙 x02) = 𝟙 x02)
    (z23 : (𝟙 x23 ⊗≫ x23 ◁ cvL23 ⊗≫ ev23 ▷ x23 ⊗≫ 𝟙 x23) = 𝟙 x23)
    (z13 : (𝟙 q13 ⊗≫ cv13 ▷ q13 ⊗≫ x13 ◁ eQ13 ⊗≫ 𝟙 x13) = p13)
    (h : N.mem (triangle x02' x01 x12))
    (hd : cP03 ≫ p03 ▷ x03' ≫ ev03 = d • 𝟙 (𝟙_ C)) :
    (x02 ⊗ x23) ◁ BookPicture.turnLeft (N.tetraNeg x03' x01 x12 x23 ev02 cv13 h)
        (coevThree cP03 cvL02 cvL23) (evThreeRight eQ13 ev12 ev23) ≫
      pairCell (riseCell ev02 ev23 p03) (fallCell ev03 (x01 ⊗ x13)) =
    d • pairCell (rightCell N (fallCell ev02 (x01 ⊗ x12)) h x23 ≫ (α_ x01 x12 x23).hom)
      (leftCell (riseCell ev12 ev23 p13) x01) := by
  let Q : C := (x23' ⊗ x12') ⊗ q13
  let P : C := x02 ⊗ x23
  let a' : C := (x23' ⊗ x02') ⊗ q03
  let M' : P ⊗ (triangle x02' x01 x12 ⊗ Q) ⟶ x01 ⊗ x13 :=
    𝟙 _ ⊗≫ N.uninsert ev02 (x01 ⊗ x12) x23 h ▷ Q ⊗≫
      split cv13 x01 (x12 ⊗ x23) ▷ Q ⊗≫
      (x01 ⊗ x13) ◁ evThreeRight eQ13 ev12 ev23 ⊗≫ 𝟙 (x01 ⊗ x13)
  let R : P ⊗ a' ⟶ x03 := riseCell ev02 ev23 p03
  let L : 𝟙_ C ⟶ x03 ⊗ x03' := cP03 ≫ p03 ▷ x03'
  have hR : (𝟙 _ ⊗≫ P ◁ coevThree cP03 cvL02 cvL23 ⊗≫ R ▷ triangle x03' x02 x23 ⊗≫ 𝟙 _ :
      P ⟶ x03 ⊗ (x03' ⊗ P)) = 𝟙 P ⊗≫ L ▷ P ⊗≫ 𝟙 (x03 ⊗ (x03' ⊗ P)) := by
    let inner : x02 ⊗ x23 ⟶ (x02 ⊗ x02') ⊗ ((q03 ⊗ x03') ⊗ (x02 ⊗ x23)) :=
      𝟙 _ ⊗≫ x02 ◁ cvL02 ▷ x23 ⊗≫ (x02 ⊗ x02') ◁ cP03 ▷ (x02 ⊗ x23) ⊗≫
        𝟙 ((x02 ⊗ x02') ⊗ ((q03 ⊗ x03') ⊗ (x02 ⊗ x23)))
    let rest : 𝟙_ C ⊗ x23 ⟶ x02' ⊗ ((q03 ⊗ x03') ⊗ (x02 ⊗ x23)) :=
      𝟙 _ ⊗≫ cvL02 ▷ x23 ⊗≫ x02' ◁ cP03 ▷ (x02 ⊗ x23) ⊗≫
        𝟙 (x02' ⊗ ((q03 ⊗ x03') ⊗ (x02 ⊗ x23)))
    calc _ = 𝟙 _ ⊗≫ P ◁ cvL23 ⊗≫
          x02 ◁ ((x23 ⊗ x23') ◁ rest ≫
            ev23 ▷ (x02' ⊗ ((q03 ⊗ x03') ⊗ (x02 ⊗ x23)))) ⊗≫
          ev02 ▷ ((q03 ⊗ x03') ⊗ (x02 ⊗ x23)) ⊗≫ p03 ▷ triangle x03' x02 x23 ⊗≫ 𝟙 _ := by
          simp only [coevThree, R, riseCell, rest, P, a']; monoidal
      _ = 𝟙 _ ⊗≫ x02 ◁ (𝟙 x23 ⊗≫ x23 ◁ cvL23 ⊗≫ ev23 ▷ x23 ⊗≫ 𝟙 x23) ⊗≫
          x02 ◁ cvL02 ▷ x23 ⊗≫
          ((x02 ⊗ x02') ◁ (cP03 ▷ (x02 ⊗ x23)) ≫ ev02 ▷ ((q03 ⊗ x03') ⊗ (x02 ⊗ x23))) ⊗≫
          p03 ▷ triangle x03' x02 x23 ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
          simp only [rest, P]; monoidal
      _ = 𝟙 _ ⊗≫ (𝟙 x02 ⊗≫ x02 ◁ cvL02 ⊗≫ ev02 ▷ x02 ⊗≫ 𝟙 x02) ▷ x23 ⊗≫
          (cP03 ≫ p03 ▷ x03') ▷ (x02 ⊗ x23) ⊗≫ 𝟙 _ := by
          rw [z23, whisker_exchange]; monoidal
      _ = _ := by rw [z02]; simp only [L, P]; monoidal
  calc _ = 𝟙 _ ⊗≫ P ◁ coevThree cP03 cvL02 cvL23 ▷ (triangle x02' x01 x12 ⊗ Q) ⊗≫
        ((P ⊗ a') ◁ (𝟙 (triangle x03' x02 x23 ⊗ (triangle x02' x01 x12 ⊗ Q)) ⊗≫
            x03' ◁ M' ⊗≫ 𝟙 (x03' ⊗ (x01 ⊗ x13))) ≫ R ▷ (x03' ⊗ (x01 ⊗ x13))) ⊗≫
        ev03 ▷ (x01 ⊗ x13) ⊗≫ 𝟙 _ := by
        simp only [BookPicture.turnLeft, tetraNeg, uninsert, split, pairCell, fallCell, M', R, P,
          a', Q]
        monoidal
    _ = 𝟙 _ ⊗≫ (𝟙 P ⊗≫ P ◁ coevThree cP03 cvL02 cvL23 ⊗≫ R ▷ triangle x03' x02 x23 ⊗≫
          𝟙 (x03 ⊗ (x03' ⊗ P))) ▷ (triangle x02' x01 x12 ⊗ Q) ⊗≫
        ((x03 ⊗ x03') ◁ M' ≫ ev03 ▷ (x01 ⊗ x13)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ L ▷ (P ⊗ (triangle x02' x01 x12 ⊗ Q)) ⊗≫
        (ev03 ▷ (P ⊗ (triangle x02' x01 x12 ⊗ Q)) ≫ 𝟙_ C ◁ M') ⊗≫ 𝟙 _ := by
        rw [hR, whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (L ≫ ev03) ▷ (P ⊗ (triangle x02' x01 x12 ⊗ Q)) ⊗≫ M' := by monoidal
    _ = d • M' ≫ 𝟙 _ := by
        rw [show L ≫ ev03 = d • 𝟙 (𝟙_ C) by simpa [L] using hd]
        simp only [monoidalComp, MonoidalLinear.smul_whiskerRight, Linear.comp_smul,
          Linear.smul_comp]
        congr 1
        monoidal
    _ = _ := by
        congr 1
        simp only [Category.comp_id, pairCell, rightCell, leftCell, fallCell, riseCell, M',
          uninsert, split, evThreeRight, P, Q]
        calc _ = 𝟙 _ ⊗≫ x02 ◁ (N.β (triangle x02' x01 x12) h x23).inv ▷
                ((x23' ⊗ x12') ⊗ q13) ⊗≫
              ev02 ▷ ((x01 ⊗ x12) ⊗ x23 ⊗ ((x23' ⊗ x12') ⊗ q13)) ⊗≫
              x01 ◁ (cv13 ▷ ((x12 ⊗ x23) ⊗ ((x23' ⊗ x12') ⊗ q13)) ≫
                (x13 ⊗ x13') ◁ (𝟙 ((x12 ⊗ x23) ⊗ ((x23' ⊗ x12') ⊗ q13)) ⊗≫
                  x12 ◁ ev23 ▷ (x12' ⊗ q13) ⊗≫ ev12 ▷ q13 ⊗≫ 𝟙 q13)) ⊗≫
              (x01 ⊗ x13) ◁ eQ13 ⊗≫ 𝟙 _ := by monoidal
          _ = 𝟙 _ ⊗≫ x02 ◁ (N.β (triangle x02' x01 x12) h x23).inv ▷ ((x23' ⊗ x12') ⊗ q13) ⊗≫
              ev02 ▷ ((x01 ⊗ x12) ⊗ x23 ⊗ ((x23' ⊗ x12') ⊗ q13)) ⊗≫
              (x01 ⊗ x12) ◁ ev23 ▷ (x12' ⊗ q13) ⊗≫ x01 ◁ ev12 ▷ q13 ⊗≫
              x01 ◁ (𝟙 q13 ⊗≫ cv13 ▷ q13 ⊗≫ x13 ◁ eQ13 ⊗≫ 𝟙 x13) ⊗≫ 𝟙 _ := by
            rw [← whisker_exchange]; monoidal
          _ = _ := by rw [z13]; monoidal

end DefectTQFT.BookCells
