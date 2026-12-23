/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookTriangles

/-!
# Flips with one leg turned round at the middle edge

A negative coupon with its right leg turned round, and a positive one with its left leg turned
round, exchange the sweep of the triangles `013` and `023` with that of `123` and `012`, times
the loop of the edge that is left.

The pairings are arbitrary, with only the zigzags that are used.

## Main results

* `DefectTQFT.BookCells.turnRight_tetraNeg`: the flip of a negative coupon turned to the right.
* `DefectTQFT.BookCells.turnLeft_tetra`: the flip of a positive coupon turned to the left.
-/

open CategoryTheory MonoidalCategory DefectTQFT.NeutralBraiding

noncomputable section

universe w v u

namespace DefectTQFT.BookCells

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

variable (N : NeutralBraiding C)
  {x01 x01' x02 x02' x03 x03' x12 x12' x13 x13' x23 q02 q03 : C}

/-- A copairing of two members is passed by moving both back. -/
theorem pass_coev (h1 : N.mem (𝟙_ C)) {P P' : C} (hP : N.mem P) (hP' : N.mem P')
    (cv : 𝟙_ C ⟶ P ⊗ P') (Y : C) :
    (ρ_ Y).inv ≫ Y ◁ cv ≫ (α_ Y P P').inv ≫ (N.β P hP Y).inv ▷ P' ≫ (α_ P Y P').hom ≫
        P ◁ (N.β P' hP' Y).inv ≫ (α_ P P' Y).inv = (λ_ Y).inv ≫ cv ▷ Y := by
  have hn := N.natural_left h1 (N.tensor_mem hP hP') cv Y
  rw [N.β_unit h1] at hn
  rw [← cancel_mono (N.β (P ⊗ P') (N.tensor_mem hP hP') Y).hom, Category.assoc _ (cv ▷ Y), hn,
    N.β_tensor_left P P' hP hP' (N.tensor_mem hP hP')]
  simp

variable {k : Type w} [Semiring k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- **A negative coupon with its right leg turned round**, from the triangles `013` backwards
and `023`: it carries the sweep of `123` and of `012` backwards to theirs, times the loop of
`12`. -/
theorem turnRight_tetraNeg (ev01 : x01 ⊗ x01' ⟶ 𝟙_ C) (eR01 : x01' ⊗ x01 ⟶ 𝟙_ C)
    (cv01 : 𝟙_ C ⟶ x01 ⊗ x01') (ev02 : x02 ⊗ x02' ⟶ 𝟙_ C) (cQ02 : 𝟙_ C ⟶ x02' ⊗ q02)
    (p02 : q02 ⟶ x02) (ev12 : x12 ⊗ x12' ⟶ 𝟙_ C) (cv12 : 𝟙_ C ⟶ x12 ⊗ x12')
    (ev03 : x03 ⊗ x03' ⟶ 𝟙_ C) (eP03 : q03 ⊗ x03' ⟶ 𝟙_ C) (p03 : q03 ⟶ x03)
    (ev13 : x13 ⊗ x13' ⟶ 𝟙_ C) (eR13 : x13' ⊗ x13 ⟶ 𝟙_ C) (cv13 : 𝟙_ C ⟶ x13 ⊗ x13')
    (z01 : (𝟙 x01' ⊗≫ x01' ◁ cv01 ⊗≫ eR01 ▷ x01' ⊗≫ 𝟙 x01') = 𝟙 x01')
    (z02 : (𝟙 x02 ⊗≫ x02 ◁ cQ02 ⊗≫ ev02 ▷ q02 ⊗≫ p02) = 𝟙 x02)
    (z13 : (𝟙 x13' ⊗≫ x13' ◁ cv13 ⊗≫ eR13 ▷ x13' ⊗≫ 𝟙 x13') = 𝟙 x13')
    (z03 : p03 ▷ x03' ≫ ev03 = eP03) (h1 : N.mem (𝟙_ C))
    {d : k} (hd : cv12 ≫ ev12 = d • 𝟙 (𝟙_ C)) (h : N.mem (triangle x02' x01 x12))
    (h' : N.mem ((x12' ⊗ x01') ⊗ q02)) :
    (x01 ⊗ x13) ◁ BookPicture.turnRight (N.tetraNeg x03' x01 x12 x23 ev02 cv13 h)
        (coevThreeRight cQ02 cv01 cv12) (evThree eP03 eR01 eR13) ≫
      pairCell (leftCell (fallCell ev13 (x12 ⊗ x23)) x01 ≫ (α_ x01 x12 x23).inv)
        (rightCell N (riseCell ev01 ev12 p02) h' x23) =
      d • pairCell (riseCell ev01 ev13 p03) (fallCell ev03 (x02 ⊗ x23)) := by
  set B : C := triangle x02' x01 x12
  set B' : C := (x12' ⊗ x01') ⊗ q02
  let cB : 𝟙_ C ⟶ B ⊗ B' := coevThreeRight cQ02 cv01 cv12
  let H : x02 ⊗ x23 ⟶ x01 ⊗ (x12 ⊗ (x23 ⊗ B')) :=
    𝟙 _ ⊗≫ (x02 ⊗ x23) ◁ cB ⊗≫ x02 ◁ (N.β B h x23).inv ▷ B' ⊗≫
      ev02 ▷ ((x01 ⊗ x12) ⊗ x23 ⊗ B') ⊗≫ 𝟙 _
  let R : x02 ⊗ x23 ⟶ (x01 ⊗ x13) ⊗ (x13' ⊗ (x12 ⊗ (x23 ⊗ B'))) :=
    H ⊗≫ x01 ◁ cv13 ▷ (x12 ⊗ x23 ⊗ B') ⊗≫ 𝟙 _
  let post : x01 ⊗ (x12 ⊗ (x23 ⊗ B')) ⟶ x02 ⊗ x23 :=
    𝟙 _ ⊗≫ (x01 ⊗ x12) ◁ (N.β B' h' x23).inv ⊗≫ x01 ◁ ev12 ▷ (x01' ⊗ q02 ⊗ x23) ⊗≫
      ev01 ▷ (q02 ⊗ x23) ⊗≫ p02 ▷ x23
  let S : x01' ⊗ (x02 ⊗ x23) ⟶ x12 ⊗ (x23 ⊗ B') :=
    x01' ◁ H ⊗≫ eR01 ▷ (x12 ⊗ x23 ⊗ B') ⊗≫ 𝟙 _
  let G : (x01 ⊗ x01') ⊗ (x02 ⊗ x23) ⟶ x02 ⊗ x23 := 𝟙 _ ⊗≫ x01 ◁ S ⊗≫ post
  have hG : G = d • (ev01 ▷ (x02 ⊗ x23) ≫ (λ_ (x02 ⊗ x23)).hom) := by
    let E0 : (((x01 ⊗ x01') ⊗ x02) ⊗ x02') ⊗ x01 ⟶ x01 :=
      𝟙 _ ⊗≫ (x01 ⊗ x01') ◁ ev02 ▷ x01 ⊗≫ x01 ◁ eR01 ⊗≫ 𝟙 x01
    let E : ((x01 ⊗ x01') ⊗ x02) ⊗ B ⟶ x01 ⊗ x12 := 𝟙 _ ⊗≫ E0 ▷ x12
    calc G
        = 𝟙 _ ⊗≫ ((x01 ⊗ x01') ⊗ x02) ◁ (x23 ◁ cB ⊗≫ (N.β B h x23).inv ▷ B' ⊗≫
            𝟙 (B ⊗ x23 ⊗ B')) ⊗≫
          (E ▷ (x23 ⊗ B') ≫ (x01 ⊗ x12) ◁ (N.β B' h' x23).inv) ⊗≫
          x01 ◁ ev12 ▷ (x01' ⊗ q02 ⊗ x23) ⊗≫ ev01 ▷ (q02 ⊗ x23) ⊗≫ p02 ▷ x23 := by
          simp only [G, S, H, post, E, E0]; monoidal
      _ = 𝟙 _ ⊗≫ ((x01 ⊗ x01') ⊗ x02) ◁ ((ρ_ x23).inv ≫ x23 ◁ cB ≫ (α_ x23 B B').inv ≫
            (N.β B h x23).inv ▷ B' ≫ (α_ B x23 B').hom ≫ B ◁ (N.β B' h' x23).inv ≫
              (α_ B B' x23).inv) ⊗≫
          E ▷ (B' ⊗ x23) ⊗≫
          x01 ◁ ev12 ▷ (x01' ⊗ q02 ⊗ x23) ⊗≫ ev01 ▷ (q02 ⊗ x23) ⊗≫ p02 ▷ x23 := by
          rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (((x01 ⊗ x01') ⊗ x02) ◁ cQ02 ⊗≫
            (((x01 ⊗ x01') ⊗ x02) ⊗ x02') ◁ cv01 ▷ q02 ⊗≫
            (((((x01 ⊗ x01') ⊗ x02) ⊗ x02') ⊗ x01) ◁ cv12 ≫ E0 ▷ (x12 ⊗ x12')) ▷ (x01' ⊗ q02) ⊗≫
            x01 ◁ ev12 ▷ (x01' ⊗ q02) ⊗≫ ev01 ▷ q02 ⊗≫ p02) ▷ x23 := by
          rw [pass_coev N h1]
          simp only [E, cB, coevThreeRight]; monoidal
      _ = 𝟙 _ ⊗≫ (((x01 ⊗ x01') ⊗ x02) ◁ cQ02 ⊗≫
            (((x01 ⊗ x01') ⊗ x02) ⊗ x02') ◁ cv01 ▷ q02 ⊗≫
            E0 ▷ (x01' ⊗ q02) ⊗≫ x01 ◁ (cv12 ≫ ev12) ▷ (x01' ⊗ q02) ⊗≫
            ev01 ▷ q02 ⊗≫ p02) ▷ x23 := by
          rw [whisker_exchange]; monoidal
      _ = d • (𝟙 _ ⊗≫ (((x01 ⊗ x01') ⊗ x02) ◁ cQ02 ⊗≫
            (x01 ⊗ x01') ◁ ((x02 ⊗ x02') ◁ cv01 ≫ ev02 ▷ (x01 ⊗ x01')) ▷ q02 ⊗≫
            x01 ◁ eR01 ▷ (x01' ⊗ q02) ⊗≫ ev01 ▷ q02 ⊗≫ p02) ▷ x23) := by
          rw [hd]
          simp only [monoidalComp, MonoidalLinear.smul_whiskerRight,
            MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.smul_comp]
          congr 1
          simp only [E0]; monoidal
      _ = d • (𝟙 _ ⊗≫ (((x01 ⊗ x01') ⊗ x02) ◁ cQ02 ⊗≫
            (x01 ⊗ x01') ◁ ev02 ▷ q02 ⊗≫
            x01 ◁ (𝟙 x01' ⊗≫ x01' ◁ cv01 ⊗≫ eR01 ▷ x01' ⊗≫ 𝟙 x01') ▷ q02 ⊗≫
            ev01 ▷ q02 ⊗≫ p02) ▷ x23) := by
          rw [whisker_exchange]; congr 1; monoidal
      _ = d • (𝟙 _ ⊗≫ ((x01 ⊗ x01') ◁ (𝟙 x02 ⊗≫ x02 ◁ cQ02 ⊗≫ ev02 ▷ q02 ⊗≫ 𝟙 q02) ≫
            ev01 ▷ q02) ▷ x23 ⊗≫ p02 ▷ x23) := by
          rw [z01]; congr 1; monoidal
      _ = d • (𝟙 _ ⊗≫ ev01 ▷ x02 ▷ x23 ⊗≫
            (𝟙 x02 ⊗≫ x02 ◁ cQ02 ⊗≫ ev02 ▷ q02 ⊗≫ p02) ▷ x23) := by
          rw [whisker_exchange]; congr 1; monoidal
      _ = _ := by rw [z02]; congr 1; monoidal
  calc _ = 𝟙 _ ⊗≫ ((x01 ⊗ x13) ⊗ (x13' ⊗ x01')) ◁ ((q03 ⊗ x03') ◁ R ≫
          eP03 ▷ ((x01 ⊗ x13) ⊗ (x13' ⊗ (x12 ⊗ (x23 ⊗ B'))))) ⊗≫
        ((x01 ⊗ x13) ⊗ x13') ◁ eR01 ▷ (x13 ⊗ x13' ⊗ x12 ⊗ x23 ⊗ B') ⊗≫
        (x01 ⊗ x13) ◁ eR13 ▷ (x13' ⊗ x12 ⊗ x23 ⊗ B') ⊗≫
        x01 ◁ ev13 ▷ (x12 ⊗ x23 ⊗ B') ⊗≫ post := by
        simp only [BookPicture.turnRight, evThree, tetraNeg, NeutralBraiding.uninsert,
          NeutralBraiding.split, pairCell, rightCell, leftCell, fallCell, riseCell, R, H, cB,
          coevThreeRight, post]
        monoidal
    _ = 𝟙 _ ⊗≫ ((x01 ⊗ x13) ⊗ (x13' ⊗ x01')) ◁ eP03 ▷ (x02 ⊗ x23) ⊗≫
        ((x01 ⊗ x13) ⊗ (x13' ⊗ x01')) ◁ H ⊗≫
        ((x01 ⊗ x13) ⊗ x13') ◁ ((x01' ⊗ x01) ◁ (cv13 ▷ (x12 ⊗ x23 ⊗ B')) ≫
          eR01 ▷ ((x13 ⊗ x13') ⊗ (x12 ⊗ x23 ⊗ B'))) ⊗≫
        (x01 ⊗ x13) ◁ eR13 ▷ (x13' ⊗ x12 ⊗ x23 ⊗ B') ⊗≫
        x01 ◁ ev13 ▷ (x12 ⊗ x23 ⊗ B') ⊗≫ post := by
        rw [whisker_exchange]; simp only [R]; monoidal
    _ = 𝟙 _ ⊗≫ ((x01 ⊗ x13) ⊗ (x13' ⊗ x01')) ◁ eP03 ▷ (x02 ⊗ x23) ⊗≫
        x01 ◁ ((x13 ⊗ x13') ◁ S ⊗≫
          x13 ◁ (𝟙 x13' ⊗≫ x13' ◁ cv13 ⊗≫ eR13 ▷ x13' ⊗≫ 𝟙 x13') ▷ (x12 ⊗ x23 ⊗ B') ⊗≫
          ev13 ▷ (x12 ⊗ x23 ⊗ B')) ⊗≫ post := by
        rw [whisker_exchange]; simp only [S]; monoidal
    _ = 𝟙 _ ⊗≫ ((x01 ⊗ x13) ⊗ (x13' ⊗ x01')) ◁ eP03 ▷ (x02 ⊗ x23) ⊗≫
        x01 ◁ ((x13 ⊗ x13') ◁ S ≫ ev13 ▷ (x12 ⊗ (x23 ⊗ B'))) ⊗≫ post := by
        rw [z13]; monoidal
    _ = 𝟙 _ ⊗≫ ((x01 ⊗ x13) ⊗ (x13' ⊗ x01')) ◁ eP03 ▷ (x02 ⊗ x23) ⊗≫
        x01 ◁ ev13 ▷ (x01' ⊗ x02 ⊗ x23) ⊗≫ G ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; simp only [G]; monoidal
    _ = d • (𝟙 _ ⊗≫ (((x01 ⊗ x13) ⊗ (x13' ⊗ x01')) ◁ (p03 ▷ x03' ≫ ev03) ≫
          (𝟙 _ ⊗≫ x01 ◁ ev13 ▷ x01' ⊗≫ ev01 : (x01 ⊗ x13) ⊗ (x13' ⊗ x01') ⟶ 𝟙_ C) ▷ 𝟙_ C) ▷
            (x02 ⊗ x23) ⊗≫ 𝟙 (x02 ⊗ x23)) := by
        rw [hG, z03]
        simp only [monoidalComp, Linear.comp_smul, Linear.smul_comp]
        congr 1
        monoidal
    _ = _ := by
        rw [whisker_exchange]
        simp only [pairCell, fallCell, riseCell]
        congr 1
        monoidal

/-- **A positive coupon with its left leg turned round**, from the triangles `123` and `012`
backwards: it carries the sweep of `013` backwards and of `023` to theirs, times the loop of
`03`. -/
theorem turnLeft_tetra (ev01 : x01 ⊗ x01' ⟶ 𝟙_ C) (cvL01 : 𝟙_ C ⟶ x01' ⊗ x01)
    (cv02 : 𝟙_ C ⟶ x02 ⊗ x02') (eQ02 : x02' ⊗ q02 ⟶ 𝟙_ C) (p02 : q02 ⟶ x02)
    (ev12 : x12 ⊗ x12' ⟶ 𝟙_ C)
    (ev03 : x03 ⊗ x03' ⟶ 𝟙_ C) (cP03 : 𝟙_ C ⟶ q03 ⊗ x03') (p03 : q03 ⟶ x03)
    (ev13 : x13 ⊗ x13' ⟶ 𝟙_ C) (cvL13 : 𝟙_ C ⟶ x13' ⊗ x13)
    (z01 : (𝟙 x01 ⊗≫ x01 ◁ cvL01 ⊗≫ ev01 ▷ x01 ⊗≫ 𝟙 x01) = 𝟙 x01)
    (z02 : (𝟙 q02 ⊗≫ cv02 ▷ q02 ⊗≫ x02 ◁ eQ02 ⊗≫ 𝟙 x02) = p02)
    (z13 : (𝟙 x13' ⊗≫ cvL13 ▷ x13' ⊗≫ x13' ◁ ev13 ⊗≫ 𝟙 x13') = 𝟙 x13')
    (h1 : N.mem (𝟙_ C)) {d : k} (hd : cP03 ≫ p03 ▷ x03' ≫ ev03 = d • 𝟙 (𝟙_ C))
    (h : N.mem (triangle x02' x01 x12)) (h' : N.mem ((x12' ⊗ x01') ⊗ q02)) :
    (x01 ⊗ x13) ◁ BookPicture.turnLeft (N.tetra x03' x01 x12 x23 ev13 cv02 h)
        (coevThree cP03 cvL01 cvL13) (evThreeRight eQ02 ev01 ev12) ≫
      pairCell (riseCell ev01 ev13 p03) (fallCell ev03 (x02 ⊗ x23)) =
      d • pairCell (leftCell (fallCell ev13 (x12 ⊗ x23)) x01 ≫ (α_ x01 x12 x23).inv)
        (rightCell N (riseCell ev01 ev12 p02) h' x23) := by
  set B : C := triangle x02' x01 x12
  set B' : C := (x12' ⊗ x01') ⊗ q02
  let eB : B ⊗ B' ⟶ 𝟙_ C := evThreeRight eQ02 ev01 ev12
  let K : x01 ⊗ (x12 ⊗ (x23 ⊗ B')) ⟶ x02 ⊗ x23 :=
    𝟙 _ ⊗≫ cv02 ▷ (x01 ⊗ x12) ▷ (x23 ⊗ B') ⊗≫
      x02 ◁ ((N.β B h x23).hom ▷ B' ≫ (α_ x23 B B').hom ≫ x23 ◁ eB ≫ (ρ_ x23).hom)
  have hK : K = 𝟙 _ ⊗≫ rightCell N (riseCell ev01 ev12 p02) h' x23 := by
    calc K = 𝟙 _ ⊗≫ ((cv02 ▷ (x01 ⊗ x12)) ▷ (x23 ⊗ B') ≫
            ((x02 ⊗ x02') ⊗ (x01 ⊗ x12)) ◁ (N.β B' h' x23).inv) ⊗≫
          x02 ◁ eB ▷ x23 ⊗≫ 𝟙 _ := by
          simp only [K]; rw [N.β_turn h1 h h' eB x23]; monoidal
      _ = 𝟙 _ ⊗≫ (x01 ⊗ x12) ◁ (N.β B' h' x23).inv ⊗≫
          (cv02 ▷ ((x01 ⊗ x12) ⊗ B') ≫ (x02 ⊗ x02') ◁
            (𝟙 _ ⊗≫ x01 ◁ ev12 ▷ (x01' ⊗ q02) ⊗≫ ev01 ▷ q02 ⊗≫ 𝟙 q02 :
              (x01 ⊗ x12) ⊗ B' ⟶ q02)) ▷ x23 ⊗≫
          x02 ◁ eQ02 ▷ x23 ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
          simp only [eB, evThreeRight]
          monoidal
      _ = 𝟙 _ ⊗≫ (x01 ⊗ x12) ◁ (N.β B' h' x23).inv ⊗≫
          x01 ◁ ev12 ▷ (x01' ⊗ q02 ⊗ x23) ⊗≫ ev01 ▷ (q02 ⊗ x23) ⊗≫
          (𝟙 q02 ⊗≫ cv02 ▷ q02 ⊗≫ x02 ◁ eQ02 ⊗≫ 𝟙 x02) ▷ x23 := by
          rw [← whisker_exchange]; monoidal
      _ = _ := by rw [z02]; simp only [rightCell, riseCell]; monoidal
  let M : C := (x01' ⊗ (q03 ⊗ x03')) ⊗ x01
  let c : 𝟙_ C ⟶ M := cvL01 ⊗≫ x01' ◁ cP03 ▷ x01 ⊗≫ 𝟙 M
  let T : M ⊗ (x12 ⊗ (x23 ⊗ B')) ⟶ (x01' ⊗ q03) ⊗ (x03' ⊗ (x02 ⊗ x23)) :=
    𝟙 _ ⊗≫ (x01' ⊗ (q03 ⊗ x03')) ◁ K ⊗≫ 𝟙 _
  let S : x12 ⊗ (x23 ⊗ B') ⟶ (x01' ⊗ q03) ⊗ (x03' ⊗ (x02 ⊗ x23)) :=
    (λ_ _).inv ≫ c ▷ (x12 ⊗ (x23 ⊗ B')) ≫ T
  let L : q03 ⊗ x03' ⟶ 𝟙_ C := p03 ▷ x03' ≫ ev03
  have hL : cP03 ≫ L = d • 𝟙 (𝟙_ C) := hd
  calc _ = 𝟙 _ ⊗≫ (x01 ⊗ x13) ◁ cvL13 ▷ (x13' ⊗ (x12 ⊗ (x23 ⊗ B'))) ⊗≫
        (x01 ⊗ x13) ◁ ((x13' ◁ c) ▷ (x13 ⊗ x13') ≫ (x13' ⊗ M) ◁ ev13) ▷
          (x12 ⊗ (x23 ⊗ B')) ⊗≫
        ((x01 ⊗ x13) ⊗ x13') ◁ T ⊗≫
        x01 ◁ ev13 ▷ (x01' ⊗ q03 ⊗ x03' ⊗ x02 ⊗ x23) ⊗≫
        ev01 ▷ (q03 ⊗ x03' ⊗ x02 ⊗ x23) ⊗≫ L ▷ (x02 ⊗ x23) ⊗≫ 𝟙 _ := by
        simp only [BookPicture.turnLeft, coevThree, evThreeRight, tetra, merge,
          NeutralBraiding.insert, pairCell, fallCell, riseCell, c, M, T, K, eB, L]
        monoidal
    _ = 𝟙 _ ⊗≫ x01 ◁ (x13 ◁
          (𝟙 x13' ⊗≫ cvL13 ▷ x13' ⊗≫ x13' ◁ ev13 ⊗≫ 𝟙 x13') ▷ (x12 ⊗ (x23 ⊗ B')) ⊗≫
          (x13 ⊗ x13') ◁ S ⊗≫ ev13 ▷ ((x01' ⊗ q03) ⊗ (x03' ⊗ (x02 ⊗ x23)))) ⊗≫
        ev01 ▷ (q03 ⊗ x03' ⊗ x02 ⊗ x23) ⊗≫ L ▷ (x02 ⊗ x23) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; simp only [S]; monoidal
    _ = 𝟙 _ ⊗≫ x01 ◁ ((x13 ⊗ x13') ◁ S ≫
          ev13 ▷ ((x01' ⊗ q03) ⊗ (x03' ⊗ (x02 ⊗ x23)))) ⊗≫
        ev01 ▷ (q03 ⊗ x03' ⊗ x02 ⊗ x23) ⊗≫ L ▷ (x02 ⊗ x23) ⊗≫ 𝟙 _ := by
        rw [z13]; monoidal
    _ = 𝟙 _ ⊗≫ x01 ◁ ev13 ▷ (x12 ⊗ (x23 ⊗ B')) ⊗≫ x01 ◁ c ▷ (x12 ⊗ (x23 ⊗ B')) ⊗≫
        (((x01 ⊗ x01') ⊗ (q03 ⊗ x03')) ◁ K ≫
          (ev01 ▷ (q03 ⊗ x03') ⊗≫ L : (x01 ⊗ x01') ⊗ (q03 ⊗ x03') ⟶ 𝟙_ C) ▷ (x02 ⊗ x23)) ⊗≫
        𝟙 _ := by
        rw [whisker_exchange]; simp only [S, T, M]; monoidal
    _ = 𝟙 _ ⊗≫ x01 ◁ ev13 ▷ (x12 ⊗ (x23 ⊗ B')) ⊗≫
        ((ρ_ x01).inv ≫ x01 ◁ cvL01 ≫ (α_ x01 x01' x01).inv) ▷ (x12 ⊗ (x23 ⊗ B')) ⊗≫
        ((x01 ⊗ x01') ◁ cP03 ≫ ev01 ▷ (q03 ⊗ x03')) ▷ (x01 ⊗ x12 ⊗ x23 ⊗ B') ⊗≫
        L ▷ (x01 ⊗ (x12 ⊗ (x23 ⊗ B'))) ⊗≫ K ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; simp only [c, M]; monoidal
    _ = 𝟙 _ ⊗≫ x01 ◁ ev13 ▷ (x12 ⊗ (x23 ⊗ B')) ⊗≫
        (𝟙 x01 ⊗≫ x01 ◁ cvL01 ⊗≫ ev01 ▷ x01 ⊗≫ 𝟙 x01) ▷ (x12 ⊗ (x23 ⊗ B')) ⊗≫
        (cP03 ≫ L) ▷ (x01 ⊗ (x12 ⊗ (x23 ⊗ B'))) ⊗≫ K ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = _ := by
        rw [z01, hL, hK]
        simp only [monoidalComp, MonoidalLinear.smul_whiskerRight, Linear.comp_smul,
          Linear.smul_comp]
        congr 1
        simp only [pairCell, leftCell, fallCell]
        monoidal

end DefectTQFT.BookCells
