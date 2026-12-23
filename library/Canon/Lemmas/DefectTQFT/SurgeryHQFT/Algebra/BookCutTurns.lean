/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookColourHalf
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookCut

/-!
# Turned flips that create a cut edge

A coupon with one leg turned round, followed by the sweep of its two new triangles with the new
edge cut between them, is the sweep of the old triangles and the loop of the cut.  Where the new
edge is behind another one, what the cut splits off passes that edge.

The abstract statements leave the last pairing open: it may take values in any object.

## Main results

* `DefectTQFT.BookCells.cut_turnRight`, `cut_turnLeftNeg`, `cut_turnRightNeg`, `cut_turnLeft`:
  the four turned flips.
-/

open CategoryTheory MonoidalCategory Autonomous DefectTQFT.NeutralBraiding
open CategoryTheory.PivotalCategoryB (leftDualPairing pivotalIso)

noncomputable section

universe v u

namespace DefectTQFT.BookCells

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism after the first of two cells may be counted to the second. -/
theorem pairCell_comp_left {U A V V' B W : C} (F : U ⊗ A ⟶ V) (c : V ⟶ V') (G : V' ⊗ B ⟶ W) :
    pairCell (F ≫ c) G = pairCell F (c ▷ B ≫ G) := by
  simp only [pairCell, comp_whiskerRight, Category.assoc]

/-- An identity of two pairs of cells is kept when all edges and objects are renamed. -/
theorem pairCell_transfer {U U' V V' V₂ V₂' W W' A A' B B' A₂ A₂' B₂ B₂' : C}
    {S : A₂ ⊗ B₂ ⟶ A ⊗ B} {F : U ⊗ A ⟶ V} {G : V ⊗ B ⟶ W} {F₂ : U ⊗ A₂ ⟶ V₂}
    {G₂ : V₂ ⊗ B₂ ⟶ W} (H : U ◁ S ≫ pairCell F G = pairCell F₂ G₂) (f : U' ⟶ U) (g : V' ≅ V)
    (g₂ : V₂' ≅ V₂) (k : W ⟶ W') (φ : A' ≅ A) (ψ : B' ≅ B) (φ₂ : A₂' ≅ A₂) (ψ₂ : B₂' ≅ B₂)
    {S' : A₂' ⊗ B₂' ⟶ A' ⊗ B'} (hS : S' = (φ₂.hom ⊗ₘ ψ₂.hom) ≫ S ≫ (φ.inv ⊗ₘ ψ.inv))
    {F' : U' ⊗ A' ⟶ V'} (hF : F' = (f ⊗ₘ φ.hom) ≫ F ≫ g.inv)
    {G' : V' ⊗ B' ⟶ W'} (hG : G' = (g.hom ⊗ₘ ψ.hom) ≫ G ≫ k)
    {F₂' : U' ⊗ A₂' ⟶ V₂'} (hF₂ : F₂' = (f ⊗ₘ φ₂.hom) ≫ F₂ ≫ g₂.inv)
    {G₂' : V₂' ⊗ B₂' ⟶ W'} (hG₂ : G₂' = (g₂.hom ⊗ₘ ψ₂.hom) ≫ G₂ ≫ k) :
    U' ◁ S' ≫ pairCell F' G' = pairCell F₂' G₂' := by
  have hS' : S' ≫ (φ.hom ⊗ₘ ψ.hom) = (φ₂.hom ⊗ₘ ψ₂.hom) ≫ S := by
    rw [hS]; simp [tensorHom_comp_tensorHom]
  rw [sweep_rename H f g k φ.hom ψ.hom (φ₂.hom ⊗ₘ ψ₂.hom) hS' hF hG, hF₂, hG₂, pairCell_rename]

section Open

variable (N : NeutralBraiding C)
  {x01 x01' x02 x02' x03 x03' x12 x12' x13 x13' x23 x23' q02 q03 q13 Q : C}

/-- A positive coupon with its right leg turned round, the pairing of `12` with values in an
object. -/
theorem turnRight_tetra_cut (ev02 : x02 ⊗ x02' ⟶ 𝟙_ C) (eR02 : x02' ⊗ x02 ⟶ 𝟙_ C)
    (cv02 : 𝟙_ C ⟶ x02 ⊗ x02') (e12 : x12 ⊗ x12' ⟶ Q) (cv12 : 𝟙_ C ⟶ x12 ⊗ x12')
    (ev23 : x23 ⊗ x23' ⟶ 𝟙_ C) (eR23 : x23' ⊗ x23 ⟶ 𝟙_ C) (cv23 : 𝟙_ C ⟶ x23 ⊗ x23')
    (ev03 : x03 ⊗ x03' ⟶ 𝟙_ C) (eR03 : q03 ⊗ x03' ⟶ 𝟙_ C) (p03 : q03 ⟶ x03)
    (ev13 : x13 ⊗ x13' ⟶ 𝟙_ C) (cv13 : 𝟙_ C ⟶ x13' ⊗ q13) (p13 : q13 ⟶ x13)
    (z02 : (𝟙 x02' ⊗≫ x02' ◁ cv02 ⊗≫ eR02 ▷ x02' ⊗≫ 𝟙 x02') = 𝟙 x02')
    (z23 : (𝟙 x23' ⊗≫ x23' ◁ cv23 ⊗≫ eR23 ▷ x23' ⊗≫ 𝟙 x23') = 𝟙 x23')
    (z13 : (𝟙 x13 ⊗≫ x13 ◁ cv13 ⊗≫ ev13 ▷ q13 ⊗≫ p13) = 𝟙 x13)
    (z03 : p03 ▷ x03' ≫ ev03 = eR03) {ω : 𝟙_ C ⟶ Q} (hω : cv12 ≫ e12 = ω)
    (h : N.mem (triangle x02' x01 x12)) :
    (x02 ⊗ x23) ◁ BookPicture.turnRight (N.tetra x03' x01 x12 x23 ev13 cv02 h)
        (coevThreeRight cv13 cv12 cv23) (evThree eR03 eR02 eR23) ≫
      pairCell (rightCell N (fallCell ev02 (x01 ⊗ x12)) h x23 ≫ (α_ x01 x12 x23).hom)
        (leftCell (𝟙 _ ⊗≫ x12 ◁ ev23 ▷ (x12' ⊗ q13) ⊗≫ e12 ▷ q13 ⊗≫ Q ◁ p13 :
          (x12 ⊗ x23) ⊗ ((x23' ⊗ x12') ⊗ q13) ⟶ Q ⊗ x13) x01) =
      pairCell (riseCell ev02 ev23 p03)
        (fallCell ev03 (x01 ⊗ x13) ≫ x01 ◁ ((λ_ x13).inv ≫ ω ▷ x13)) := by
  let T : C := triangle x02' x01 x12
  let P : C := (x02 ⊗ x23) ⊗ (x23' ⊗ x02')
  let EP : P ⟶ 𝟙_ C := 𝟙 _ ⊗≫ x02 ◁ ev23 ▷ x02' ⊗≫ ev02
  let core : P ⊗ x01 ⟶ x01 ⊗ Q :=
    𝟙 _ ⊗≫ (P ⊗ x01) ◁ cv12 ⊗≫ (P ⊗ x01 ⊗ x12) ◁ cv23 ▷ x12' ⊗≫
      P ◁ cv02 ▷ (x01 ⊗ x12 ⊗ x23 ⊗ x23' ⊗ x12') ⊗≫
      (P ⊗ x02) ◁ (N.β T h x23).hom ▷ (x23' ⊗ x12') ⊗≫
      ((x02 ⊗ x23) ⊗ x23') ◁ eR02 ▷ (x23 ⊗ T ⊗ x23' ⊗ x12') ⊗≫
      (x02 ⊗ x23) ◁ eR23 ▷ (T ⊗ x23' ⊗ x12') ⊗≫
      x02 ◁ (N.β T h x23).inv ▷ (x23' ⊗ x12') ⊗≫
      ev02 ▷ ((x01 ⊗ x12) ⊗ x23 ⊗ x23' ⊗ x12') ⊗≫
      (x01 ⊗ x12) ◁ ev23 ▷ x12' ⊗≫ x01 ◁ e12
  have hcore : core = 𝟙 _ ⊗≫ EP ▷ x01 ⊗≫ x01 ◁ ω := by
    calc core
        = 𝟙 _ ⊗≫ (P ⊗ x01) ◁ cv12 ⊗≫ (P ⊗ x01 ⊗ x12) ◁ cv23 ▷ x12' ⊗≫
          P ◁ cv02 ▷ (x01 ⊗ x12 ⊗ x23 ⊗ x23' ⊗ x12') ⊗≫
          ((x02 ⊗ x23) ⊗ x23') ◁ ((x02' ⊗ x02) ◁ (N.β T h x23).hom ≫
            eR02 ▷ (x23 ⊗ T)) ▷ (x23' ⊗ x12') ⊗≫
          (x02 ⊗ x23) ◁ eR23 ▷ (T ⊗ x23' ⊗ x12') ⊗≫
          x02 ◁ (N.β T h x23).inv ▷ (x23' ⊗ x12') ⊗≫
          ev02 ▷ ((x01 ⊗ x12) ⊗ x23 ⊗ x23' ⊗ x12') ⊗≫
          (x01 ⊗ x12) ◁ ev23 ▷ x12' ⊗≫ x01 ◁ e12 := by simp only [core, P]; monoidal
      _ = 𝟙 _ ⊗≫ (P ⊗ x01) ◁ cv12 ⊗≫
          ((x02 ⊗ x23) ⊗ x23') ◁ ((x02' ⊗ (x01 ⊗ x12)) ◁ cv23 ≫
            (𝟙 x02' ⊗≫ x02' ◁ cv02 ⊗≫ eR02 ▷ x02' ⊗≫ 𝟙 x02') ▷ (x01 ⊗ x12) ▷ (x23 ⊗ x23')) ▷
              x12' ⊗≫
          (x02 ⊗ x23) ◁ (𝟙 _ ⊗≫ x23' ◁ (N.β T h x23).hom ▷ x23' ⊗≫
              eR23 ▷ (T ⊗ x23') ⊗≫ 𝟙 _ : x23' ⊗ ((T ⊗ x23) ⊗ x23') ⟶ T ⊗ x23') ▷ x12' ⊗≫
          x02 ◁ (N.β T h x23).inv ▷ (x23' ⊗ x12') ⊗≫
          ev02 ▷ ((x01 ⊗ x12) ⊗ x23 ⊗ x23' ⊗ x12') ⊗≫
          (x01 ⊗ x12) ◁ ev23 ▷ x12' ⊗≫ x01 ◁ e12 := by
          rw [whisker_exchange]; simp only [P, T]; monoidal
      _ = 𝟙 _ ⊗≫ (P ⊗ x01) ◁ cv12 ⊗≫
          (x02 ⊗ x23) ◁ (x23' ◁ ((ρ_ T).inv ≫ T ◁ cv23 ≫ (α_ T x23 x23').inv ≫
                (N.β T h x23).hom ▷ x23' ≫ (α_ x23 T x23').hom) ≫
              (α_ x23' x23 (T ⊗ x23')).inv ≫ eR23 ▷ (T ⊗ x23') ≫
                (λ_ (T ⊗ x23')).hom) ▷ x12' ⊗≫
          x02 ◁ (N.β T h x23).inv ▷ (x23' ⊗ x12') ⊗≫
          (ev02 ▷ ((x01 ⊗ x12) ⊗ x23 ⊗ x23') ≫ 𝟙_ C ◁ ((x01 ⊗ x12) ◁ ev23)) ▷ x12' ⊗≫
          x01 ◁ e12 := by rw [z02]; simp only [P, T]; monoidal
      _ = 𝟙 _ ⊗≫ (P ⊗ x01) ◁ cv12 ⊗≫
          (x02 ⊗ x23) ◁ (N.β T h x23').inv ▷ x12' ⊗≫
          x02 ◁ (N.β T h x23).inv ▷ (x23' ⊗ x12') ⊗≫
          ((x02 ⊗ x02') ◁ ((x01 ⊗ x12) ◁ ev23) ≫ ev02 ▷ ((x01 ⊗ x12) ⊗ 𝟙_ C)) ▷ x12' ⊗≫
          x01 ◁ e12 := by rw [N.β_mate cv23 eR23 z23 T h, whisker_exchange]
      _ = 𝟙 _ ⊗≫ (P ⊗ x01) ◁ cv12 ⊗≫
          x02 ◁ (x23 ◁ (N.β T h x23').inv ≫ (α_ x23 T x23').inv ≫
              (N.β T h x23).inv ▷ x23' ≫ (α_ T x23 x23').hom ≫
              T ◁ ev23 ≫ (ρ_ T).hom) ▷ x12' ⊗≫
          ev02 ▷ ((x01 ⊗ x12) ⊗ x12') ⊗≫ x01 ◁ e12 := by simp only [P, T]; monoidal
      _ = 𝟙 _ ⊗≫ ((P ⊗ x01) ◁ cv12 ≫
            (EP ▷ x01 ⊗≫ 𝟙 x01 : P ⊗ x01 ⟶ x01) ▷ (x12 ⊗ x12')) ⊗≫ x01 ◁ e12 := by
          rw [pass_pair N ev23 T h]; simp only [P, EP, T]; monoidal
      _ = 𝟙 _ ⊗≫ EP ▷ x01 ⊗≫ x01 ◁ (cv12 ≫ e12) := by
          rw [whisker_exchange]; monoidal
      _ = _ := by rw [hω]
  let E : (x12 ⊗ x23) ⊗ (x23' ⊗ x12') ⟶ Q := 𝟙 _ ⊗≫ x12 ◁ ev23 ▷ x12' ⊗≫ e12
  let cvs : 𝟙_ C ⟶ (x12 ⊗ x23) ⊗ (x23' ⊗ x12') := cv12 ⊗≫ x12 ◁ cv23 ▷ x12' ⊗≫
    𝟙 ((x12 ⊗ x23) ⊗ (x23' ⊗ x12'))
  let ins : x01 ⊗ ((x12 ⊗ x23) ⊗ (x23' ⊗ x12')) ⟶ (x02 ⊗ x23) ⊗ (T ⊗ (x23' ⊗ x12')) :=
    𝟙 _ ⊗≫ cv02 ▷ (x01 ⊗ x12 ⊗ x23 ⊗ x23' ⊗ x12') ⊗≫
      x02 ◁ (N.β T h x23).hom ▷ (x23' ⊗ x12') ⊗≫ 𝟙 ((x02 ⊗ x23) ⊗ (T ⊗ (x23' ⊗ x12')))
  let R : x01 ⊗ x13 ⟶ ((x02 ⊗ x23) ⊗ (T ⊗ (x23' ⊗ x12'))) ⊗ q13 :=
    𝟙 _ ⊗≫ x01 ◁ (x13 ◁ cv13 ⊗≫ ((x13 ⊗ x13') ◁ cvs ≫
      ev13 ▷ ((x12 ⊗ x23) ⊗ (x23' ⊗ x12'))) ▷ q13 ⊗≫
        𝟙 (((x12 ⊗ x23) ⊗ (x23' ⊗ x12')) ⊗ q13)) ⊗≫ ins ▷ q13
  let post : P ⊗ (((x02 ⊗ x23) ⊗ (T ⊗ (x23' ⊗ x12'))) ⊗ q13) ⟶ (x01 ⊗ Q) ⊗ q13 :=
    𝟙 _ ⊗≫ ((x02 ⊗ x23) ⊗ x23') ◁ eR02 ▷ (x23 ⊗ T ⊗ x23' ⊗ x12' ⊗ q13) ⊗≫
      (x02 ⊗ x23) ◁ eR23 ▷ (T ⊗ x23' ⊗ x12' ⊗ q13) ⊗≫
      x02 ◁ (N.β T h x23).inv ▷ (x23' ⊗ x12' ⊗ q13) ⊗≫
      ev02 ▷ ((x01 ⊗ x12) ⊗ x23 ⊗ x23' ⊗ x12' ⊗ q13) ⊗≫ x01 ◁ E ▷ q13 ⊗≫ 𝟙 _
  calc _ = 𝟙 _ ⊗≫ P ◁ ((q03 ⊗ x03') ◁ R ≫
          eR03 ▷ (((x02 ⊗ x23) ⊗ (T ⊗ (x23' ⊗ x12'))) ⊗ q13)) ⊗≫
        post ⊗≫ (x01 ⊗ Q) ◁ p13 ⊗≫ 𝟙 _ := by
        simp only [BookPicture.turnRight, coevThreeRight, evThree, tetra, merge,
          NeutralBraiding.insert, pairCell, rightCell, leftCell,
          fallCell, R, post, ins, cvs, E, P, T]
        monoidal
    _ = 𝟙 _ ⊗≫ P ◁ eR03 ▷ (x01 ⊗ x13) ⊗≫ P ◁ R ⊗≫ post ⊗≫ (x01 ⊗ Q) ◁ p13 ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ P ◁ eR03 ▷ (x01 ⊗ x13) ⊗≫
        ((P ⊗ x01) ◁ (𝟙 x13 ⊗≫ x13 ◁ cv13 ⊗≫ ev13 ▷ q13 ⊗≫ 𝟙 q13) ≫ core ▷ q13) ⊗≫
        (x01 ⊗ Q) ◁ p13 ⊗≫ 𝟙 _ := by
        simp only [R]
        rw [whisker_exchange]
        simp only [post, ins, cvs, E, core, P, T]
        monoidal
    _ = 𝟙 _ ⊗≫ P ◁ eR03 ▷ (x01 ⊗ x13) ⊗≫ core ▷ x13 ⊗≫
        (x01 ⊗ Q) ◁ (𝟙 x13 ⊗≫ x13 ◁ cv13 ⊗≫ ev13 ▷ q13 ⊗≫ p13) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (P ◁ (p03 ▷ x03' ≫ ev03) ≫ EP ▷ 𝟙_ C) ▷ (x01 ⊗ x13) ⊗≫
        x01 ◁ ω ▷ x13 ⊗≫ 𝟙 _ := by
        rw [hcore, z13, z03]; monoidal
    _ = _ := by
        rw [whisker_exchange]
        simp only [pairCell, fallCell, riseCell, EP, P]
        monoidal

/-- A negative coupon with its left leg turned round, the edge `03` cut. -/
theorem turnLeft_tetraNeg_cut (ev02 : x02 ⊗ x02' ⟶ 𝟙_ C) (cvL02 : 𝟙_ C ⟶ x02' ⊗ x02)
    (ev12 : x12 ⊗ x12' ⟶ 𝟙_ C) (ev23 : x23 ⊗ x23' ⟶ 𝟙_ C) (cvL23 : 𝟙_ C ⟶ x23' ⊗ x23)
    (e03 : x03 ⊗ x03' ⟶ Q) (p03 : q03 ⟶ x03) (cP03 : 𝟙_ C ⟶ q03 ⊗ x03')
    (cv13 : 𝟙_ C ⟶ x13 ⊗ x13') (eQ13 : x13' ⊗ q13 ⟶ 𝟙_ C) (p13 : q13 ⟶ x13)
    (z02 : (𝟙 x02 ⊗≫ x02 ◁ cvL02 ⊗≫ ev02 ▷ x02 ⊗≫ 𝟙 x02) = 𝟙 x02)
    (z23 : (𝟙 x23 ⊗≫ x23 ◁ cvL23 ⊗≫ ev23 ▷ x23 ⊗≫ 𝟙 x23) = 𝟙 x23)
    (z13 : (𝟙 q13 ⊗≫ cv13 ▷ q13 ⊗≫ x13 ◁ eQ13 ⊗≫ 𝟙 x13) = p13)
    (h : N.mem (triangle x02' x01 x12)) {ω : 𝟙_ C ⟶ Q} (hω : cP03 ≫ p03 ▷ x03' ≫ e03 = ω) :
    (x02 ⊗ x23) ◁ BookPicture.turnLeft (N.tetraNeg x03' x01 x12 x23 ev02 cv13 h)
        (coevThree cP03 cvL02 cvL23) (evThreeRight eQ13 ev12 ev23) ≫
      pairCell (riseCell ev02 ev23 p03)
        ((α_ x03 x03' (x01 ⊗ x13)).inv ≫ e03 ▷ (x01 ⊗ x13)) =
    pairCell (rightCell N (fallCell ev02 (x01 ⊗ x12)) h x23 ≫ (α_ x01 x12 x23).hom)
      (leftCell (riseCell ev12 ev23 p13) x01 ≫ (λ_ (x01 ⊗ x13)).inv ≫ ω ▷ (x01 ⊗ x13)) := by
  let T : C := triangle x02' x01 x12
  let D : C := (x23' ⊗ x12') ⊗ q13
  let P : C := x02 ⊗ x23
  let a' : C := (x23' ⊗ x02') ⊗ q03
  let M' : P ⊗ (T ⊗ D) ⟶ x01 ⊗ x13 :=
    𝟙 _ ⊗≫ N.uninsert ev02 (x01 ⊗ x12) x23 h ▷ D ⊗≫
      split cv13 x01 (x12 ⊗ x23) ▷ D ⊗≫
      (x01 ⊗ x13) ◁ evThreeRight eQ13 ev12 ev23 ⊗≫ 𝟙 (x01 ⊗ x13)
  let R : P ⊗ a' ⟶ x03 := riseCell ev02 ev23 p03
  let L : 𝟙_ C ⟶ x03 ⊗ x03' := cP03 ≫ p03 ▷ x03'
  have hR : (𝟙 _ ⊗≫ P ◁ coevThree cP03 cvL02 cvL23 ⊗≫ R ▷ triangle x03' x02 x23 ⊗≫ 𝟙 _ :
      P ⟶ x03 ⊗ (x03' ⊗ P)) = 𝟙 P ⊗≫ L ▷ P ⊗≫ 𝟙 (x03 ⊗ (x03' ⊗ P)) := by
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
  have hM : M' = pairCell (rightCell N (fallCell ev02 (x01 ⊗ x12)) h x23 ≫ (α_ x01 x12 x23).hom)
      (leftCell (riseCell ev12 ev23 p13) x01) := by
    simp only [pairCell, rightCell, leftCell, fallCell, riseCell, M',
      uninsert, split, evThreeRight, P, D, T]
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
  calc _ = 𝟙 _ ⊗≫ P ◁ coevThree cP03 cvL02 cvL23 ▷ (T ⊗ D) ⊗≫
        ((P ⊗ a') ◁ (𝟙 (triangle x03' x02 x23 ⊗ (T ⊗ D)) ⊗≫
            x03' ◁ M' ⊗≫ 𝟙 (x03' ⊗ (x01 ⊗ x13))) ≫ R ▷ (x03' ⊗ (x01 ⊗ x13))) ⊗≫
        e03 ▷ (x01 ⊗ x13) ⊗≫ 𝟙 _ := by
        simp only [BookPicture.turnLeft, tetraNeg, uninsert, split, pairCell, M', R, P,
          a', D, T]
        monoidal
    _ = 𝟙 _ ⊗≫ (𝟙 P ⊗≫ P ◁ coevThree cP03 cvL02 cvL23 ⊗≫ R ▷ triangle x03' x02 x23 ⊗≫
          𝟙 (x03 ⊗ (x03' ⊗ P))) ▷ (T ⊗ D) ⊗≫
        ((x03 ⊗ x03') ◁ M' ≫ e03 ▷ (x01 ⊗ x13)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ ((L ≫ e03) ▷ (P ⊗ (T ⊗ D)) ≫ Q ◁ M') ⊗≫ 𝟙 _ := by
        rw [hR, whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ M' ≫ ω ▷ (x01 ⊗ x13)) ⊗≫ 𝟙 _ := by
        rw [show L ≫ e03 = ω by simpa [L] using hω, whisker_exchange]
    _ = _ := by
        rw [hM]
        simp only [pairCell]
        monoidal

/-- A negative coupon with its right leg turned round, the pairing of `12` under `01` with values
in an object beside `01`. -/
theorem turnRight_tetraNeg_cut (ev01 : x01 ⊗ x01' ⟶ 𝟙_ C) (eR01 : x01' ⊗ x01 ⟶ 𝟙_ C)
    (cv01 : 𝟙_ C ⟶ x01 ⊗ x01') (ev02 : x02 ⊗ x02' ⟶ 𝟙_ C) (cQ02 : 𝟙_ C ⟶ x02' ⊗ q02)
    (p02 : q02 ⟶ x02) (e12 : x01 ⊗ (x12 ⊗ x12') ⟶ Q ⊗ x01) (cv12 : 𝟙_ C ⟶ x12 ⊗ x12')
    (ev03 : x03 ⊗ x03' ⟶ 𝟙_ C) (eP03 : q03 ⊗ x03' ⟶ 𝟙_ C) (p03 : q03 ⟶ x03)
    (ev13 : x13 ⊗ x13' ⟶ 𝟙_ C) (eR13 : x13' ⊗ x13 ⟶ 𝟙_ C) (cv13 : 𝟙_ C ⟶ x13 ⊗ x13')
    (z01 : (𝟙 x01' ⊗≫ x01' ◁ cv01 ⊗≫ eR01 ▷ x01' ⊗≫ 𝟙 x01') = 𝟙 x01')
    (z02 : (𝟙 x02 ⊗≫ x02 ◁ cQ02 ⊗≫ ev02 ▷ q02 ⊗≫ p02) = 𝟙 x02)
    (z13 : (𝟙 x13' ⊗≫ x13' ◁ cv13 ⊗≫ eR13 ▷ x13' ⊗≫ 𝟙 x13') = 𝟙 x13')
    (z03 : p03 ▷ x03' ≫ ev03 = eP03) (h1 : N.mem (𝟙_ C)) {ω : 𝟙_ C ⟶ Q}
    (hω : (ρ_ x01).inv ≫ x01 ◁ cv12 ≫ e12 = (λ_ x01).inv ≫ ω ▷ x01)
    (h : N.mem (triangle x02' x01 x12)) (h' : N.mem ((x12' ⊗ x01') ⊗ q02)) :
    (x01 ⊗ x13) ◁ BookPicture.turnRight (N.tetraNeg x03' x01 x12 x23 ev02 cv13 h)
        (coevThreeRight cQ02 cv01 cv12) (evThree eP03 eR01 eR13) ≫
      pairCell (leftCell (fallCell ev13 (x12 ⊗ x23)) x01 ≫ (α_ x01 x12 x23).inv)
        (rightCell N (𝟙 _ ⊗≫ e12 ▷ (x01' ⊗ q02) ⊗≫ Q ◁ ev01 ▷ q02 ⊗≫ Q ◁ p02 :
            (x01 ⊗ x12) ⊗ ((x12' ⊗ x01') ⊗ q02) ⟶ Q ⊗ x02) h' x23 ≫ (α_ Q x02 x23).hom) =
      pairCell (riseCell ev01 ev13 p03)
        (fallCell ev03 (x02 ⊗ x23) ≫ (λ_ (x02 ⊗ x23)).inv ≫ ω ▷ (x02 ⊗ x23)) := by
  set B : C := triangle x02' x01 x12
  set B' : C := (x12' ⊗ x01') ⊗ q02
  let cB : 𝟙_ C ⟶ B ⊗ B' := coevThreeRight cQ02 cv01 cv12
  let H : x02 ⊗ x23 ⟶ x01 ⊗ (x12 ⊗ (x23 ⊗ B')) :=
    𝟙 _ ⊗≫ (x02 ⊗ x23) ◁ cB ⊗≫ x02 ◁ (N.β B h x23).inv ▷ B' ⊗≫
      ev02 ▷ ((x01 ⊗ x12) ⊗ x23 ⊗ B') ⊗≫ 𝟙 _
  let R : x02 ⊗ x23 ⟶ (x01 ⊗ x13) ⊗ (x13' ⊗ (x12 ⊗ (x23 ⊗ B'))) :=
    H ⊗≫ x01 ◁ cv13 ▷ (x12 ⊗ x23 ⊗ B') ⊗≫ 𝟙 _
  let post : x01 ⊗ (x12 ⊗ (x23 ⊗ B')) ⟶ Q ⊗ (x02 ⊗ x23) :=
    𝟙 _ ⊗≫ (x01 ⊗ x12) ◁ (N.β B' h' x23).inv ⊗≫ e12 ▷ (x01' ⊗ q02 ⊗ x23) ⊗≫
      Q ◁ ev01 ▷ (q02 ⊗ x23) ⊗≫ Q ◁ p02 ▷ x23
  let S : x01' ⊗ (x02 ⊗ x23) ⟶ x12 ⊗ (x23 ⊗ B') :=
    x01' ◁ H ⊗≫ eR01 ▷ (x12 ⊗ x23 ⊗ B') ⊗≫ 𝟙 _
  let G : (x01 ⊗ x01') ⊗ (x02 ⊗ x23) ⟶ Q ⊗ (x02 ⊗ x23) := 𝟙 _ ⊗≫ x01 ◁ S ⊗≫ post
  have hG : G = 𝟙 _ ⊗≫ ev01 ▷ (x02 ⊗ x23) ⊗≫ ω ▷ (x02 ⊗ x23) := by
    let E0 : (((x01 ⊗ x01') ⊗ x02) ⊗ x02') ⊗ x01 ⟶ x01 :=
      𝟙 _ ⊗≫ (x01 ⊗ x01') ◁ ev02 ▷ x01 ⊗≫ x01 ◁ eR01 ⊗≫ 𝟙 x01
    let E : ((x01 ⊗ x01') ⊗ x02) ⊗ B ⟶ x01 ⊗ x12 := 𝟙 _ ⊗≫ E0 ▷ x12
    let W : (x01 ⊗ x01') ⊗ x02 ⟶ x01 ⊗ (x01' ⊗ q02) :=
      𝟙 _ ⊗≫ ((x01 ⊗ x01') ⊗ x02) ◁ cQ02 ⊗≫ (((x01 ⊗ x01') ⊗ x02) ⊗ x02') ◁ cv01 ▷ q02 ⊗≫
        E0 ▷ (x01' ⊗ q02) ⊗≫ 𝟙 _
    calc G
        = 𝟙 _ ⊗≫ ((x01 ⊗ x01') ⊗ x02) ◁ (x23 ◁ cB ⊗≫ (N.β B h x23).inv ▷ B' ⊗≫
            𝟙 (B ⊗ x23 ⊗ B')) ⊗≫
          (E ▷ (x23 ⊗ B') ≫ (x01 ⊗ x12) ◁ (N.β B' h' x23).inv) ⊗≫
          e12 ▷ (x01' ⊗ q02 ⊗ x23) ⊗≫ Q ◁ ev01 ▷ (q02 ⊗ x23) ⊗≫ Q ◁ p02 ▷ x23 := by
          simp only [G, S, H, post, E, E0]; monoidal
      _ = 𝟙 _ ⊗≫ ((x01 ⊗ x01') ⊗ x02) ◁ ((ρ_ x23).inv ≫ x23 ◁ cB ≫ (α_ x23 B B').inv ≫
            (N.β B h x23).inv ▷ B' ≫ (α_ B x23 B').hom ≫ B ◁ (N.β B' h' x23).inv ≫
              (α_ B B' x23).inv) ⊗≫
          E ▷ (B' ⊗ x23) ⊗≫
          e12 ▷ (x01' ⊗ q02 ⊗ x23) ⊗≫ Q ◁ ev01 ▷ (q02 ⊗ x23) ⊗≫ Q ◁ p02 ▷ x23 := by
          rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (((x01 ⊗ x01') ⊗ x02) ◁ cQ02 ⊗≫
            (((x01 ⊗ x01') ⊗ x02) ⊗ x02') ◁ cv01 ▷ q02 ⊗≫
            (((((x01 ⊗ x01') ⊗ x02) ⊗ x02') ⊗ x01) ◁ cv12 ≫ E0 ▷ (x12 ⊗ x12')) ▷ (x01' ⊗ q02) ⊗≫
            e12 ▷ (x01' ⊗ q02) ⊗≫ Q ◁ ev01 ▷ q02 ⊗≫ Q ◁ p02) ▷ x23 ⊗≫ 𝟙 _ := by
          rw [pass_coev N h1]
          simp only [E, cB, coevThreeRight]; monoidal
      _ = 𝟙 _ ⊗≫ (W ⊗≫ ((ρ_ x01).inv ≫ x01 ◁ cv12 ≫ e12) ▷ (x01' ⊗ q02) ⊗≫
            Q ◁ ev01 ▷ q02 ⊗≫ Q ◁ p02) ▷ x23 ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; simp only [W]; monoidal
      _ = 𝟙 _ ⊗≫ ((𝟙_ C ◁ W ≫ ω ▷ (x01 ⊗ (x01' ⊗ q02))) ⊗≫
            Q ◁ ev01 ▷ q02 ⊗≫ Q ◁ p02) ▷ x23 ⊗≫ 𝟙 _ := by
          rw [hω]; monoidal
      _ = 𝟙 _ ⊗≫ ω ▷ (((x01 ⊗ x01') ⊗ x02) ⊗ x23) ⊗≫
          (Q ◁ (𝟙 ((x01 ⊗ x01') ⊗ x02) ⊗≫ ((x01 ⊗ x01') ⊗ x02) ◁ cQ02 ⊗≫
            (x01 ⊗ x01') ◁ ((x02 ⊗ x02') ◁ cv01 ≫ ev02 ▷ (x01 ⊗ x01')) ▷ q02 ⊗≫
            x01 ◁ eR01 ▷ (x01' ⊗ q02) ⊗≫ ev01 ▷ q02 ⊗≫ p02)) ▷ x23 ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; simp only [W, E0]; monoidal
      _ = 𝟙 _ ⊗≫ ω ▷ (((x01 ⊗ x01') ⊗ x02) ⊗ x23) ⊗≫
          (Q ◁ (𝟙 ((x01 ⊗ x01') ⊗ x02) ⊗≫ ((x01 ⊗ x01') ⊗ x02) ◁ cQ02 ⊗≫
            (x01 ⊗ x01') ◁ ev02 ▷ q02 ⊗≫
            x01 ◁ (𝟙 x01' ⊗≫ x01' ◁ cv01 ⊗≫ eR01 ▷ x01' ⊗≫ 𝟙 x01') ▷ q02 ⊗≫
            ev01 ▷ q02 ⊗≫ p02)) ▷ x23 ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ ω ▷ (((x01 ⊗ x01') ⊗ x02) ⊗ x23) ⊗≫
          (Q ◁ (𝟙 ((x01 ⊗ x01') ⊗ x02) ⊗≫
            ((x01 ⊗ x01') ◁ (𝟙 x02 ⊗≫ x02 ◁ cQ02 ⊗≫ ev02 ▷ q02 ⊗≫ 𝟙 q02) ≫
            ev01 ▷ q02) ⊗≫ p02)) ▷ x23 ⊗≫ 𝟙 _ := by
          rw [z01]; monoidal
      _ = 𝟙 _ ⊗≫ ω ▷ (((x01 ⊗ x01') ⊗ x02) ⊗ x23) ⊗≫
          (Q ◁ (𝟙 ((x01 ⊗ x01') ⊗ x02) ⊗≫ ev01 ▷ x02 ⊗≫
            (𝟙 x02 ⊗≫ x02 ◁ cQ02 ⊗≫ ev02 ▷ q02 ⊗≫ p02))) ▷ x23 ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (ω ▷ ((x01 ⊗ x01') ⊗ (x02 ⊗ x23)) ≫ Q ◁ (ev01 ▷ (x02 ⊗ x23))) ⊗≫ 𝟙 _ := by
          rw [z02]; monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  calc _ = 𝟙 _ ⊗≫ ((x01 ⊗ x13) ⊗ (x13' ⊗ x01')) ◁ ((q03 ⊗ x03') ◁ R ≫
          eP03 ▷ ((x01 ⊗ x13) ⊗ (x13' ⊗ (x12 ⊗ (x23 ⊗ B'))))) ⊗≫
        ((x01 ⊗ x13) ⊗ x13') ◁ eR01 ▷ (x13 ⊗ x13' ⊗ x12 ⊗ x23 ⊗ B') ⊗≫
        (x01 ⊗ x13) ◁ eR13 ▷ (x13' ⊗ x12 ⊗ x23 ⊗ B') ⊗≫
        x01 ◁ ev13 ▷ (x12 ⊗ x23 ⊗ B') ⊗≫ post := by
        simp only [BookPicture.turnRight, evThree, tetraNeg, NeutralBraiding.uninsert,
          NeutralBraiding.split, pairCell, rightCell, leftCell, fallCell, R, H, cB,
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
    _ = 𝟙 _ ⊗≫ (((x01 ⊗ x13) ⊗ (x13' ⊗ x01')) ◁ (p03 ▷ x03' ≫ ev03) ≫
          (𝟙 _ ⊗≫ x01 ◁ ev13 ▷ x01' ⊗≫ ev01 : (x01 ⊗ x13) ⊗ (x13' ⊗ x01') ⟶ 𝟙_ C) ▷ 𝟙_ C) ▷
            (x02 ⊗ x23) ⊗≫ ω ▷ (x02 ⊗ x23) := by
        rw [hG, z03]; monoidal
    _ = _ := by
        rw [whisker_exchange]
        simp only [pairCell, fallCell, riseCell]
        monoidal

/-- A positive coupon with its left leg turned round, the edge `03` cut. -/
theorem turnLeft_tetra_cut (ev01 : x01 ⊗ x01' ⟶ 𝟙_ C) (cvL01 : 𝟙_ C ⟶ x01' ⊗ x01)
    (cv02 : 𝟙_ C ⟶ x02 ⊗ x02') (eQ02 : x02' ⊗ q02 ⟶ 𝟙_ C) (p02 : q02 ⟶ x02)
    (ev12 : x12 ⊗ x12' ⟶ 𝟙_ C)
    (e03 : x03 ⊗ x03' ⟶ Q) (cP03 : 𝟙_ C ⟶ q03 ⊗ x03') (p03 : q03 ⟶ x03)
    (ev13 : x13 ⊗ x13' ⟶ 𝟙_ C) (cvL13 : 𝟙_ C ⟶ x13' ⊗ x13)
    (z01 : (𝟙 x01 ⊗≫ x01 ◁ cvL01 ⊗≫ ev01 ▷ x01 ⊗≫ 𝟙 x01) = 𝟙 x01)
    (z02 : (𝟙 q02 ⊗≫ cv02 ▷ q02 ⊗≫ x02 ◁ eQ02 ⊗≫ 𝟙 x02) = p02)
    (z13 : (𝟙 x13' ⊗≫ cvL13 ▷ x13' ⊗≫ x13' ◁ ev13 ⊗≫ 𝟙 x13') = 𝟙 x13')
    (h1 : N.mem (𝟙_ C)) {ω : 𝟙_ C ⟶ Q} (hω : cP03 ≫ p03 ▷ x03' ≫ e03 = ω)
    (h : N.mem (triangle x02' x01 x12)) (h' : N.mem ((x12' ⊗ x01') ⊗ q02)) :
    (x01 ⊗ x13) ◁ BookPicture.turnLeft (N.tetra x03' x01 x12 x23 ev13 cv02 h)
        (coevThree cP03 cvL01 cvL13) (evThreeRight eQ02 ev01 ev12) ≫
      pairCell (riseCell ev01 ev13 p03)
        ((α_ x03 x03' (x02 ⊗ x23)).inv ≫ e03 ▷ (x02 ⊗ x23)) =
      pairCell (leftCell (fallCell ev13 (x12 ⊗ x23)) x01 ≫ (α_ x01 x12 x23).inv)
        (rightCell N (riseCell ev01 ev12 p02) h' x23 ≫ (λ_ (x02 ⊗ x23)).inv ≫
          ω ▷ (x02 ⊗ x23)) := by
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
  let L : q03 ⊗ x03' ⟶ Q := p03 ▷ x03' ≫ e03
  have hL : cP03 ≫ L = ω := hω
  calc _ = 𝟙 _ ⊗≫ (x01 ⊗ x13) ◁ cvL13 ▷ (x13' ⊗ (x12 ⊗ (x23 ⊗ B'))) ⊗≫
        (x01 ⊗ x13) ◁ ((x13' ◁ c) ▷ (x13 ⊗ x13') ≫ (x13' ⊗ M) ◁ ev13) ▷
          (x12 ⊗ (x23 ⊗ B')) ⊗≫
        ((x01 ⊗ x13) ⊗ x13') ◁ T ⊗≫
        x01 ◁ ev13 ▷ (x01' ⊗ q03 ⊗ x03' ⊗ x02 ⊗ x23) ⊗≫
        ev01 ▷ (q03 ⊗ x03' ⊗ x02 ⊗ x23) ⊗≫ L ▷ (x02 ⊗ x23) ⊗≫ 𝟙 _ := by
        simp only [BookPicture.turnLeft, coevThree, evThreeRight, tetra, merge,
          NeutralBraiding.insert, pairCell, riseCell, c, M, T, K, eB, L]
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
          (ev01 ▷ (q03 ⊗ x03') ⊗≫ L : (x01 ⊗ x01') ⊗ (q03 ⊗ x03') ⟶ Q) ▷ (x02 ⊗ x23)) ⊗≫
        𝟙 _ := by
        rw [whisker_exchange]; simp only [S, T, M]; monoidal
    _ = 𝟙 _ ⊗≫ x01 ◁ ev13 ▷ (x12 ⊗ (x23 ⊗ B')) ⊗≫
        ((ρ_ x01).inv ≫ x01 ◁ cvL01 ≫ (α_ x01 x01' x01).inv) ▷ (x12 ⊗ (x23 ⊗ B')) ⊗≫
        ((x01 ⊗ x01') ◁ cP03 ≫ ev01 ▷ (q03 ⊗ x03')) ▷ (x01 ⊗ x12 ⊗ x23 ⊗ B') ⊗≫
        L ▷ (x01 ⊗ (x12 ⊗ (x23 ⊗ B'))) ⊗≫ Q ◁ K ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; simp only [c, M]; monoidal
    _ = 𝟙 _ ⊗≫ x01 ◁ ev13 ▷ (x12 ⊗ (x23 ⊗ B')) ⊗≫
        (𝟙 x01 ⊗≫ x01 ◁ cvL01 ⊗≫ ev01 ▷ x01 ⊗≫ 𝟙 x01) ▷ (x12 ⊗ (x23 ⊗ B')) ⊗≫
        ((cP03 ≫ L) ▷ (x01 ⊗ (x12 ⊗ (x23 ⊗ B'))) ≫ Q ◁ K) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ x01 ◁ ev13 ▷ (x12 ⊗ (x23 ⊗ B')) ⊗≫ (𝟙_ C ◁ K ≫ ω ▷ (x02 ⊗ x23)) ⊗≫ 𝟙 _ := by
        rw [z01, hL, whisker_exchange]; monoidal
    _ = _ := by
        rw [hK]
        simp only [pairCell, leftCell, fallCell]
        monoidal

end Open

variable [RightRigidCategory C] [PivotalCategoryB C] (N : NeutralBraiding C)
  (x01 x02 x03 x12 x13 x23 : C) {Q Q' : C}

/-- A cut edge `12` behind an edge and before the rise of `123`. -/
theorem cut_behind_riseEdge (κ : x12 ⟶ Q ⊗ x12) :
    (x01 ◁ cutEdge κ [x23]) ▷ ((triangle (x13ᘁ : C) x12 x23)ᘁ : C) ≫
        behind [x01, Q] (riseEdge x13 x12 x23) =
      ((threeRight x01 x12 x23).hom ⊗ₘ (triangleDualIso (x13ᘁ : C) x12 x23).hom) ≫
        leftCell (𝟙 _ ⊗≫ x12 ◁ leftEv x23 ▷ ((x12ᘁ : C) ⊗ ((x13ᘁ : C)ᘁ : C)) ⊗≫
            (κ ▷ (x12ᘁ : C) ≫ (α_ Q x12 (x12ᘁ : C)).hom ≫ Q ◁ leftEv x12 ≫ (ρ_ Q).hom) ▷
              ((x13ᘁ : C)ᘁ : C) ⊗≫ Q ◁ (pivotalIso x13).inv :
          (x12 ⊗ x23) ⊗ (((x23ᘁ : C) ⊗ (x12ᘁ : C)) ⊗ ((x13ᘁ : C)ᘁ : C)) ⟶ Q ⊗ x13) x01 ≫
        x01 ◁ (Q ◁ (ρ_ x13).inv) := by
  let T' : C := (triangle (x13ᘁ : C) x12 x23)ᘁ
  let ψ := (triangleDualIso (x13ᘁ : C) x12 x23).hom
  let W : path [x23] ⊗ T' ⟶ (x12ᘁ : C) ⊗ ((x13ᘁ : C)ᘁ : C) :=
    ((ρ_ x23).hom ⊗ₘ ψ) ⊗≫ leftEv x23 ▷ ((x12ᘁ : C) ⊗ ((x13ᘁ : C)ᘁ : C)) ⊗≫ 𝟙 _
  change ((x01 ◁ cutEdge κ [x23]) ▷ T' ≫
    leftCell (leftCell (riseEdge x13 x12 x23) Q) x01 :
      (x01 ⊗ path [x12, x23]) ⊗ T' ⟶ x01 ⊗ (Q ⊗ path [x13])) = _
  calc _ = 𝟙 _ ⊗≫ x01 ◁ (κ ▷ (path [x23] ⊗ T') ≫ (Q ⊗ x12) ◁ W) ⊗≫
        x01 ◁ Q ◁ leftEv x12 ▷ ((x13ᘁ : C)ᘁ : C) ⊗≫ x01 ◁ Q ◁ (pivotalIso x13).inv ⊗≫
        x01 ◁ (Q ◁ (ρ_ x13).inv) := by
        simp only [cutEdge, leftCell, riseEdge, riseCell, path, W, T', ψ]; monoidal
    _ = _ := by
        rw [← whisker_exchange]
        simp only [leftCell, threeRight, whiskerLeftIso_hom, path, W, T', ψ]
        monoidal

/-- A cut edge before the fall of a triangle on it. -/
theorem cut_fallEdge {e a b : C} (κ : e ⟶ Q ⊗ e) :
    cutEdge κ [] ▷ triangle (eᘁ : C) a b ≫ behind [Q] (fallEdge e a b) =
      ((ρ_ e).hom ⊗ₘ 𝟙 (triangle (eᘁ : C) a b)) ≫
        ((α_ e (eᘁ : C) (a ⊗ b)).inv ≫
          (κ ▷ (eᘁ : C) ≫ (α_ Q e (eᘁ : C)).hom ≫ Q ◁ leftEv e ≫ (ρ_ Q).hom) ▷ (a ⊗ b)) ≫
        Q ◁ (a ◁ (ρ_ b).inv) := by
  change (cutEdge κ [] ▷ triangle (eᘁ : C) a b ≫ leftCell (fallEdge e a b) Q :
    path [e] ⊗ triangle (eᘁ : C) a b ⟶ Q ⊗ path [a, b]) = _
  simp only [cutEdge, leftCell, fallEdge, fallCell, path, tensorHom_id]
  monoidal

/-- A cut edge `12` passing `01`, before the rise of `012`. -/
theorem cut_before_riseEdge (κ : x12 ⟶ Q ⊗ x12) (mv : x01 ⊗ Q ⟶ Q' ⊗ x01)
    (h' : N.mem ((triangle (x02ᘁ : C) x01 x12)ᘁ : C))
    (hP : N.mem (((x12ᘁ : C) ⊗ (x01ᘁ : C)) ⊗ ((x02ᘁ : C)ᘁ : C))) :
    (x01 ◁ cutEdge κ [x23] ≫ (α_ x01 Q (path [x12, x23])).inv ≫ mv ▷ path [x12, x23] ≫
          (α_ Q' x01 (path [x12, x23])).hom) ▷ ((triangle (x02ᘁ : C) x01 x12)ᘁ : C) ≫
        behind [Q'] (before N (riseEdge x02 x01 x12) h' [x23]) =
      ((threeLeft x01 x12 x23).hom ⊗ₘ (triangleDualIso (x02ᘁ : C) x01 x12).hom) ≫
        (rightCell N (𝟙 _ ⊗≫ (x01 ◁ (κ ▷ (x12ᘁ : C)) ⊗≫ (x01 ⊗ Q) ◁ leftEv x12 ⊗≫ mv :
              x01 ⊗ (x12 ⊗ (x12ᘁ : C)) ⟶ Q' ⊗ x01) ▷ ((x01ᘁ : C) ⊗ ((x02ᘁ : C)ᘁ : C)) ⊗≫
            Q' ◁ leftEv x01 ▷ ((x02ᘁ : C)ᘁ : C) ⊗≫ Q' ◁ (pivotalIso x02).inv :
            (x01 ⊗ x12) ⊗ (((x12ᘁ : C) ⊗ (x01ᘁ : C)) ⊗ ((x02ᘁ : C)ᘁ : C)) ⟶ Q' ⊗ x02) hP x23 ≫
          (α_ Q' x02 x23).hom) ≫
        Q' ◁ (x02 ◁ (ρ_ x23).inv) := by
  let T' : C := (triangle (x02ᘁ : C) x01 x12)ᘁ
  let P' : C := ((x12ᘁ : C) ⊗ (x01ᘁ : C)) ⊗ ((x02ᘁ : C)ᘁ : C)
  let ψ := (triangleDualIso (x02ᘁ : C) x01 x12).hom
  let R := riseCell (leftEv x01) (leftEv x12) (pivotalIso x02).inv
  let m : x01 ⊗ x12 ⟶ Q' ⊗ (x01 ⊗ x12) :=
    x01 ◁ κ ≫ (α_ x01 Q x12).inv ≫ mv ▷ x12 ≫ (α_ Q' x01 x12).hom
  have hm : (m ▷ P' ≫ leftCell R Q' : (x01 ⊗ x12) ⊗ P' ⟶ Q' ⊗ x02) =
      𝟙 _ ⊗≫ (x01 ◁ (κ ▷ (x12ᘁ : C)) ⊗≫ (x01 ⊗ Q) ◁ leftEv x12 ⊗≫ mv :
          x01 ⊗ (x12 ⊗ (x12ᘁ : C)) ⟶ Q' ⊗ x01) ▷ ((x01ᘁ : C) ⊗ ((x02ᘁ : C)ᘁ : C)) ⊗≫
        Q' ◁ leftEv x01 ▷ ((x02ᘁ : C)ᘁ : C) ⊗≫ Q' ◁ (pivotalIso x02).inv := by
    calc _ = 𝟙 _ ⊗≫ (x01 ◁ κ ▷ (x12ᘁ : C) ⊗≫
          (mv ▷ (x12 ⊗ (x12ᘁ : C)) ≫ (Q' ⊗ x01) ◁ leftEv x12) ⊗≫ 𝟙 _ :
            x01 ⊗ (x12 ⊗ (x12ᘁ : C)) ⟶ Q' ⊗ x01) ▷ ((x01ᘁ : C) ⊗ ((x02ᘁ : C)ᘁ : C)) ⊗≫
        Q' ◁ leftEv x01 ▷ ((x02ᘁ : C)ᘁ : C) ⊗≫ Q' ◁ (pivotalIso x02).inv := by
          simp only [m, P', R, leftCell, riseCell]; monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  have hr : (m ▷ x23) ▷ P' ≫ (α_ Q' (x01 ⊗ x12) x23).hom ▷ P' ≫
      leftCell (rightCell N R hP x23) Q' =
      rightCell N (m ▷ P' ≫ leftCell R Q') hP x23 ≫ (α_ Q' x02 x23).hom := by
    calc _ = 𝟙 _ ⊗≫ (m ▷ (x23 ⊗ P') ≫ (Q' ⊗ (x01 ⊗ x12)) ◁ (N.β P' hP x23).inv) ⊗≫
          Q' ◁ R ▷ x23 ⊗≫ 𝟙 _ := by simp only [leftCell, rightCell, P']; monoidal
      _ = _ := by rw [← whisker_exchange]; simp only [leftCell, rightCell, P']; monoidal
  rw [← hm, ← hr, before_riseEdge N x02 x01 x12 x23 h' hP]
  change ((x01 ◁ cutEdge κ [x23] ≫ (α_ x01 Q (path [x12, x23])).inv ≫ mv ▷ path [x12, x23] ≫
      (α_ Q' x01 (path [x12, x23])).hom) ▷ T' ≫
    leftCell (((threeLeft x01 x12 x23).hom ⊗ₘ ψ) ≫ rightCell N R hP x23 ≫ x02 ◁ (ρ_ x23).inv) Q' :
      (x01 ⊗ path [x12, x23]) ⊗ T' ⟶ Q' ⊗ (x02 ⊗ path [x23])) = _
  calc _ = 𝟙 _ ⊗≫ (((threeLeft x01 x12 x23).hom ≫ m ▷ x23 ≫
          (α_ Q' (x01 ⊗ x12) x23).hom) ▷ T' ≫ (Q' ⊗ ((x01 ⊗ x12) ⊗ x23)) ◁ ψ) ⊗≫
        Q' ◁ rightCell N R hP x23 ≫ Q' ◁ (x02 ◁ (ρ_ x23).inv) := by
        simp only [cutEdge, leftCell, threeLeft, threeRight, m, path, Iso.trans_hom,
          Iso.symm_hom, whiskerLeftIso_hom, tensorHom_def]
        monoidal
    _ = _ := by
        rw [← whisker_exchange, tensorHom_def' (threeLeft x01 x12 x23).hom ψ]
        simp only [leftCell, comp_whiskerRight, Category.assoc]
        monoidal

variable (h : N.mem (triangle (x02ᘁ : C) x01 x12))
  (h' : N.mem ((triangle (x02ᘁ : C) x01 x12)ᘁ : C))
  (h1 : N.mem (𝟙_ C)) (hP : N.mem (((x12ᘁ : C) ⊗ (x01ᘁ : C)) ⊗ ((x02ᘁ : C)ᘁ : C)))

/-- **A positive coupon with colours, its right leg turned round and the new edge cut.** -/
theorem cut_turnRight (κ : x12 ⟶ Q ⊗ x12) :
    path [x02, x23] ◁ BookPicture.turnRight
        (N.tetra (x03ᘁ : C) x01 x12 x23 (leftEv x13) (η_ x02 (x02ᘁ : C)) h)
        (η_ (triangle (x13ᘁ : C) x12 x23) ((triangle (x13ᘁ : C) x12 x23)ᘁ : C))
        (ε_ (triangle (x03ᘁ : C) x02 x23) ((triangle (x03ᘁ : C) x02 x23)ᘁ : C)) ≫
      pairCell (before N (fallEdge x02 x01 x12) h [x23] ≫ x01 ◁ cutEdge κ [x23])
        (behind [x01, Q] (riseEdge x13 x12 x23)) =
    pairCell (riseEdge x03 x02 x23) (fallEdge x03 x01 x13) ≫
      x01 ◁ insertFront (cutLoop κ) [x13] := by
  have e := BookPicture.turnRight_comp
    (N.tetra (x03ᘁ : C) x01 x12 x23 (leftEv x13) (η_ x02 (x02ᘁ : C)) h) (𝟙 _) (𝟙 _)
    (triangleDualIso (x13ᘁ : C) x12 x23).inv (triangleDualIso (x03ᘁ : C) x02 x23).hom
    (coevThreeRight (η_ (x13ᘁ : C) ((x13ᘁ : C)ᘁ : C)) (η_ x12 (x12ᘁ : C)) (η_ x23 (x23ᘁ : C)))
    (evThree (ε_ (x03ᘁ : C) ((x03ᘁ : C)ᘁ : C)) (ε_ x02 (x02ᘁ : C)) (ε_ x23 (x23ᘁ : C)))
  simp only [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    Category.comp_id, tensorHom_id, id_tensorHom] at e
  rw [coevaluation_colour, evaluation_colour, e, pairCell_comp_left,
    show pairCell (riseEdge x03 x02 x23) (fallEdge x03 x01 x13) ≫
        x01 ◁ insertFront (cutLoop κ) [x13] = pairCell (riseEdge x03 x02 x23)
          (fallEdge x03 x01 x13 ≫ x01 ◁ insertFront (cutLoop κ) [x13]) by
      simp [pairCell]]
  refine pairCell_transfer
    (turnRight_tetra_cut N (leftEv x02) (ε_ x02 (x02ᘁ : C)) (η_ x02 (x02ᘁ : C))
      (κ ▷ (x12ᘁ : C) ≫ (α_ Q x12 (x12ᘁ : C)).hom ≫ Q ◁ leftEv x12 ≫ (ρ_ Q).hom)
      (η_ x12 (x12ᘁ : C)) (leftEv x23) (ε_ x23 (x23ᘁ : C)) (η_ x23 (x23ᘁ : C)) (leftEv x03)
      (ε_ (x03ᘁ : C) ((x03ᘁ : C)ᘁ : C)) (pivotalIso x03).inv (leftEv x13)
      (η_ (x13ᘁ : C) ((x13ᘁ : C)ᘁ : C)) (pivotalIso x13).inv (dual_snake x02) (dual_snake x23)
      (rise_name_snake x13) (name_leftEv x03) (ω := cutLoop κ) rfl h)
    (x02 ◁ (ρ_ x23).hom) (threeRight x01 x12 x23) (ρ_ x03) (x01 ◁ (Q ◁ (ρ_ x13).inv))
    (Iso.refl _) (triangleDualIso (x13ᘁ : C) x12 x23)
    (triangleDualIso (x03ᘁ : C) x02 x23) (Iso.refl _) ?_
    (by rw [Iso.refl_hom, tensorHom_id]; exact before_fallEdge N x02 x01 x12 x23 h)
    (cut_behind_riseEdge x01 x12 x13 x23 κ) rfl ?_
  · simp only [Iso.refl_hom, Iso.refl_inv, id_tensorHom, tensorHom_id]
  · simp only [Iso.refl_hom, tensorHom_id, fallEdge, fallCell, insertFront, path]
    monoidal

/-- **A negative coupon with colours, its left leg turned round and the new edge cut.** -/
theorem cut_turnLeftNeg (κ : x03 ⟶ Q ⊗ x03) :
    path [x02, x23] ◁ BookPicture.turnLeft
        (N.tetraNeg (x03ᘁ : C) x01 x12 x23 (leftEv x02) (η_ x13 (x13ᘁ : C)) h)
        (@ExactPairing.coevaluation C _ _ ((triangle (x03ᘁ : C) x02 x23)ᘁ : C)
          (triangle (x03ᘁ : C) x02 x23) (leftDualPairing (triangle (x03ᘁ : C) x02 x23)))
        (leftEv (triangle (x13ᘁ : C) x12 x23)) ≫
      pairCell (riseEdge x03 x02 x23 ≫ cutEdge κ []) (behind [Q] (fallEdge x03 x01 x13)) =
    pairCell (before N (fallEdge x02 x01 x12) h [x23])
        (behind [x01] (riseEdge x13 x12 x23)) ≫
      insertFront (cutLoop κ) [x01, x13] := by
  have hω : @ExactPairing.coevaluation C _ _ ((x03ᘁ : C)ᘁ : C) (x03ᘁ : C)
      (leftDualPairing (x03ᘁ : C)) ≫ (pivotalIso x03).inv ▷ (x03ᘁ : C) ≫
        (κ ▷ (x03ᘁ : C) ≫ (α_ Q x03 (x03ᘁ : C)).hom ≫ Q ◁ leftEv x03 ≫ (ρ_ Q).hom) =
      cutLoop κ := by
    rw [PivotalCategoryB.leftDualPairing_rightDual_coevaluation]; simp [cutLoop]
  rw [coevLeft_colour, leftEv_colour, BookPicture.turnLeft_comp, pairCell_comp_left,
    show pairCell (before N (fallEdge x02 x01 x12) h [x23])
          (behind [x01] (riseEdge x13 x12 x23)) ≫ insertFront (cutLoop κ) [x01, x13] =
        pairCell (before N (fallEdge x02 x01 x12) h [x23])
          (behind [x01] (riseEdge x13 x12 x23) ≫ insertFront (cutLoop κ) [x01, x13]) by
      simp [pairCell]]
  refine pairCell_transfer
    (turnLeft_tetraNeg_cut N (leftEv x02)
      (@ExactPairing.coevaluation C _ _ (x02ᘁ : C) x02 (leftDualPairing x02)) (leftEv x12)
      (leftEv x23) (@ExactPairing.coevaluation C _ _ (x23ᘁ : C) x23 (leftDualPairing x23))
      (κ ▷ (x03ᘁ : C) ≫ (α_ Q x03 (x03ᘁ : C)).hom ≫ Q ◁ leftEv x03 ≫ (ρ_ Q).hom)
      (pivotalIso x03).inv
      (@ExactPairing.coevaluation C _ _ ((x03ᘁ : C)ᘁ : C) (x03ᘁ : C) (leftDualPairing (x03ᘁ : C)))
      (η_ x13 (x13ᘁ : C)) (leftEv (x13ᘁ : C)) (pivotalIso x13).inv (leftEv_snake x02)
      (leftEv_snake x23) (coevaluation_name_snake x13) h hω)
    (x02 ◁ (ρ_ x23).hom) (ρ_ x03) (threeRight x01 x12 x23) (Q ◁ (x01 ◁ (ρ_ x13).inv))
    (triangleDualIso (x03ᘁ : C) x02 x23) (Iso.refl _)
    (Iso.refl _) (triangleDualIso (x13ᘁ : C) x12 x23) ?_
    rfl (cut_fallEdge κ)
    (by rw [Iso.refl_hom, tensorHom_id]; exact before_fallEdge N x02 x01 x12 x23 h) ?_
  · simp only [Iso.refl_hom, Iso.refl_inv, id_tensorHom, tensorHom_id]
  · rw [behind_riseEdge]
    calc _ = ((threeRight x01 x12 x23).hom ⊗ₘ (triangleDualIso (x13ᘁ : C) x12 x23).hom) ≫
          leftCell (riseCell (leftEv x12) (leftEv x23) (pivotalIso x13).inv) x01 ⊗≫
          (𝟙_ C ◁ (x01 ◁ (ρ_ x13).inv) ≫ cutLoop κ ▷ (x01 ⊗ path [x13])) := by
          simp only [insertFront, path]; monoidal
      _ = _ := by rw [whisker_exchange]; monoidal

include h1 hP in
/-- **A negative coupon with colours, its right leg turned round and the new edge cut.** -/
theorem cut_turnRightNeg (κ : x12 ⟶ Q ⊗ x12) (mv : x01 ⊗ Q ⟶ Q' ⊗ x01) (ω : 𝟙_ C ⟶ Q')
    (hmv : (ρ_ x01).inv ≫ x01 ◁ cutLoop κ ≫ mv = (λ_ x01).inv ≫ ω ▷ x01) :
    path [x01, x13] ◁ BookPicture.turnRight
        (N.tetraNeg (x03ᘁ : C) x01 x12 x23 (leftEv x02) (η_ x13 (x13ᘁ : C)) h)
        (η_ (triangle (x02ᘁ : C) x01 x12) ((triangle (x02ᘁ : C) x01 x12)ᘁ : C))
        (ε_ (triangle (x03ᘁ : C) x01 x13) ((triangle (x03ᘁ : C) x01 x13)ᘁ : C)) ≫
      pairCell (behind [x01] (fallEdge x13 x12 x23) ≫ x01 ◁ cutEdge κ [x23] ≫
          (α_ x01 Q (path [x12, x23])).inv ≫ mv ▷ path [x12, x23] ≫ (α_ Q' x01 _).hom)
        (behind [Q'] (before N (riseEdge x02 x01 x12) h' [x23])) =
    pairCell (riseEdge x03 x01 x13) (fallEdge x03 x02 x23) ≫
      insertFront ω [x02, x23] := by
  let f12 : x01 ⊗ (x12 ⊗ (x12ᘁ : C)) ⟶ Q' ⊗ x01 :=
    x01 ◁ (κ ▷ (x12ᘁ : C)) ⊗≫ (x01 ⊗ Q) ◁ leftEv x12 ⊗≫ mv
  have hω : (ρ_ x01).inv ≫ x01 ◁ η_ x12 (x12ᘁ : C) ≫ f12 = (λ_ x01).inv ≫ ω ▷ x01 := by
    rw [← hmv]; simp only [f12, cutLoop]; monoidal
  have e := BookPicture.turnRight_comp
    (N.tetraNeg (x03ᘁ : C) x01 x12 x23 (leftEv x02) (η_ x13 (x13ᘁ : C)) h) (𝟙 _) (𝟙 _)
    (triangleDualIso (x02ᘁ : C) x01 x12).inv (triangleDualIso (x03ᘁ : C) x01 x13).hom
    (coevThreeRight (η_ (x02ᘁ : C) ((x02ᘁ : C)ᘁ : C)) (η_ x01 (x01ᘁ : C)) (η_ x12 (x12ᘁ : C)))
    (evThree (ε_ (x03ᘁ : C) ((x03ᘁ : C)ᘁ : C)) (ε_ x01 (x01ᘁ : C)) (ε_ x13 (x13ᘁ : C)))
  simp only [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    Category.comp_id, tensorHom_id, id_tensorHom] at e
  rw [coevaluation_colour, evaluation_colour, e, pairCell_comp_left,
    show pairCell (riseEdge x03 x01 x13) (fallEdge x03 x02 x23) ≫ insertFront ω [x02, x23] =
        pairCell (riseEdge x03 x01 x13) (fallEdge x03 x02 x23 ≫ insertFront ω [x02, x23]) by
      simp [pairCell]]
  refine pairCell_transfer
    (turnRight_tetraNeg_cut N (leftEv x01) (ε_ x01 (x01ᘁ : C)) (η_ x01 (x01ᘁ : C)) (leftEv x02)
      (η_ (x02ᘁ : C) ((x02ᘁ : C)ᘁ : C)) (pivotalIso x02).inv f12 (η_ x12 (x12ᘁ : C))
      (leftEv x03) (ε_ (x03ᘁ : C) ((x03ᘁ : C)ᘁ : C)) (pivotalIso x03).inv (leftEv x13)
      (ε_ x13 (x13ᘁ : C)) (η_ x13 (x13ᘁ : C)) (dual_snake x01) (rise_name_snake x02)
      (dual_snake x13) (name_leftEv x03) h1 hω h hP)
    (x01 ◁ (ρ_ x13).hom) (threeLeft x01 x12 x23) (ρ_ x03) (Q' ◁ (x02 ◁ (ρ_ x23).inv))
    (Iso.refl _) (triangleDualIso (x02ᘁ : C) x01 x12)
    (triangleDualIso (x03ᘁ : C) x01 x13) (Iso.refl _) ?_
    (by rw [Iso.refl_hom, tensorHom_id]; exact behind_fallEdge x01 x13 x12 x23)
    (cut_before_riseEdge N x01 x02 x12 x23 κ mv h' hP) rfl ?_
  · simp only [Iso.refl_hom, Iso.refl_inv, id_tensorHom, tensorHom_id]
  · calc _ = (ρ_ x03).hom ▷ triangle (x03ᘁ : C) x02 x23 ≫ fallCell (leftEv x03) (x02 ⊗ x23) ⊗≫
          (𝟙_ C ◁ (x02 ◁ (ρ_ x23).inv) ≫ ω ▷ (x02 ⊗ path [x23])) := by
          simp only [insertFront, fallEdge, path]; monoidal
      _ = _ := by
          rw [whisker_exchange]; simp only [Iso.refl_hom, tensorHom_id]; monoidal

include h1 hP in
/-- **A positive coupon with colours, its left leg turned round and the new edge cut.** -/
theorem cut_turnLeft (κ : x03 ⟶ Q ⊗ x03) :
    path [x01, x13] ◁ BookPicture.turnLeft
        (N.tetra (x03ᘁ : C) x01 x12 x23 (leftEv x13) (η_ x02 (x02ᘁ : C)) h)
        (@ExactPairing.coevaluation C _ _ ((triangle (x03ᘁ : C) x01 x13)ᘁ : C)
          (triangle (x03ᘁ : C) x01 x13) (leftDualPairing (triangle (x03ᘁ : C) x01 x13)))
        (leftEv (triangle (x02ᘁ : C) x01 x12)) ≫
      pairCell (riseEdge x03 x01 x13 ≫ cutEdge κ []) (behind [Q] (fallEdge x03 x02 x23)) =
    pairCell (behind [x01] (fallEdge x13 x12 x23))
        (before N (riseEdge x02 x01 x12) h' [x23]) ≫
      insertFront (cutLoop κ) [x02, x23] := by
  have hω : @ExactPairing.coevaluation C _ _ ((x03ᘁ : C)ᘁ : C) (x03ᘁ : C)
      (leftDualPairing (x03ᘁ : C)) ≫ (pivotalIso x03).inv ▷ (x03ᘁ : C) ≫
        (κ ▷ (x03ᘁ : C) ≫ (α_ Q x03 (x03ᘁ : C)).hom ≫ Q ◁ leftEv x03 ≫ (ρ_ Q).hom) =
      cutLoop κ := by
    rw [PivotalCategoryB.leftDualPairing_rightDual_coevaluation]; simp [cutLoop]
  rw [coevLeft_colour, leftEv_colour, BookPicture.turnLeft_comp, pairCell_comp_left,
    show pairCell (behind [x01] (fallEdge x13 x12 x23))
          (before N (riseEdge x02 x01 x12) h' [x23]) ≫ insertFront (cutLoop κ) [x02, x23] =
        pairCell (behind [x01] (fallEdge x13 x12 x23))
          (before N (riseEdge x02 x01 x12) h' [x23] ≫ insertFront (cutLoop κ) [x02, x23]) by
      simp [pairCell]]
  refine pairCell_transfer
    (turnLeft_tetra_cut N (leftEv x01)
      (@ExactPairing.coevaluation C _ _ (x01ᘁ : C) x01 (leftDualPairing x01))
      (η_ x02 (x02ᘁ : C)) (leftEv (x02ᘁ : C)) (pivotalIso x02).inv (leftEv x12)
      (κ ▷ (x03ᘁ : C) ≫ (α_ Q x03 (x03ᘁ : C)).hom ≫ Q ◁ leftEv x03 ≫ (ρ_ Q).hom)
      (@ExactPairing.coevaluation C _ _ ((x03ᘁ : C)ᘁ : C) (x03ᘁ : C) (leftDualPairing (x03ᘁ : C)))
      (pivotalIso x03).inv (leftEv x13)
      (@ExactPairing.coevaluation C _ _ (x13ᘁ : C) x13 (leftDualPairing x13))
      (leftEv_snake x01) (coevaluation_name_snake x02) (cvLeft_snake x13) h1 hω h hP)
    (x01 ◁ (ρ_ x13).hom) (ρ_ x03) (threeLeft x01 x12 x23) (Q ◁ (x02 ◁ (ρ_ x23).inv))
    (triangleDualIso (x03ᘁ : C) x01 x13) (Iso.refl _)
    (Iso.refl _) (triangleDualIso (x02ᘁ : C) x01 x12) ?_
    rfl (cut_fallEdge κ)
    (by rw [Iso.refl_hom, tensorHom_id]; exact behind_fallEdge x01 x13 x12 x23) ?_
  · simp only [Iso.refl_hom, Iso.refl_inv, id_tensorHom, tensorHom_id]
  · rw [before_riseEdge N x02 x01 x12 x23 h' hP]
    calc _ = ((threeLeft x01 x12 x23).hom ⊗ₘ (triangleDualIso (x02ᘁ : C) x01 x12).hom) ≫
          rightCell N (riseCell (leftEv x01) (leftEv x12) (pivotalIso x02).inv) hP x23 ⊗≫
          (𝟙_ C ◁ (x02 ◁ (ρ_ x23).inv) ≫ cutLoop κ ▷ (x02 ⊗ path [x23])) := by
          simp only [insertFront, path]; monoidal
      _ = _ := by rw [whisker_exchange]; monoidal

end DefectTQFT.BookCells

end
