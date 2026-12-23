/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookTriangles
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.Contraction

/-!
# Upright flips

An upright coupon carries the sweep of one pair of increasing triangles of a quadrilateral to
that of the other, times the loop of the diagonal that is left.

## Main results

* `DefectTQFT.BookCells.upright_tetra`, `upright_tetraNeg`: the two upright flips.
-/

open CategoryTheory MonoidalCategory DefectTQFT.NeutralBraiding

noncomputable section

universe w v u

namespace DefectTQFT.BookCells

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (N : NeutralBraiding C)
  {x01 x02 x02' x03 x03' x12 x13 x13' x23 : C}

/-- Sweeping `013` and then `123` evaluates the long edge and the diagonal `13`. -/
theorem pairCell_lower (ev03 : x03 ⊗ x03' ⟶ 𝟙_ C) (ev13 : x13 ⊗ x13' ⟶ 𝟙_ C) :
    pairCell (fallCell ev03 (x01 ⊗ x13))
        (leftCell (fallCell ev13 (x12 ⊗ x23)) x01 ≫ (α_ x01 x12 x23).inv) =
      x03 ◁ lowerContraction x03' x01 x12 x23 ev13 ≫ fallCell ev03 ((x01 ⊗ x12) ⊗ x23) := by
  symm
  calc x03 ◁ lowerContraction x03' x01 x12 x23 ev13 ≫ fallCell ev03 ((x01 ⊗ x12) ⊗ x23)
      = 𝟙 _ ⊗≫ ((x03 ⊗ x03') ◁ (x01 ◁ ev13 ▷ (x12 ⊗ x23)) ≫
          ev03 ▷ (x01 ⊗ 𝟙_ C ⊗ (x12 ⊗ x23))) ⊗≫ 𝟙 _ := by
        simp only [lowerContraction, merge, fallCell]; monoidal
    _ = _ := by
        rw [whisker_exchange]
        simp only [pairCell, leftCell, fallCell]; monoidal

/-- Sweeping `023` and then `012` evaluates the long edge and the diagonal `02`. -/
theorem pairCell_upper (ev03 : x03 ⊗ x03' ⟶ 𝟙_ C) (ev02 : x02 ⊗ x02' ⟶ 𝟙_ C)
    (h : N.mem (triangle x02' x01 x12)) :
    pairCell (fallCell ev03 (x02 ⊗ x23)) (rightCell N (fallCell ev02 (x01 ⊗ x12)) h x23) =
      x03 ◁ N.upperContraction x03' x01 x12 x23 ev02 h ≫
        fallCell ev03 ((x01 ⊗ x12) ⊗ x23) := by
  symm
  let u := N.uninsert ev02 (x01 ⊗ x12) x23 h
  calc x03 ◁ N.upperContraction x03' x01 x12 x23 ev02 h ≫ fallCell ev03 ((x01 ⊗ x12) ⊗ x23)
      = 𝟙 _ ⊗≫ ((x03 ⊗ x03') ◁ u ≫ ev03 ▷ ((x01 ⊗ x12) ⊗ x23)) ⊗≫ 𝟙 _ := by
        simp only [upperContraction, fallCell, u]; monoidal
    _ = _ := by
        rw [whisker_exchange]
        simp only [pairCell, rightCell, fallCell, uninsert, u]; monoidal

variable {k : Type w} [Semiring k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {d : k}

/-- **A positive coupon**, from `013`, `123` to `023`, `012`: times the loop of `02`. -/
theorem upright_tetra (ev03 : x03 ⊗ x03' ⟶ 𝟙_ C) (ev13 : x13 ⊗ x13' ⟶ 𝟙_ C)
    (ev02 : x02 ⊗ x02' ⟶ 𝟙_ C) (cv02 : 𝟙_ C ⟶ x02 ⊗ x02')
    (hd : cv02 ≫ ev02 = d • 𝟙 (𝟙_ C)) (h : N.mem (triangle x02' x01 x12)) :
    x03 ◁ N.tetra x03' x01 x12 x23 ev13 cv02 h ≫
        pairCell (fallCell ev03 (x02 ⊗ x23)) (rightCell N (fallCell ev02 (x01 ⊗ x12)) h x23) =
      d • pairCell (fallCell ev03 (x01 ⊗ x13))
        (leftCell (fallCell ev13 (x12 ⊗ x23)) x01 ≫ (α_ x01 x12 x23).inv) := by
  rw [pairCell_upper, pairCell_lower, ← MonoidalCategory.whiskerLeft_comp_assoc,
    tetra_upperContraction N x03' x01 x12 x23 ev13 cv02 ev02 hd h,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]

/-- **A negative coupon**, from `023`, `012` to `013`, `123`: times the loop of `13`. -/
theorem upright_tetraNeg (ev03 : x03 ⊗ x03' ⟶ 𝟙_ C) (ev13 : x13 ⊗ x13' ⟶ 𝟙_ C)
    (cv13 : 𝟙_ C ⟶ x13 ⊗ x13') (ev02 : x02 ⊗ x02' ⟶ 𝟙_ C)
    (hd : cv13 ≫ ev13 = d • 𝟙 (𝟙_ C)) (h : N.mem (triangle x02' x01 x12)) :
    x03 ◁ N.tetraNeg x03' x01 x12 x23 ev02 cv13 h ≫
        pairCell (fallCell ev03 (x01 ⊗ x13))
          (leftCell (fallCell ev13 (x12 ⊗ x23)) x01 ≫ (α_ x01 x12 x23).inv) =
      d • pairCell (fallCell ev03 (x02 ⊗ x23))
        (rightCell N (fallCell ev02 (x01 ⊗ x12)) h x23) := by
  rw [pairCell_upper, pairCell_lower, ← MonoidalCategory.whiskerLeft_comp_assoc,
    tetraNeg_lowerContraction N x03' x01 x12 x23 ev02 cv13 ev13 hd h,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]

end DefectTQFT.BookCells
