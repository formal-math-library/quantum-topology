/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.OneFour

/-!
# Contraction of the inner edge at a tetrahedron

The two lower triangles of a tetrahedron `0 < 1 < 2 < 3` make the quadrilateral with the diagonal
`13`, the two upper ones that with the diagonal `02`. Evaluating a diagonal leaves the product of
the four sides, and the coupon of either sign carries one contraction to the other, up to the
loop of the new diagonal.

* `DefectTQFT.NeutralBraiding.lowerContraction`, `DefectTQFT.NeutralBraiding.upperContraction`:
  the diagonals `13` and `02` evaluated away.
* `DefectTQFT.NeutralBraiding.tetra_upperContraction`,
  `DefectTQFT.NeutralBraiding.tetraNeg_lowerContraction`: the coupons between them.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe w v u

namespace DefectTQFT.NeutralBraiding

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (N : NeutralBraiding C)
  {x02 x02' x13 x13' : C} (x03' x01 x12 x23 : C)

/-- The diagonal `13` evaluated away. -/
def lowerContraction (ev : x13 ⊗ x13' ⟶ 𝟙_ C) :
    triangle x03' x01 x13 ⊗ triangle x13' x12 x23 ⟶ x03' ⊗ ((x01 ⊗ x12) ⊗ x23) :=
  𝟙 _ ⊗≫ merge ev (x03' ⊗ x01) (x12 ⊗ x23) ⊗≫ 𝟙 _

/-- The diagonal `02` evaluated away, the triangle `012` moved back past the side `23`. -/
def upperContraction (ev : x02 ⊗ x02' ⟶ 𝟙_ C) (h : N.mem (triangle x02' x01 x12)) :
    triangle x03' x02 x23 ⊗ triangle x02' x01 x12 ⟶ x03' ⊗ ((x01 ⊗ x12) ⊗ x23) :=
  𝟙 _ ⊗≫ x03' ◁ N.uninsert ev (x01 ⊗ x12) x23 h ⊗≫ 𝟙 _

variable {k : Type w} [Semiring k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- An inserted pair evaluated away again is its loop. -/
theorem insert_uninsert {e e' : C} (cv : 𝟙_ C ⟶ e ⊗ e') (ev : e ⊗ e' ⟶ 𝟙_ C) {d : k}
    (hd : cv ≫ ev = d • 𝟙 (𝟙_ C)) (U Y : C) (h : N.mem (e' ⊗ U)) :
    N.insert cv U Y h ≫ N.uninsert ev U Y h = d • 𝟙 (U ⊗ Y) := by
  calc N.insert cv U Y h ≫ N.uninsert ev U Y h
      = 𝟙 _ ⊗≫ cv ▷ (U ⊗ Y) ⊗≫ e ◁ ((N.β (e' ⊗ U) h Y).hom ≫ (N.β (e' ⊗ U) h Y).inv) ⊗≫
          ev ▷ (U ⊗ Y) ⊗≫ 𝟙 _ := by simp only [insert, uninsert]; monoidal
    _ = 𝟙 _ ⊗≫ (cv ≫ ev) ▷ (U ⊗ Y) ⊗≫ 𝟙 _ := by rw [Iso.hom_inv_id]; monoidal
    _ = _ := by
        rw [hd]
        simp only [monoidalComp, MonoidalLinear.smul_whiskerRight, Linear.comp_smul,
          Linear.smul_comp]
        congr 1
        monoidal

/-- A split pair evaluated away again is its loop. -/
theorem split_merge {e e' : C} (cv : 𝟙_ C ⟶ e ⊗ e') (ev : e ⊗ e' ⟶ 𝟙_ C) {d : k}
    (hd : cv ≫ ev = d • 𝟙 (𝟙_ C)) (X Y : C) : split cv X Y ≫ merge ev X Y = d • 𝟙 (X ⊗ Y) := by
  calc split cv X Y ≫ merge ev X Y = 𝟙 _ ⊗≫ X ◁ (cv ≫ ev) ▷ Y ⊗≫ 𝟙 _ := by
        simp [split, merge]; monoidal
    _ = _ := by
        rw [hd]
        simp only [monoidalComp, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
          Linear.comp_smul, Linear.smul_comp]
        congr 1
        monoidal

/-- **The coupon of a positive tetrahedron between the contractions.** -/
theorem tetra_upperContraction (ev13 : x13 ⊗ x13' ⟶ 𝟙_ C) (cv02 : 𝟙_ C ⟶ x02 ⊗ x02')
    (ev02 : x02 ⊗ x02' ⟶ 𝟙_ C) {d : k} (hd : cv02 ≫ ev02 = d • 𝟙 (𝟙_ C))
    (h : N.mem (triangle x02' x01 x12)) :
    N.tetra x03' x01 x12 x23 ev13 cv02 h ≫ N.upperContraction x03' x01 x12 x23 ev02 h =
      d • lowerContraction x03' x01 x12 x23 ev13 := by
  calc _ = 𝟙 _ ⊗≫ merge ev13 (x03' ⊗ x01) (x12 ⊗ x23) ⊗≫
        x03' ◁ (N.insert cv02 (x01 ⊗ x12) x23 h ≫ N.uninsert ev02 (x01 ⊗ x12) x23 h) ⊗≫
        𝟙 _ := by simp [tetra, upperContraction]; monoidal
    _ = _ := by
        rw [insert_uninsert N cv02 ev02 hd]
        simp only [monoidalComp, lowerContraction, MonoidalLinear.whiskerLeft_smul,
          Linear.comp_smul, Linear.smul_comp]
        congr 1
        monoidal

/-- **The coupon of a negative tetrahedron between the contractions.** -/
theorem tetraNeg_lowerContraction (ev02 : x02 ⊗ x02' ⟶ 𝟙_ C) (cv13 : 𝟙_ C ⟶ x13 ⊗ x13')
    (ev13 : x13 ⊗ x13' ⟶ 𝟙_ C) {d : k} (hd : cv13 ≫ ev13 = d • 𝟙 (𝟙_ C))
    (h : N.mem (triangle x02' x01 x12)) :
    N.tetraNeg x03' x01 x12 x23 ev02 cv13 h ≫ lowerContraction x03' x01 x12 x23 ev13 =
      d • N.upperContraction x03' x01 x12 x23 ev02 h := by
  calc _ = 𝟙 _ ⊗≫ x03' ◁ N.uninsert ev02 (x01 ⊗ x12) x23 h ⊗≫
        (split cv13 (x03' ⊗ x01) (x12 ⊗ x23) ≫ merge ev13 (x03' ⊗ x01) (x12 ⊗ x23)) ⊗≫
        𝟙 _ := by simp [tetraNeg, lowerContraction]; monoidal
    _ = _ := by
        rw [split_merge cv13 ev13 hd]
        simp only [monoidalComp, upperContraction, Linear.comp_smul, Linear.smul_comp]
        congr 1
        monoidal

end DefectTQFT.NeutralBraiding

end
