import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.NeutralBraiding
import Mathlib.Tactic.CategoryTheory.Monoidal.PureCoherence
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The morphism at a tetrahedron

An edge carries an object, a triangle the product of the dual of its long edge with its two short
edges. At a positive tetrahedron the middle edge of the lower triangles is evaluated and that of
the upper triangles coevaluated; the triangle so split off is moved past the last edge by its
half-braiding.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe v u

namespace DefectTQFT.NeutralBraiding

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The pair `e`, `e'` between `X` and `Y` is evaluated away. -/
def merge {e e' : C} (ev : e ⊗ e' ⟶ 𝟙_ C) (X Y : C) : (X ⊗ e) ⊗ (e' ⊗ Y) ⟶ X ⊗ Y :=
  𝟙 _ ⊗≫ X ◁ ev ▷ Y ⊗≫ 𝟙 _

/-- Evaluating a pair away is natural in both neighbours. -/
theorem merge_natural {e e' : C} (ev : e ⊗ e' ⟶ 𝟙_ C) {X X' Y Y' : C} (f : X ⟶ X')
    (g : Y ⟶ Y') : (f ▷ e ⊗ₘ e' ◁ g) ≫ merge ev X' Y' = merge ev X Y ≫ (f ⊗ₘ g) := by
  calc (f ▷ e ⊗ₘ e' ◁ g) ≫ merge ev X' Y'
      = 𝟙 _ ⊗≫ f ▷ (e ⊗ e' ⊗ Y) ⊗≫ X' ◁ ((e ⊗ e') ◁ g ≫ ev ▷ Y') ⊗≫ 𝟙 _ := by
        simp [merge, tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ f ▷ (e ⊗ e' ⊗ Y) ⊗≫ X' ◁ (ev ▷ Y ≫ 𝟙_ C ◁ g) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (f ▷ ((e ⊗ e') ⊗ Y) ≫ X' ◁ (ev ▷ Y)) ⊗≫ X' ◁ g ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ (ev ▷ Y) ≫ f ▷ (𝟙_ C ⊗ Y)) ⊗≫ X' ◁ g ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by simp [merge, tensorHom_def]; monoidal

variable (N : NeutralBraiding C)

/-- A pair `e`, `e'` is coevaluated and `e' ⊗ U` is moved past `Y`. -/
def insert {e e' : C} (cv : 𝟙_ C ⟶ e ⊗ e') (U Y : C) (hU : N.mem (e' ⊗ U)) :
    U ⊗ Y ⟶ (e ⊗ Y) ⊗ (e' ⊗ U) :=
  𝟙 _ ⊗≫ cv ▷ (U ⊗ Y) ⊗≫ e ◁ (N.β (e' ⊗ U) hU Y).hom ⊗≫ 𝟙 _

/-- Inserting a pair is natural in the object that is moved. -/
theorem insert_natural {e e' : C} (cv : 𝟙_ C ⟶ e ⊗ e') {U U' : C} (f : U ⟶ U') (Y : C)
    (hU : N.mem (e' ⊗ U)) (hU' : N.mem (e' ⊗ U')) :
    f ▷ Y ≫ N.insert cv U' Y hU' = N.insert cv U Y hU ≫ (e ⊗ Y) ◁ (e' ◁ f) := by
  calc f ▷ Y ≫ N.insert cv U' Y hU'
      = 𝟙 _ ⊗≫ ((𝟙_ C) ◁ (f ▷ Y) ≫ cv ▷ (U' ⊗ Y)) ⊗≫
          e ◁ (N.β (e' ⊗ U') hU' Y).hom ⊗≫ 𝟙 _ := by simp [insert]; monoidal
    _ = 𝟙 _ ⊗≫ (cv ▷ (U ⊗ Y) ≫ (e ⊗ e') ◁ (f ▷ Y)) ⊗≫
          e ◁ (N.β (e' ⊗ U') hU' Y).hom ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ cv ▷ (U ⊗ Y) ⊗≫
          e ◁ ((e' ◁ f) ▷ Y ≫ (N.β (e' ⊗ U') hU' Y).hom) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ cv ▷ (U ⊗ Y) ⊗≫
          e ◁ ((N.β (e' ⊗ U) hU Y).hom ≫ Y ◁ (e' ◁ f)) ⊗≫ 𝟙 _ := by rw [N.natural_left]
    _ = _ := by simp [insert]; monoidal

/-- A pair evaluated inside the object that is passed commutes with the half-braiding. -/
theorem β_evaluate {e e' : C} (ev : e ⊗ e' ⟶ 𝟙_ C) (P : C) (hP : N.mem P) (Y : C) :
    𝟙 _ ⊗≫ (N.β P hP e).hom ▷ (e' ⊗ Y) ⊗≫ e ◁ (N.β P hP (e' ⊗ Y)).hom ⊗≫
        ev ▷ (Y ⊗ P) ⊗≫ 𝟙 (Y ⊗ P) =
      (𝟙 (P ⊗ e ⊗ e' ⊗ Y) ⊗≫ P ◁ (ev ▷ Y) ⊗≫ (N.β P hP Y).hom ⊗≫ 𝟙 (Y ⊗ P)) := by
  have h : P ◁ (ev ▷ Y ≫ (λ_ Y).hom) ≫ (N.β P hP Y).hom =
      (N.β P hP ((e ⊗ e') ⊗ Y)).hom ≫ (ev ▷ Y ≫ (λ_ Y).hom) ▷ P :=
    N.natural_right P hP _
  have h' : P ◁ (α_ e e' Y).hom ≫ (N.β P hP (e ⊗ e' ⊗ Y)).hom =
      (N.β P hP ((e ⊗ e') ⊗ Y)).hom ≫ (α_ e e' Y).hom ▷ P :=
    N.natural_right P hP _
  calc 𝟙 _ ⊗≫ (N.β P hP e).hom ▷ (e' ⊗ Y) ⊗≫ e ◁ (N.β P hP (e' ⊗ Y)).hom ⊗≫
        ev ▷ (Y ⊗ P) ⊗≫ 𝟙 (Y ⊗ P)
      = 𝟙 _ ⊗≫ (N.β P hP (e ⊗ e' ⊗ Y)).hom ⊗≫ ev ▷ (Y ⊗ P) ⊗≫ 𝟙 _ := by
        rw [N.β_tensor_right P hP e (e' ⊗ Y)]; monoidal
    _ = 𝟙 _ ⊗≫ (P ◁ (α_ e e' Y).hom ≫ (N.β P hP (e ⊗ e' ⊗ Y)).hom) ⊗≫
          ev ▷ (Y ⊗ P) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((N.β P hP ((e ⊗ e') ⊗ Y)).hom ≫ (α_ e e' Y).hom ▷ P) ⊗≫
          ev ▷ (Y ⊗ P) ⊗≫ 𝟙 _ := by rw [h']
    _ = 𝟙 _ ⊗≫ ((N.β P hP ((e ⊗ e') ⊗ Y)).hom ≫ (ev ▷ Y ≫ (λ_ Y).hom) ▷ P) ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ (P ◁ (ev ▷ Y ≫ (λ_ Y).hom) ≫ (N.β P hP Y).hom) ⊗≫ 𝟙 _ := by rw [h]
    _ = _ := by monoidal

/-- The object of a triangle. -/
abbrev triangle (c' a b : C) : C := c' ⊗ (a ⊗ b)

/-- The morphism at a positive tetrahedron `0 < 1 < 2 < 3`: from the triangles `013`, `123` to
`023`, `012`. -/
def tetra {x02 x02' x13 x13' : C} (x03' x01 x12 x23 : C) (ev : x13 ⊗ x13' ⟶ 𝟙_ C)
    (cv : 𝟙_ C ⟶ x02 ⊗ x02') (h : N.mem (triangle x02' x01 x12)) :
    triangle x03' x01 x13 ⊗ triangle x13' x12 x23 ⟶
      triangle x03' x02 x23 ⊗ triangle x02' x01 x12 :=
  𝟙 _ ⊗≫ merge ev (x03' ⊗ x01) (x12 ⊗ x23) ⊗≫
    x03' ◁ N.insert cv (x01 ⊗ x12) x23 h ⊗≫ 𝟙 _

/-- A scalar loop, written out. -/
theorem loop_comp {e e' : C} (cv : 𝟙_ C ⟶ e ⊗ e') (ev : e ⊗ e' ⟶ 𝟙_ C) (X Y : C) :
    (X ◁ cv ▷ Y ⊗≫ X ◁ ev ▷ Y) = X ◁ (cv ≫ ev) ▷ Y := by
  monoidal

end DefectTQFT.NeutralBraiding

end
