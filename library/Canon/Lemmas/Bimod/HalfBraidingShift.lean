/-
Bimodules shifted by objects with a half-braiding.
-/
import Canon.Lemmas.DrinfeldCenter.Dual
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Bimodules shifted by objects with a half-braiding

For algebras `R`, `S` of a monoidal category, an `R`-`S`-bimodule `M` and an object `U` with a
half-braiding, the algebra `R` acts on `U ⊗ M` after it has been moved past `U` by the inverse
of the half-braiding (`Bimod.shiftLeft`); dually `S` acts on `M ⊗ V` after it has been moved
past `V` (`Bimod.shiftRight`).  In a braided category, with the half-braidings given by the
braiding or by its inverse, the shifts of the regular bimodule are the bimodules induced from
objects of the category (α-induction).

* `CategoryTheory.HalfBraiding.β_unit_inv`: the inverse of a half-braiding at the unit object.
* `Bimod.shiftLeft U M`, `Bimod.shiftRight M V`: the shifted bimodules.
* `Bimod.shift U V M`: the bimodule `U ⊗ (M ⊗ V)` shifted on both sides.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj

namespace CategoryTheory.HalfBraiding

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

/-- The inverse of a half-braiding at the unit object. -/
theorem β_unit_inv (h : HalfBraiding X) : (h.β (𝟙_ C)).inv = (λ_ X).hom ≫ (ρ_ X).inv := by
  apply Iso.inv_ext
  rw [h.β_tensorUnit_hom_eq]
  simp

/-- Naturality of the inverse of a half-braiding. -/
@[reassoc]
theorem naturality_inv (h : HalfBraiding X) {Y Z : C} (f : Y ⟶ Z) :
    (f ▷ X) ≫ (h.β Z).inv = (h.β Y).inv ≫ (X ◁ f) := by
  rw [Iso.comp_inv_eq, Category.assoc, h.naturality, Iso.inv_hom_id_assoc]

end CategoryTheory.HalfBraiding

namespace Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {R S : Mon C}

/-- The bimodule `U ⊗ M`: the left algebra is moved past `U` by the inverse of the
half-braiding and then acts on `M`; the right algebra acts on `M`. -/
def shiftLeft (U : Center C) (M : Bimod R S) : Bimod R S where
  X := U.1 ⊗ M.X
  actLeft := (α_ R.X U.1 M.X).inv ≫ (U.2.β R.X).inv ▷ M.X ≫ (α_ U.1 R.X M.X).hom ≫
    U.1 ◁ M.actLeft
  actRight := (α_ U.1 M.X S.X).hom ≫ U.1 ◁ M.actRight
  one_actLeft := by
    calc η[R.X] ▷ (U.1 ⊗ M.X) ≫ (α_ R.X U.1 M.X).inv ≫ (U.2.β R.X).inv ▷ M.X ≫
          (α_ U.1 R.X M.X).hom ≫ U.1 ◁ M.actLeft
        = 𝟙 _ ⊗≫ (η[R.X] ▷ U.1 ≫ (U.2.β R.X).inv) ▷ M.X ⊗≫ U.1 ◁ M.actLeft := by monoidal
      _ = 𝟙 _ ⊗≫ ((U.2.β (𝟙_ C)).inv ≫ U.1 ◁ η[R.X]) ▷ M.X ⊗≫ U.1 ◁ M.actLeft := by
        rw [U.2.naturality_inv]
      _ = 𝟙 _ ⊗≫ U.1 ◁ (η[R.X] ▷ M.X ≫ M.actLeft) := by
        rw [U.2.β_unit_inv]; monoidal
      _ = 𝟙 _ ⊗≫ U.1 ◁ (λ_ M.X).hom := by rw [M.one_actLeft]
      _ = (λ_ (U.1 ⊗ M.X)).hom := by monoidal
  left_assoc := by
    calc μ[R.X] ▷ (U.1 ⊗ M.X) ≫ (α_ R.X U.1 M.X).inv ≫ (U.2.β R.X).inv ▷ M.X ≫
          (α_ U.1 R.X M.X).hom ≫ U.1 ◁ M.actLeft
        = 𝟙 _ ⊗≫ (μ[R.X] ▷ U.1 ≫ (U.2.β R.X).inv) ▷ M.X ⊗≫ U.1 ◁ M.actLeft := by monoidal
      _ = 𝟙 _ ⊗≫ ((U.2.β (R.X ⊗ R.X)).inv ≫ U.1 ◁ μ[R.X]) ▷ M.X ⊗≫ U.1 ◁ M.actLeft := by
        rw [U.2.naturality_inv]
      _ = 𝟙 _ ⊗≫ R.X ◁ (U.2.β R.X).inv ▷ M.X ⊗≫ (U.2.β R.X).inv ▷ (R.X ⊗ M.X) ⊗≫
          U.1 ◁ (μ[R.X] ▷ M.X ≫ M.actLeft) := by
        rw [U.2.monoidal_inv]; monoidal
      _ = 𝟙 _ ⊗≫ R.X ◁ (U.2.β R.X).inv ▷ M.X ⊗≫ ((U.2.β R.X).inv ▷ (R.X ⊗ M.X) ≫
          (U.1 ⊗ R.X) ◁ M.actLeft) ⊗≫ U.1 ◁ M.actLeft := by
        rw [M.left_assoc]; monoidal
      _ = 𝟙 _ ⊗≫ R.X ◁ (U.2.β R.X).inv ▷ M.X ⊗≫ ((R.X ⊗ U.1) ◁ M.actLeft ≫
          (U.2.β R.X).inv ▷ M.X) ⊗≫ U.1 ◁ M.actLeft := by
        rw [whisker_exchange]
      _ = _ := by monoidal
  actRight_one := by
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp, M.actRight_one]
    monoidal
  right_assoc := by
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp, M.right_assoc]
    monoidal
  middle_assoc := by
    calc ((α_ R.X U.1 M.X).inv ≫ (U.2.β R.X).inv ▷ M.X ≫ (α_ U.1 R.X M.X).hom ≫
          U.1 ◁ M.actLeft) ▷ S.X ≫ (α_ U.1 M.X S.X).hom ≫ U.1 ◁ M.actRight
        = 𝟙 _ ⊗≫ (U.2.β R.X).inv ▷ (M.X ⊗ S.X) ⊗≫
            U.1 ◁ (M.actLeft ▷ S.X ≫ M.actRight) := by monoidal
      _ = 𝟙 _ ⊗≫ ((U.2.β R.X).inv ▷ (M.X ⊗ S.X) ≫ (U.1 ⊗ R.X) ◁ M.actRight) ⊗≫
            U.1 ◁ M.actLeft := by
        rw [M.middle_assoc]; monoidal
      _ = 𝟙 _ ⊗≫ ((R.X ⊗ U.1) ◁ M.actRight ≫ (U.2.β R.X).inv ▷ M.X) ⊗≫
            U.1 ◁ M.actLeft := by
        rw [whisker_exchange]
      _ = _ := by monoidal

/-- The bimodule `M ⊗ V`: the right algebra is moved past `V` by the half-braiding and then
acts on `M`; the left algebra acts on `M`. -/
def shiftRight (M : Bimod R S) (V : Center C) : Bimod R S where
  X := M.X ⊗ V.1
  actLeft := (α_ R.X M.X V.1).inv ≫ M.actLeft ▷ V.1
  actRight := (α_ M.X V.1 S.X).hom ≫ M.X ◁ (V.2.β S.X).hom ≫ (α_ M.X S.X V.1).inv ≫
    M.actRight ▷ V.1
  one_actLeft := by
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, M.one_actLeft]
    monoidal
  left_assoc := by
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, M.left_assoc]
    monoidal
  actRight_one := by
    calc (M.X ⊗ V.1) ◁ η[S.X] ≫ (α_ M.X V.1 S.X).hom ≫ M.X ◁ (V.2.β S.X).hom ≫
          (α_ M.X S.X V.1).inv ≫ M.actRight ▷ V.1
        = 𝟙 _ ⊗≫ M.X ◁ (V.1 ◁ η[S.X] ≫ (V.2.β S.X).hom) ⊗≫ M.actRight ▷ V.1 := by monoidal
      _ = 𝟙 _ ⊗≫ M.X ◁ ((V.2.β (𝟙_ C)).hom ≫ η[S.X] ▷ V.1) ⊗≫ M.actRight ▷ V.1 := by
        rw [V.2.naturality]
      _ = 𝟙 _ ⊗≫ (M.X ◁ η[S.X] ≫ M.actRight) ▷ V.1 := by
        rw [V.2.β_tensorUnit_hom_eq]; monoidal
      _ = 𝟙 _ ⊗≫ (ρ_ M.X).hom ▷ V.1 := by rw [M.actRight_one]
      _ = (ρ_ (M.X ⊗ V.1)).hom := by monoidal
  right_assoc := by
    calc (M.X ⊗ V.1) ◁ μ[S.X] ≫ (α_ M.X V.1 S.X).hom ≫ M.X ◁ (V.2.β S.X).hom ≫
          (α_ M.X S.X V.1).inv ≫ M.actRight ▷ V.1
        = 𝟙 _ ⊗≫ M.X ◁ (V.1 ◁ μ[S.X] ≫ (V.2.β S.X).hom) ⊗≫ M.actRight ▷ V.1 := by monoidal
      _ = 𝟙 _ ⊗≫ M.X ◁ ((V.2.β (S.X ⊗ S.X)).hom ≫ μ[S.X] ▷ V.1) ⊗≫ M.actRight ▷ V.1 := by
        rw [V.2.naturality]
      _ = 𝟙 _ ⊗≫ M.X ◁ (V.2.β S.X).hom ▷ S.X ⊗≫ (M.X ⊗ S.X) ◁ (V.2.β S.X).hom ⊗≫
          (M.X ◁ μ[S.X] ≫ M.actRight) ▷ V.1 := by
        rw [V.2.monoidal]; monoidal
      _ = 𝟙 _ ⊗≫ M.X ◁ (V.2.β S.X).hom ▷ S.X ⊗≫ ((M.X ⊗ S.X) ◁ (V.2.β S.X).hom ≫
          M.actRight ▷ (S.X ⊗ V.1)) ⊗≫ M.actRight ▷ V.1 := by
        rw [M.right_assoc]; monoidal
      _ = 𝟙 _ ⊗≫ M.X ◁ (V.2.β S.X).hom ▷ S.X ⊗≫ (M.actRight ▷ (V.1 ⊗ S.X) ≫
          M.X ◁ (V.2.β S.X).hom) ⊗≫ M.actRight ▷ V.1 := by
        rw [whisker_exchange]
      _ = _ := by monoidal
  middle_assoc := by
    calc ((α_ R.X M.X V.1).inv ≫ M.actLeft ▷ V.1) ▷ S.X ≫ (α_ M.X V.1 S.X).hom ≫
          M.X ◁ (V.2.β S.X).hom ≫ (α_ M.X S.X V.1).inv ≫ M.actRight ▷ V.1
        = 𝟙 _ ⊗≫ (M.actLeft ▷ (V.1 ⊗ S.X) ≫ M.X ◁ (V.2.β S.X).hom) ⊗≫
            M.actRight ▷ V.1 := by monoidal
      _ = 𝟙 _ ⊗≫ ((R.X ⊗ M.X) ◁ (V.2.β S.X).hom ≫ M.actLeft ▷ (S.X ⊗ V.1)) ⊗≫
            M.actRight ▷ V.1 := by
        rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ (R.X ⊗ M.X) ◁ (V.2.β S.X).hom ⊗≫ (M.actLeft ▷ S.X ≫ M.actRight) ▷ V.1 := by
        monoidal
      _ = 𝟙 _ ⊗≫ (R.X ⊗ M.X) ◁ (V.2.β S.X).hom ⊗≫ ((α_ R.X M.X S.X).hom ≫
            R.X ◁ M.actRight ≫ M.actLeft) ▷ V.1 := by
        rw [M.middle_assoc]
      _ = _ := by monoidal

/-- The bimodule `U ⊗ (M ⊗ V)`, shifted on both sides. -/
def shift (U V : Center C) (M : Bimod R S) : Bimod R S := shiftLeft U (shiftRight M V)

end Bimod
