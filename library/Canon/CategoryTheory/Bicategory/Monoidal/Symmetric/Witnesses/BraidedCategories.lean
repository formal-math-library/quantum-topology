import Canon.QT.Witnesses.CategoryTheory.Bicategory.Monoidal.Symmetric

/-!
# Braided monoidal categories as monoidal bicategories without 2-cells

A monoidal category `C` is a monoidal bicategory whose only 2-cells are identities. This file shows
that braidings with hexagonators and syllepses of that bicategory are the braided and the symmetric
structures of `C` in Mathlib.

* `Supplements.SymmetricBicategory.braidedCategory`: a braiding with hexagonators is a braided
  monoidal category.
* `Supplements.SymmetricBicategory.nonempty_braided_iff`, `nonempty_sylleptic_iff`,
  `nonempty_symmetric_iff`: the three kinds of structures on the bicategory exist exactly if `C` has
  a braided structure or a symmetric structure.
-/

namespace Supplements.SymmetricBicategory

universe v u

open CategoryTheory MonoidalCategory Bicategory
open QT.Witnesses.CategoryTheory.Bicategory.Monoidal.Symmetric
open scoped CategoryTheory.Prod

variable {C : Type u} [Category.{v} C]

/-- A 2-cell between morphisms of `C` is an equation. -/
theorem as_eq {X Y : LocallyDiscrete C} {f g : X ⟶ Y} (η : f ⟶ g) : f.as = g.as :=
  congrArg Discrete.as (LocallyDiscrete.eq_of_hom η)

variable [MonoidalCategory C]

/-- A braiding with hexagonators of the monoidal bicategory `C` is a braided structure of the
monoidal category `C`. -/
abbrev braidedCategory {β : Braiding (ldS C)} (H : Hexagonators β) : BraidedCategory C where
  braiding X Y :=
    { hom := (β.bApp ⟨X⟩ ⟨Y⟩).as
      inv := (β.bInvApp ⟨X⟩ ⟨Y⟩).as
      hom_inv_id := (as_eq (β.bAdjunction ⟨X⟩ ⟨Y⟩).unit).symm
      inv_hom_id := as_eq (β.bCounitIso ⟨X⟩ ⟨Y⟩).hom }
  braiding_naturality_right X {Y Z} f := by
    have h := as_eq
      (β.bNat (𝟙 (⟨X⟩ : LocallyDiscrete C)) (⟨f⟩ : (⟨Y⟩ : LocallyDiscrete C) ⟶ ⟨Z⟩)).hom
    rw [← id_tensorHom, ← tensorHom_id]
    exact h
  braiding_naturality_left {X Y} f Z := by
    have h := as_eq
      (β.bNat (⟨f⟩ : (⟨X⟩ : LocallyDiscrete C) ⟶ ⟨Y⟩) (𝟙 (⟨Z⟩ : LocallyDiscrete C))).hom
    rw [← id_tensorHom, ← tensorHom_id]
    exact h
  hexagon_forward X Y Z := by
    rw [← id_tensorHom, ← tensorHom_id]
    exact as_eq (H.hexR ⟨X⟩ ⟨Y⟩ ⟨Z⟩).hom
  hexagon_reverse X Y Z := by
    rw [← id_tensorHom, ← tensorHom_id]
    exact as_eq (H.hexS ⟨X⟩ ⟨Y⟩ ⟨Z⟩).hom

/-- With a syllepsis the braided structure is symmetric. -/
abbrev symmetricCategory {β : Braiding (ldS C)} (H : Hexagonators β) (σ : Syllepsis β) :
    SymmetricCategory C where
  toBraidedCategory := braidedCategory H
  symmetry X Y := as_eq (σ.fullTwistIso ⟨X⟩ ⟨Y⟩).hom

variable (C)

/-- The monoidal bicategory `C` has a braided structure exactly if the monoidal category `C` has
one. -/
theorem nonempty_braided_iff :
    Nonempty (BraidedMonoidalBicategory (ldS C) (ldπ C) (ldπ_associahedron C) (ldU C) (ldν C)) ↔
      Nonempty (BraidedCategory C) :=
  ⟨fun ⟨B⟩ => ⟨braidedCategory B.hexagonators⟩, fun ⟨_⟩ => ⟨ldBraided C⟩⟩

/-- The monoidal bicategory `C` has a sylleptic structure exactly if the monoidal category `C` has a
symmetric one. -/
theorem nonempty_sylleptic_iff :
    Nonempty (SyllepticMonoidalBicategory (ldS C) (ldπ C) (ldπ_associahedron C) (ldU C) (ldν C)) ↔
      Nonempty (SymmetricCategory C) :=
  ⟨fun ⟨B⟩ => ⟨symmetricCategory B.hexagonators B.syllepsis⟩, fun ⟨_⟩ => ⟨ldSylleptic C⟩⟩

/-- The monoidal bicategory `C` has a symmetric structure exactly if the monoidal category `C` has
one. -/
theorem nonempty_symmetric_iff :
    Nonempty (SymmetricMonoidalBicategory (ldS C) (ldπ C) (ldπ_associahedron C) (ldU C) (ldν C)) ↔
      Nonempty (SymmetricCategory C) :=
  ⟨fun ⟨B⟩ => ⟨symmetricCategory B.hexagonators B.syllepsis⟩, fun ⟨_⟩ => ⟨ldSymmetric C⟩⟩

end Supplements.SymmetricBicategory
