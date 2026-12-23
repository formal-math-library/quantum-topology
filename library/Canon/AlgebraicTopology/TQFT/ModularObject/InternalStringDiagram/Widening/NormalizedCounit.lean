import Canon.AlgebraicTopology.TQFT.ModularObject.InternalStringDiagram
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.Comon_

open CategoryTheory CategoryTheory.MonoidalCategory

namespace NormalizedCounitWidening

/-- The monoid object `(ℕ, (a, b) ↦ a * b, 1)` in `Type`. -/
noncomputable def natMonObj : MonObj (ℕ : Type) :=
  (MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).mon

/-- The diagonal comonoid object `(ℕ, a ↦ (a, a), a ↦ ⋆)` in `Type`. -/
noncomputable def natComonObj : ComonObj (ℕ : Type) :=
  ((cartesianComon (Type)).obj ℕ).comon

attribute [local instance] natMonObj natComonObj

/-- The counit of the diagonal comonoid on `ℕ` in `Type` is normalized for the multiplicative
monoid structure: `λ ∘ u = 𝟙` on the unit `PUnit`. The reason is degenerate in one respect: in a
cartesian monoidal category the unit is terminal, so every monoid-and-comonoid object there is
normalized; the object `ℕ` and its two structures are not degenerate. -/
theorem isNormalizedCounit_nat : IsNormalizedCounit (ℕ : Type) :=
  CartesianMonoidalCategory.toUnit_unique _ _

/-- The first Frobenius equation `(Δ ⊗ 1) ≫ α ≫ (1 ⊗ m) = m ≫ Δ` fails for `ℕ` with the
multiplicative monoid and the diagonal comonoid in `Type`: at `(1, 0)` the left side gives
`(1, 0)`, the right side `(0, 0)`. -/
theorem not_frobenius_left_nat :
    ¬ ((ComonObj.comul (X := (ℕ : Type)) ▷ (ℕ : Type)) ≫ (α_ (ℕ : Type) ℕ ℕ).hom ≫
        ((ℕ : Type) ◁ MonObj.mul (X := (ℕ : Type))) =
      MonObj.mul (X := (ℕ : Type)) ≫ ComonObj.comul (X := (ℕ : Type))) := by
  intro h
  have h1 := ConcreteCategory.congr_hom (CC := fun X ↦ X) h (((1 : ℕ), (0 : ℕ)) : ℕ × ℕ)
  have h2 : ((1 : ℕ), (0 : ℕ)) = ((0 : ℕ), (0 : ℕ)) := h1
  exact one_ne_zero (congrArg Prod.fst h2)

/-- The second Frobenius equation `(1 ⊗ Δ) ≫ α⁻¹ ≫ (m ⊗ 1) = m ≫ Δ` fails for `ℕ` with the
multiplicative monoid and the diagonal comonoid in `Type`: at `(0, 1)` the left side gives
`(0, 1)`, the right side `(0, 0)`. -/
theorem not_frobenius_right_nat :
    ¬ (((ℕ : Type) ◁ ComonObj.comul (X := (ℕ : Type))) ≫ (α_ (ℕ : Type) ℕ ℕ).inv ≫
        (MonObj.mul (X := (ℕ : Type)) ▷ (ℕ : Type)) =
      MonObj.mul (X := (ℕ : Type)) ≫ ComonObj.comul (X := (ℕ : Type))) := by
  intro h
  have h1 := ConcreteCategory.congr_hom (CC := fun X ↦ X) h (((0 : ℕ), (1 : ℕ)) : ℕ × ℕ)
  have h2 : ((0 : ℕ), (1 : ℕ)) = ((0 : ℕ), (0 : ℕ)) := h1
  exact one_ne_zero (congrArg Prod.snd h2)

/-- The witness of the width, whole: `ℕ` in `Type` with the multiplicative monoid and the
diagonal comonoid has a normalized counit in the library's sense, yet is no Frobenius object:
neither Frobenius equation holds. -/
theorem isNormalizedCounit_nat_not_frobenius :
    IsNormalizedCounit (ℕ : Type) ∧
      ¬ ((ComonObj.comul (X := (ℕ : Type)) ▷ (ℕ : Type)) ≫ (α_ (ℕ : Type) ℕ ℕ).hom ≫
          ((ℕ : Type) ◁ MonObj.mul (X := (ℕ : Type))) =
        MonObj.mul (X := (ℕ : Type)) ≫ ComonObj.comul (X := (ℕ : Type))) ∧
      ¬ (((ℕ : Type) ◁ ComonObj.comul (X := (ℕ : Type))) ≫ (α_ (ℕ : Type) ℕ ℕ).inv ≫
          (MonObj.mul (X := (ℕ : Type)) ▷ (ℕ : Type)) =
        MonObj.mul (X := (ℕ : Type)) ≫ ComonObj.comul (X := (ℕ : Type))) :=
  ⟨isNormalizedCounit_nat, not_frobenius_left_nat, not_frobenius_right_nat⟩

/-- The one-element monoid object `Fin 1` in `Type`. -/
noncomputable def finOneMonObj : MonObj (Fin 1 : Type) :=
  (MonTypeEquivalenceMon.inverse.obj (MonCat.of (Fin 1))).mon

/-- The diagonal comonoid object on `Fin 1` in `Type`. -/
noncomputable def finOneComonObj : ComonObj (Fin 1 : Type) :=
  ((cartesianComon (Type)).obj (Fin 1)).comon

attribute [local instance] finOneMonObj finOneComonObj

/-- The printed case given back (a degenerate instance): the one-element object `Fin 1` in
`Type`, with its monoid and diagonal comonoid structures, is a Frobenius object (both Frobenius
equations hold), and its counit is normalized. -/
theorem frobenius_finOne :
    ((ComonObj.comul (X := (Fin 1 : Type)) ▷ (Fin 1 : Type)) ≫ (α_ (Fin 1 : Type) _ _).hom ≫
        ((Fin 1 : Type) ◁ MonObj.mul (X := (Fin 1 : Type))) =
      MonObj.mul (X := (Fin 1 : Type)) ≫ ComonObj.comul (X := (Fin 1 : Type))) ∧
    (((Fin 1 : Type) ◁ ComonObj.comul (X := (Fin 1 : Type))) ≫ (α_ (Fin 1 : Type) _ _).inv ≫
        (MonObj.mul (X := (Fin 1 : Type)) ▷ (Fin 1 : Type)) =
      MonObj.mul (X := (Fin 1 : Type)) ≫ ComonObj.comul (X := (Fin 1 : Type))) ∧
    IsNormalizedCounit (Fin 1 : Type) := by
  refine ⟨?_, ?_, CartesianMonoidalCategory.toUnit_unique _ _⟩
  · ext x <;> exact congrArg Fin.val (Subsingleton.elim _ _)
  · ext x <;> exact congrArg Fin.val (Subsingleton.elim _ _)

end NormalizedCounitWidening
