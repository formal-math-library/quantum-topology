import Canon.Anyon.MeasurementOnly.ChargeObj
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for the product of charges on a line

The product of no charges is the unit, that of three is bracketed to the right, and in a free
monoid, where the product does not commute, the charges keep their order. The product of a pair is
`a ⊗ b` and that of two rows of points side by side is the product of their products, up to
isomorphism.
-/

namespace Anyon.ChargeObjSanity

universe v u

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The product of no charges is the unit object. -/
theorem chargeObj_zero (x : Fin 0 → C) : chargeObj x = 𝟙_ C := rfl

/-- The product of three charges, from left to right. -/
theorem chargeObj_three (a b c : C) : chargeObj ![a, b, c] = a ⊗ (b ⊗ (c ⊗ 𝟙_ C)) := rfl

/-- In a free monoid the product of two charges keeps their order. -/
theorem discrete_chargeObj_order :
    (chargeObj ![Discrete.mk (FreeMonoid.of true), Discrete.mk (FreeMonoid.of false)]).as =
      FreeMonoid.ofList [true, false] := rfl

/-- The product of a row: the unit for no charge, and in order from left to right otherwise. -/
theorem chargeTensor_values (a b : C) :
    chargeTensor ([] : List C) = 𝟙_ C ∧ chargeTensor [a, b] = a ⊗ (b ⊗ 𝟙_ C) :=
  ⟨rfl, rfl⟩

/-- The product over the points is the product of the row of their charges. -/
theorem chargeObj_eq_chargeTensor (a b : C) : chargeObj ![a, b] = chargeTensor [a, b] := rfl

/-- The product of a pair of charges is their tensor product. -/
theorem chargeObj_pair (a b : C) : Nonempty (chargeObj ![a, b] ≅ a ⊗ b) :=
  ⟨whiskerLeftIso a (ρ_ b)⟩

/-- Bracketing does not matter: the product over two rows of points side by side is the product
of the two products, up to isomorphism. -/
theorem chargeObj_append {m n : ℕ} (x : Fin m → C) (y : Fin n → C) :
    Nonempty (chargeObj (Fin.append x y) ≅ chargeObj x ⊗ chargeObj y) := by
  have h : ∀ l l' : List C,
      Nonempty (chargeTensor (l ++ l') ≅ chargeTensor l ⊗ chargeTensor l') := by
    intro l l'
    induction l with
    | nil => exact ⟨(λ_ _).symm⟩
    | cons a l ih =>
      obtain ⟨e⟩ := ih
      exact ⟨whiskerLeftIso a e ≪≫ (α_ _ _ _).symm⟩
  simp only [chargeObj, List.ofFn_fin_append]
  exact h _ _

end Anyon.ChargeObjSanity
