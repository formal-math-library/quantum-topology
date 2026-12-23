import Canon.Lemmas.CategoryTheory.KrullSchmidt.LocalEnd
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Retracts of direct sums of objects with local endomorphism rings

In a preadditive category, a split monomorphism from a nonzero object to an object with local
endomorphism ring is an isomorphism. Hence an object with local endomorphism ring that is a
retract of a finite direct sum of objects with local endomorphism rings is isomorphic to one of
the summands (the exchange step of the Krull–Schmidt theorem, for retracts).

## Main results

* `CategoryTheory.isIso_of_comp_eq_id_of_isLocalRing_end`: a split monomorphism `a : X ⟶ Y`
  with `End X` nontrivial and `End Y` local is an isomorphism.
* `CategoryTheory.exists_iso_of_retract_biproduct_of_isLocalRing`: the statement on retracts.
-/

universe v u

namespace CategoryTheory

open Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A split monomorphism from an object with nonzero identity to an object with local
endomorphism ring is an isomorphism. -/
theorem isIso_of_comp_eq_id_of_isLocalRing_end {X Y : C} [Nontrivial (End X)]
    [IsLocalRing (End Y)] (a : X ⟶ Y) (r : Y ⟶ X) (h : a ≫ r = 𝟙 X) : IsIso a := by
  rcases eq_zero_or_eq_id_of_isLocalRing (r ≫ a)
    (by rw [Category.assoc, reassoc_of% h]) with h0 | h1
  · exfalso
    have : (1 : End X) = 0 := by
      calc 𝟙 X = (a ≫ r) ≫ a ≫ r := by rw [h, Category.id_comp]
        _ = a ≫ (r ≫ a) ≫ r := by simp only [Category.assoc]
        _ = 0 := by rw [h0, zero_comp, comp_zero]
    exact one_ne_zero this
  · exact ⟨r, h, h1⟩

/-- An object with local endomorphism ring that is a retract of a finite direct sum of objects
with local endomorphism rings is isomorphic to one of the summands. -/
theorem exists_iso_of_retract_biproduct_of_isLocalRing [HasFiniteBiproducts C] {n : ℕ}
    (S : Fin n → C) (hS : ∀ i, IsLocalRing (End (S i))) {X : C} (hX : IsLocalRing (End X))
    (i : X ⟶ ⨁ S) (p : (⨁ S) ⟶ X) (h : i ≫ p = 𝟙 X) : ∃ j, Nonempty (X ≅ S j) := by
  have hsum : ∑ j, (i ≫ biproduct.π S j) ≫ biproduct.ι S j ≫ p = 𝟙 X := by
    have h1 : i ≫ 𝟙 (⨁ S) ≫ p = 𝟙 X := by rw [Category.id_comp, h]
    rw [← biproduct.total, Preadditive.sum_comp, Preadditive.comp_sum] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun j _ => by simp only [Category.assoc]
  have hiso : IsIso (∑ j, (i ≫ biproduct.π S j) ≫ biproduct.ι S j ≫ p) := by
    rw [hsum]
    infer_instance
  obtain ⟨j, -, hj⟩ := exists_isIso_of_isIso_sum_of_isLocalRing hX Finset.univ _ hiso
  have := hS j
  have : IsIso (i ≫ biproduct.π S j) :=
    isIso_of_comp_eq_id_of_isLocalRing_end _
      ((biproduct.ι S j ≫ p) ≫ inv ((i ≫ biproduct.π S j) ≫ biproduct.ι S j ≫ p))
      (by rw [← Category.assoc, IsIso.hom_inv_id])
  exact ⟨j, ⟨asIso (i ≫ biproduct.π S j)⟩⟩

end CategoryTheory
