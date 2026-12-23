import Canon.CategoryTheory.Monoidal.Fusion.Grading.Sanity

open CategoryTheory MonoidalCategory

namespace CategoryTheory.GradingPointedReadings

/-- In the pointed category `FDRep ℚ (ℤ/2)` not every simple object is `≅ 𝟙`. -/
theorem not_forall_simple_iso_unit_fdRep_zmodTwo :
    ¬ ∀ X : FDRep ℚ (Multiplicative (ZMod 2)), Simple X →
      Nonempty (X ≅ 𝟙_ (FDRep ℚ (Multiplicative (ZMod 2)))) := fun h => by
  obtain ⟨X, hX, he⟩ :=
    GradingSanity.isPointed_fdRep_zmodTwo_and_exists_simple_not_iso_unit.2
  obtain ⟨e⟩ := h X hX
  exact he.false e

/-- In the pointed category `ModuleCat ℚ` not every object has a two-sided tensor inverse. -/
theorem not_forall_invertible_moduleCat_rat :
    ¬ ∀ X : ModuleCat.{0} ℚ, ∃ Y : ModuleCat.{0} ℚ,
      Nonempty (X ⊗ Y ≅ 𝟙_ (ModuleCat.{0} ℚ)) ∧ Nonempty (Y ⊗ X ≅ 𝟙_ (ModuleCat.{0} ℚ)) :=
  fun h => by
    obtain ⟨X, hX⟩ := GradingSanity.isPointed_moduleCat_rat_and_exists_not_invertible.2
    obtain ⟨Y, ⟨e⟩, -⟩ := h X
    exact (hX Y).false e

end CategoryTheory.GradingPointedReadings
