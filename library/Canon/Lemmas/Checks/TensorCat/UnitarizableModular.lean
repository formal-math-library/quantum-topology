import Canon.Lemmas.Checks.TensorCat.UnitaryBraiding
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.TensorCat.Unitarizable

/-!
# Unitarizable modular categories

A braided category is a unitary modular category up to braided equivalence exactly when the fusion
category beneath is unitarizable and only the multiples of the unit object are transparent: a
braiding of a unitary fusion category is always unitary.

* `Checks.UnitaryBraiding.isUnitarizableModular_iff`
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat

namespace Checks.UnitaryBraiding

variable {X : Type u} [Category.{v} X] [Preadditive X] [Linear ℂ X] [MonoidalCategory X]
  [BraidedCategory X]

/-- **The modular unitarizable categories** are the braided unitarizable fusion categories with
trivial Müger centre; no compatibility of the `*`-structure with the braiding has to be asked. -/
theorem isUnitarizableModular_iff :
    IsUnitarizableModular X ↔ IsUnitarizable X ∧ HasTrivialMugerCenter X := by
  constructor
  · rintro ⟨U, _, _, _, _, _, _, _, hU, hC, h⟩
    refine ⟨⟨U, _, _, _, _, _, _, hC, ?_⟩,
      h.hasTrivialMugerCenter_iff.1 hU.hasTrivialMugerCenter⟩
    obtain ⟨F, _, hF⟩ := h
    exact ⟨F, inferInstance, hF⟩
  · rintro ⟨⟨U, _, _, _, _, _, _, hC, F, _, hF, _⟩, hX⟩
    let b : BraidedCategory U := .ofFullyFaithful F
    let _ : F.Braided :=
      { braided := fun Y Z => by
          simp +instances [b, BraidedCategory.ofFullyFaithful, BraidedCategory.ofFaithful] }
    have h : IsBraidedEquivalent ℂ U X := ⟨F, inferInstance, hF, inferInstance⟩
    exact ⟨U, _, _, _, _, _, _, _, (isUnitaryModular_iff_hasTrivialMugerCenter U).2
      ⟨hC.toIsUnitaryFusion, h.hasTrivialMugerCenter_iff.2 hX⟩, hC, h⟩

end Checks.UnitaryBraiding
