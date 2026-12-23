/-
Every Reshetikhin–Turaev theory has finite-dimensional spaces.
-/
import Canon.DefectTQFT.Proofs.RT.Existence
import Canon.DefectTQFT.Proofs.RT.Uniqueness.Theory

/-!
# Finiteness of the spaces of a Reshetikhin–Turaev theory

Kept apart from the existence, so that proofs that need only a theory do not carry the proof of
uniqueness.

## Main results

* `DefectTQFT.RT.finite_obj`: every theory has finite-dimensional spaces.
-/

open CategoryTheory MonoidalCategory DGGPR

noncomputable section

universe v

namespace DefectTQFT.RT

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **Every theory has finite-dimensional spaces**, being isomorphic to one that has. -/
theorem finite_obj (hθ : TensorCat.IsModular k θ) {D : k}
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D) (S : DecoratedSurface C) :
    Module.Finite k (Z.obj S) := by
  obtain ⟨Z₀, h₀⟩ := exists_rtTheory hθ hD
  obtain ⟨Φ, -⟩ := exists_monoidalIso hθ hD Z₀ Z
  have := h₀ S
  exact Module.Finite.equiv (Φ S).toLinearEquiv

end DefectTQFT.RT

end
