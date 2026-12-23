/-
The type of the closed model surface.
-/
import Canon.Bridge.Proofs.Surface.StandardModel
import Canon.Surface.Basic

/-!
# The closed model surface as the surface of its genus

The closed model surface of genus `g` has type `(g, 0, 0)`, and every surface of this type is
homeomorphic to it.

## Main results

* `Surface.IsOfType.nonempty_homeomorph_closedModel`
* `StableMappingClass.isOfType_closedModel`
-/

noncomputable section

namespace Surface

variable {S : Type*} [TopologicalSpace S]

/-- A surface of type `(g, 0, 0)` is homeomorphic to the model surface of genus `g`. -/
theorem IsOfType.nonempty_homeomorph_closedModel {g : ℕ} (h : IsOfType S g 0 0) :
    Nonempty (S ≃ₜ Canon.HandlebodyProfile.Surface g) := by
  obtain ⟨D, P, -, -, -, hP, ⟨e⟩⟩ := h
  obtain rfl := Finset.card_eq_zero.1 hP
  obtain ⟨d⟩ := nonempty_homeomorph_closedModel_standard g
  exact ⟨(e.trans ((Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ _))).trans d.symm⟩

end Surface

namespace StableMappingClass

/-- The closed model surface has its genus. -/
theorem isOfType_closedModel (g : ℕ) :
    Surface.IsOfType (Canon.HandlebodyProfile.Surface g) g 0 0 := by
  obtain ⟨e⟩ := Surface.nonempty_homeomorph_closedModel_standard g
  exact Surface.isOfType_of_homeomorph_standard e

end StableMappingClass
