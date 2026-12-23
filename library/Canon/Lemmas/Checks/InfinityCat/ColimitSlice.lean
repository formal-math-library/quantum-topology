import Canon.InfinityCat.Colimit
import Canon.Lemmas.Checks.InfinityCat.StronglyInitialSlice

/-!
# Colimit cocones and slices

A cocone under a diagram is a colimit cocone exactly when the projection from the slice under the
cocone to the slice under the diagram is a trivial fibration (Lurie, *Higher topos theory*,
Definitions 1.2.12.3 and 1.2.13.4).

## Main results

* `Checks.ColimitSlice.isColimitCocone_iff`: the equivalence.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory InfinityCat

namespace Checks.ColimitSlice

variable {K C : SSet.{u}}

/-- A cocone is a colimit cocone exactly when the slice under it projects to the slice under the
diagram by a trivial fibration. -/
theorem isColimitCocone_iff (h : K ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌) (hx : ι₁ ≫ h = const x) :
    IsColimitCocone h x ↔ trivialFibrations (sliceUnder.apexMap
      (const (altSlice.coconeVertex h x hx) : Δ[0] ⟶ altSlice (ι₀ ≫ h))) := by
  rw [StronglyInitialSlice.trivialFibrations_apexMap_iff]
  exact ⟨fun ⟨_, h'⟩ ↦ h', fun h' ↦ ⟨hx, h'⟩⟩

end Checks.ColimitSlice
