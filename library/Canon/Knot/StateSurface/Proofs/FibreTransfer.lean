/-
The surface of an adapted exterior contains the link.
-/
import Canon.Knot.AdaptedExterior

/-!
# The link in the surface of an adapted exterior

A surface to which an exterior of a link is adapted contains the link.

## Main results

* `SkeinStructure.Fibre.carrier_subset_of_adapted`
-/

open scoped Manifold
open Metric Set

namespace SkeinStructure.Fibre

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {F E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- The surface of an adapted exterior contains the link. -/
theorem carrier_subset_of_adapted (h : L.IsExteriorAdaptedTo F E) : L.carrier ⊆ F := by
  obtain ⟨ν, -, hcore, -, hray, -⟩ := h
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  rw [← hcore i] at hi
  obtain ⟨⟨z, w⟩, rfl : w = 0, rfl⟩ := hi
  obtain ⟨u, hray⟩ := hray i
  exact (hray z 0 (by simp)).2 (by simp)

end SkeinStructure.Fibre
