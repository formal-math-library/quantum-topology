/-
The boundary points of the model disks: the plane, the half-planes and the quadrant.
-/
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Canon.Lemmas.FactorizationHomology.ModelDisk
import Canon.Lemmas.FactorizationHomology.Orthant

/-!
# Boundary points of the orthants of the plane

The boundary points of the copy in a universe of an orthant of the plane, a manifold with
corners with one chart, are the points at which one of the coordinates that are constrained to
be nonnegative vanishes: the plane has none, and the origin is one as soon as a coordinate is
constrained.
-/

universe u

open Set

namespace FactorizationHomology

namespace ModelDisk

variable {σ : Finset (Fin 2)}

/-- The boundary points of an orthant of the plane are the points at which one of the
coordinates in `σ` vanishes. -/
theorem isBoundaryPoint_orthant_iff (p : ModelDisk.{u} (Orthant σ)) :
    (orthantCorners σ).IsBoundaryPoint p ↔ ∃ i ∈ σ, (down p).val i = 0 := by
  rw [ModelWithCorners.isBoundaryPoint_iff, range_orthantCorners, Orthant.frontier_setOf_nonneg]
  exact ⟨fun h => h.2, fun h => ⟨(down p).2, h⟩⟩

/-- The plane has no boundary point. -/
theorem not_isBoundaryPoint_orthant_empty (p : ModelDisk.{u} (Orthant ∅)) :
    ¬ (orthantCorners ∅).IsBoundaryPoint p := fun h => by
  obtain ⟨i, hi, -⟩ := (isBoundaryPoint_orthant_iff p).1 h
  exact absurd hi (Finset.notMem_empty i)

/-- The origin is a boundary point of an orthant with a constrained coordinate. -/
theorem isBoundaryPoint_orthant_zero {i : Fin 2} (hi : i ∈ σ) :
    (orthantCorners σ).IsBoundaryPoint (M := ModelDisk.{u} (Orthant σ))
      (up (⟨0, fun _ _ => le_rfl⟩ : Orthant σ)) :=
  (isBoundaryPoint_orthant_iff _).2 ⟨i, hi, rfl⟩

end ModelDisk

end FactorizationHomology
