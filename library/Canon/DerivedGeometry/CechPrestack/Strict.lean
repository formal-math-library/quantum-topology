import Canon.DerivedGeometry.CechPrestack

/-!
# Disjoint unions of slices

The slices under a family of vertices of a simplicial set have a disjoint union, which maps to the
simplicial set.

## Main definitions

* `DerivedGeometry.sliceUnion u`, with `DerivedGeometry.sliceUnion.proj u`.
-/

universe u

open CategoryTheory SSet Simplicial

namespace DerivedGeometry

variable {Y : SSet.{u}}

/-- The disjoint union of the slices `Y_{u i/}` under a family of vertices. -/
noncomputable abbrev sliceUnion {ι : Type u} (u : ι → Y _⦋0⦌) : SSet.{u} :=
  familyUnion fun i ↦ InfinityCat.altSlice (const (u i) : Δ[0] ⟶ Y)

/-- The map to `Y` from the disjoint union of the slices under the vertices `u i`. -/
noncomputable abbrev sliceUnion.proj {ι : Type u} (u : ι → Y _⦋0⦌) : sliceUnion u ⟶ Y :=
  familyUnion.desc fun i ↦ InfinityCat.altSlice.forget (const (u i) : Δ[0] ⟶ Y)

end DerivedGeometry
