import Canon.DerivedGeometry.CechPrestack.Strict
import Canon.Lemmas.InfinityCat.AltSliceLeftFibration

/-!
# The affines of a family of points lie left fibred over a prestack

The disjoint union of the slices under a family of vertices of a quasicategory maps to it by a
left fibration, as each slice does.

## Main results

* `DerivedGeometry.leftFibrations_atlasPoints`
-/

universe u

open CategoryTheory SSet Simplicial

namespace DerivedGeometry

variable {Y : SSet.{u + 1}} {ι : Type (u + 1)} (v : ι → Y _⦋0⦌)

/-- **The affines of points of a quasicategory are left fibred over it.** -/
theorem leftFibrations_atlasPoints [Quasicategory Y] : leftFibrations (sliceUnion.proj v) :=
  familyUnion.leftFibrations_desc fun _ => InfinityCat.altSlice.leftFibrations_forget _

end DerivedGeometry
