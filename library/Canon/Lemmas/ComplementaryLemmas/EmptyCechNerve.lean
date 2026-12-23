import Canon.DerivedGeometry.CechPrestack
import Canon.Lemmas.DerivedGeometry.NoPoints

/-!
# The Čech nerve of the prestack without points

No level of the Čech nerve of the identity of the prestack without points has a point.  So the map
from the points of all levels to this prestack is an isomorphism.

## Main results

* `ComplementaryLemmas.isIso_fromEmptyNerve`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry

namespace ComplementaryLemmas

variable (k : Type u) [CommRing k]

/-- The prestack without points. -/
noncomputable abbrev emptyPrestack : Prestack k :=
  ⟨noPoints k, leftFibrations_noPoints k⟩

/-- The map from the points of all levels of the Čech nerve of the identity of the prestack without
points. -/
noncomputable abbrev fromEmptyNerve :
    Prestack.totalPoints (cechNerve (𝟙 (emptyPrestack k))) ⟶ (emptyPrestack k).obj :=
  Prestack.totalPoints.map (cechNerve.augmented (𝟙 (emptyPrestack k)))

/-- This map is an isomorphism, since its target has no points. -/
theorem isIso_fromEmptyNerve : IsIso (fromEmptyNerve k) := by
  have : ∀ n, IsIso ((fromEmptyNerve k).left.app n) := fun n ↦ (isIso_iff_bijective _).2
    ⟨fun a ↦ ((isEmpty_noPoints k n).false ((fromEmptyNerve k).left.app n a)).elim,
      fun b ↦ b.2.elim⟩
  have : IsIso (fromEmptyNerve k).left := NatIso.isIso_of_isIso_app _
  exact (isIso_iff_of_reflects_iso _ (Over.forget _)).1 this

end ComplementaryLemmas
