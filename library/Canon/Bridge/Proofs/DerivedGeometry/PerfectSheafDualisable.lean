import Canon.Bridge.Proofs.DerivedGeometry.ModuleDualisable
import Canon.Lemmas.DerivedGeometry.PerfectStacks.DualisableSheaves
import Canon.Lemmas.DerivedGeometry.PerfectStacks.PerfectDualisable

/-!
# The dualisable quasi-coherent sheaves are the perfect ones

Over a field of characteristic zero, a quasi-coherent sheaf on any prestack is dualisable
exactly when it is perfect.

See more: Ben-Zvi–Francis–Nadler, §3.1.

## Main results

* `DerivedGeometry.Prestack.isDualisable_iff_isPerfectObject`
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

/-- **A quasi-coherent sheaf on a prestack is dualisable exactly when it is perfect.** -/
theorem isDualisable_iff_isPerfectObject [Algebra ℚ k] (Y : Prestack k)
    {x : (QCoh Y : SSet.{u + 1}) _⦋0⦌} :
    IsDualisable (qcohProj Y) x ↔ IsPerfectObject Y x :=
  ⟨isPerfectObject_of_isDualisable Y,
    isDualisable_of_isPerfectObject Y fun _ _ => SemifreeModule.IsRetractOfFinite.isDualisable⟩

end DerivedGeometry.Prestack
