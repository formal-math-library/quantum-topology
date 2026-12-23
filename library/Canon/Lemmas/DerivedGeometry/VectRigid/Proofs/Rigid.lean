import Canon.Bridge.Proofs.DerivedGeometry.ModuleDualisable
import Canon.DerivedGeometry.DGCategory
import Canon.Lemmas.DerivedGeometry.VectRigid.Proofs.CompactSmall
import Canon.Lemmas.InfinityCat.Operators.DualisableEquivalence
import Canon.Lemmas.InfinityCat.Operators.Retract

/-!
# Compact modules are dualisable

Over a semifree algebra in characteristic zero a compact module is small, hence a retract up to
homotopy of a finite semifree module, hence dualisable.  In particular this holds in `Vect`.

## Main results

* `DerivedGeometry.isDualisable_of_isCardinalCompact`: compact modules are dualisable.
-/

universe u

open CategoryTheory Opposite SSet Simplicial MonoidalCategory InfinityCat

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- A compact module over a semifree algebra is dualisable. -/
theorem isDualisable_of_isCardinalCompact
    {x : (underlying (modProj (algebraVertex R)) : SSet.{u + 1}) _⦋0⦌}
    (hx : SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} x) :
    IsDualisable (modProj (algebraVertex R)) x := by
  obtain ⟨Q, rfl⟩ := exists_eq_moduleObject (R := R) x
  exact (isSmall_of_isCardinalCompact (moduleCategory_exists_isColimitCocone R)
    hx).isRetractOfFinite.isDualisable

end DerivedGeometry
