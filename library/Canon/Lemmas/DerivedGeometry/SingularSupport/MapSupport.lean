import Canon.DerivedGeometry.DG.SingularSupport

/-!
# Supports of the graded maps from coherent modules

The graded maps to a semifree module `F` from the coherent modules are modules over the ring of
functions on the singularities, and the closure of the union of their supports is the singular
support of `F`.

## Main definitions

* `DerivedGeometry.DG.mapSupport F`: the singular support, under the name that the lemmas use.
-/

universe u

namespace DerivedGeometry.DG

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} (F : SemifreeModule R.obj)

/-- The singular support of `F`, under the name that the lemmas use. -/
abbrev mapSupport [Fact (IsSemifree R)] : Set (PrimeSpectrum (SingularityRing R)) :=
  singularSupport F

end DerivedGeometry.DG
