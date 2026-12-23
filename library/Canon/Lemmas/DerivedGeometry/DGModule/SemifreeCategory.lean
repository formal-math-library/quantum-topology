import Canon.Lemmas.DerivedGeometry.DGModule.QuasiIso
import Mathlib.CategoryTheory.InducedCategory
import Mathlib.CategoryTheory.MorphismProperty.Composition

/-!
# The category of semifree dg modules

The semifree modules over an algebra, with all maps of dg modules of degree zero between them.

## Main definitions

* `DerivedGeometry.SemifreeModuleCat A`: the category;
* `DerivedGeometry.SemifreeModuleCat.quasiIsomorphisms A`: its quasi-isomorphisms.
-/

universe u v

open CategoryTheory

namespace DerivedGeometry

variable {k : Type v} [CommRing k] (A : DGAlgCat.{u} k)

/-- The category of semifree modules over `A` and maps of dg modules. -/
abbrev SemifreeModuleCat : Type (u + 1) :=
  InducedCategory (DGModule A) (SemifreeModule.toDGModule (A := A))

/-- The quasi-isomorphisms between semifree modules. -/
abbrev SemifreeModuleCat.quasiIsomorphisms : MorphismProperty (SemifreeModuleCat A) :=
  (DGModule.quasiIsomorphisms A).inverseImage (inducedFunctor _)

end DerivedGeometry
