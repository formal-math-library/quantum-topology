import Canon.DerivedGeometry.DG.ModuleFamily
import Canon.InfinityCat.SymmetricMonoidal

/-!
# The family of single modules

The modules over varying semifree algebras, one at a time: the part of the family of tuples over
the one-element pointed set.

## Main definitions

* `DerivedGeometry.singleModules k`, with `DerivedGeometry.singleModulesProj k`.
-/

universe u

open CategoryTheory Simplicial InfinityCat

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- The tuples of one module: the fibre of the family over the one-element pointed set. -/
noncomputable abbrev singleModules : (moduleFamily k).Subcomplex :=
  fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)

/-- The algebra of a single module. -/
noncomputable abbrev singleModulesProj : (singleModules k : SSet.{u + 1}) ⟶ DGAlgebra k :=
  (singleModules k).ι ≫ moduleFamilyToAlgebra k

end DerivedGeometry
