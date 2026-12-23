/-
The free module on the set of integral homology 3-spheres.
-/
import Canon.Manifold3.FiniteType
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# The free module on the set of integral homology spheres

Let `ℳ` be the set of oriented integral homology 3-spheres, two of them being the same element
when an orientation-preserving diffeomorphism carries one to the other
(`Manifold3.HomologySphereClass`), and let `R` be a commutative ring.  The free module `Rℳ` has
the elements of `ℳ` as a basis.  Finite type invariants of integral homology spheres with values
in `R` are the linear forms on `Rℳ` which vanish on a submodule of one of the filtrations of
`Canon.HomologySphere.FiniteType`.

## Main definitions

* `HomologySphere.FreeModule R`: the free `R`-module `Rℳ`.
* `HomologySphere.FreeModule.of R c`: the basis element of `Rℳ` given by the class `c`.

## Implementation notes

The module `Rℳ` is the module `Manifold3.HomologySphereClass →₀ R` of functions with finite
support, with its pointwise operations, as an object of the category of `R`-modules; the
filtrations of `Canon.HomologySphere.FiniteType` are families of submodules of it.
-/

universe u

namespace HomologySphere

/-- The free module `Rℳ` on the set `ℳ` of oriented integral homology 3-spheres, over the
commutative ring `R`: the `R`-module with the elements of `ℳ` as a basis, so that each of its
elements is a finite `R`-linear combination of elements of `ℳ` in exactly one way.  An element
of `ℳ` is a class of oriented integral homology spheres, closed oriented 3-manifolds with the
integral homology of the 3-sphere.  An element of `Rℳ` is given by its coefficients, a function
from `ℳ` to `R` with finite support, and the operations are those of the coefficients.

See more: ohtsuki-problems-invariants p.145; ohtsuki-problems-invariants p.145
Convention: the set `ℳ` is `Manifold3.HomologySphereClass`: homology spheres are smooth and are identified by orientation-preserving diffeomorphisms, which in dimension three gives the same classes as orientation-preserving homeomorphisms; the module is given as an object of the category of `R`-modules. -/
noncomputable def FreeModule (R : Type u) [CommRing R] : ModuleCat.{max 1 u} R :=
  ModuleCat.of R (Manifold3.HomologySphereClass →₀ R)

/-- The basis element of the free module `Rℳ` given by the class `c` of an integral homology
sphere: the coefficient is `1` at `c` and `0` at every other class. -/
noncomputable def FreeModule.of (R : Type u) [CommRing R] (c : Manifold3.HomologySphereClass) :
    FreeModule R :=
  Finsupp.single c 1

end HomologySphere
