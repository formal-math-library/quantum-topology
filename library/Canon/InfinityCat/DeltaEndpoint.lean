/-
The two ends of the interval, for the category of simplices over the interval.
-/
import Canon.InfinityCat.DeltaAlgebra

/-!
# The ends of the interval

An object of the simplex category lies over the interval `[1]` in two constant ways, at the two
ends.  This gives the two inclusions of the base of associative algebras in the shape of
bimodules, along which a bimodule is restricted to the algebras that act on it.

## Main definitions

* `InfinityCat.NDelta.endpoint`: the inclusion of one end of the interval.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

namespace DeltaN

/-- The functor that regards an object of the simplex category as lying over the interval
`[1]`, by the constant map at the end `i`. -/
def endpointFunctor (i : Fin 2) :
    DeltaN.{u} 1 ⥤ Over (of.{u} fun _ : Fin 1 => ⦋1⦌) where
  obj X := Over.mk (fun k => SimplexCategory.const (X.shape k) ⦋1⦌ i :
    X ⟶ of.{u} fun _ : Fin 1 => ⦋1⦌)
  map f := Over.homMk f

end DeltaN

namespace NDelta

/-- The inclusion, at the end `i` of the interval `[1]`, of the nerve of the opposite of the
simplex category into that of the category of simplices of the interval. -/
def endpoint (i : Fin 2) : NDelta.{u} 1 ⟶ over.{u} (fun _ : Fin 1 => ⦋1⦌) :=
  nerveMap (DeltaN.endpointFunctor.{u} i).op

end NDelta

end InfinityCat
