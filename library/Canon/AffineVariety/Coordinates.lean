import Canon.AffineVariety.AlgebraicSet
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Algebra.Pi

/-!
# Coordinate systems on a set with a ring of regular functions

An affine algebraic set can be presented abstractly as a set `V` together with its ring `A`
of regular functions, a subalgebra of the algebra of all `k`-valued functions on `V`.  A
family of functions on `V` is a system of coordinates when it realises `V` as an algebraic
subset of an affine space in such a way that `A` becomes the ring of polynomial functions.
-/

namespace AffineVariety

/-- A family `f` of `k`-valued functions on a set `V`, indexed by `σ`, is a *coordinate system*
for the ring `A` of regular functions on `V` when

* the functions `f i` generate `A` as a `k`-algebra,
* the map `V → (σ → k)` sending `v` to the point with coordinates `f i v` is injective, and
* the image of that map is an algebraic subset of the affine space `σ → k`.

So `f` identifies `V` with an algebraic set on which the `f i` are the coordinate functions
and `A` is the ring of polynomial functions.  The source treats a finite family,
`σ = Fin m`, of functions on the set of characters of a group.

See more: bullock-characters p.3 -/
def IsCoordinateSystem {k : Type*} [Field k] {V : Type*} {σ : Type*}
    (A : Subalgebra k (V → k)) (f : σ → V → k) : Prop :=
  Algebra.adjoin k (Set.range f) = A ∧
    Function.Injective (fun (v : V) (i : σ) => f i v) ∧
    IsAlgebraicSet (Set.range fun (v : V) (i : σ) => f i v)

end AffineVariety
