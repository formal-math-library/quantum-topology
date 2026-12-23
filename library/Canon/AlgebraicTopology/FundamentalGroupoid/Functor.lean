/-
The fundamental groupoid, as a functor from topological spaces to groupoids.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-!
# The fundamental groupoid

The fundamental groupoid `Π(X)` of a topological space `X` has the points of `X` for objects and
the classes of paths from `x` to `y`, up to homotopy with fixed end points, for morphisms from
`x` to `y`.  Paths are composed by concatenation, the identities are the classes of the constant
paths and the inverse of a class is the class of the reversed path.  A continuous map `g` from
`X` to `Y` induces the functor from `Π(X)` to `Π(Y)` that sends a point `x` to `g x` and the
class of a path `f` to the class of `g ∘ f`.

Mathlib has this functor as `FundamentalGroupoid.fundamentalGroupoidFunctor`; this file gives it
the name under which the library cites it.  The tests of the companion file spell out its
objects, morphisms, composition, identities, inverses and its action on maps.

## Main definitions

* `Topology.fundamentalGroupoid`: the fundamental groupoid, a functor defined on topological
  spaces and valued in groupoids.
-/

universe u

namespace Topology

open CategoryTheory

/-- The fundamental groupoid `Π`, as a functor: its source is the category `TopCat` of
topological spaces with continuous maps, its target the category `Grpd` of groupoids with
functors between them.  The groupoid `Π(X)` of a space `X`
has one object for each point of `X`; its morphisms from `x` to `y` are the classes of the paths
from `x` to `y`, two paths giving the same morphism when they are homotopic with fixed end
points; the composite of the classes of `f` and `g` is the class of the concatenation of `f`
followed by `g`, the identity of `x` is the class of the constant path, and the inverse of a
class is the class of the reversed path.  A continuous map `g` is sent to the functor that maps
a point `x` to `g x` and the class of a path `f` to the class of `g ∘ f`.  This is Mathlib's
`FundamentalGroupoid.fundamentalGroupoidFunctor`.

See more: groth-short-course p.4
See more: lurie-classification-tft-cobordism-hypothesis p.15
See more: baez-dolan-higher-dimensional-algebra-tqft p.18 -/
noncomputable abbrev fundamentalGroupoid : TopCat.{u} ⥤ Grpd.{u, u} :=
  FundamentalGroupoid.fundamentalGroupoidFunctor

end Topology
