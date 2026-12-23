/-
The Turaev–Viro invariants of a link in the 3-sphere.
-/
import Canon.Knot.Basic
import Canon.TuraevViro.PseudoManifold
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The Turaev–Viro invariants of a link

For a link `L` of the 3-sphere and a level `r`, the notation `TV_r(L)` stands for the `r`-th
Turaev–Viro invariant `TV_r(S³ ∖ L)` of the complement of `L`.  Chen and Yang define the
Turaev–Viro invariant for pseudo 3-manifolds, and the invariant of a 3-manifold with boundary is
that of the pseudo 3-manifold from which the manifold is obtained by removing cone neighbourhoods
of the singular points.  For the complement of a link in its compact form, the sphere without an
open tubular neighbourhood of the link, this pseudo 3-manifold is the compact form with a cone
attached to each boundary torus: the sphere in which each component of the link is crushed to a
point.

## Main definitions

* `Knot.Link.IsTuraevViroInvariant.CrushedSphere L`: the 3-sphere with each component of the link
  `L` crushed to a point, with the map `Knot.Link.IsTuraevViroInvariant.CrushedSphere.mk L` of the
  sphere onto it.
* `Knot.Link.IsTuraevViroInvariant L r q v`: the number `v` is the `r`-th Turaev–Viro invariant of
  the link `L` at the root of unity `q`.
-/

open scoped Manifold
open Metric

namespace Knot

namespace Link

/-- The 3-sphere with each component of the link `L` crushed to a point: the quotient space of
the sphere in which two points are identified when they lie on the same component of `L`.  The
points off the link form a copy of the complement of `L`, and each component of `L` gives one
further point. -/
def IsTuraevViroInvariant.CrushedSphere {n : ℕ}
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : Type :=
  Quot fun x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
    ∃ i, x ∈ Set.range (L i) ∧ y ∈ Set.range (L i)

/-- The crushed sphere carries the quotient topology of the sphere. -/
instance IsTuraevViroInvariant.CrushedSphere.instTopologicalSpace {n : ℕ}
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    TopologicalSpace (IsTuraevViroInvariant.CrushedSphere L) :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- The map of the sphere onto the crushed sphere of the link `L`: a point off the link goes to
itself, and all points of one component go to the point to which the component is crushed. -/
def IsTuraevViroInvariant.CrushedSphere.mk {n : ℕ}
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : IsTuraevViroInvariant.CrushedSphere L :=
  Quot.mk _ x

/-- The number `v` is the `r`-th **Turaev–Viro invariant** `TV_r(L)` **of the link** `L` of the
3-sphere, at the root of unity `q`: the `r`-th Turaev–Viro invariant `TV_r(S³ ∖ L; q)` of the
complement of `L`.

The invariant of the complement is that of its pseudo 3-manifold, the sphere with each component
of `L` crushed to a point, `Knot.Link.IsTuraevViroInvariant.CrushedSphere L`: the compact form of
the complement, the sphere without an open tubular neighbourhood of `L`, with a cone attached to
each boundary torus.  So `v` is the number with
`TuraevViro.IsInvariant (IsTuraevViroInvariant.CrushedSphere L) r q v`: the level `r` is at least
`3`, the square of `q` is a primitive `r`-th root of unity, the crushed sphere has a
triangulation, and the state sum of each of its triangulations is `v`.  For odd `r` the notation
`TV_r(L)` stands for the value at `q = exp(2πi/r)`.

See more: chen-yang-volume-conjectures-rt-tv p.19
Convention: the complement enters through its pseudo 3-manifold, the sphere with each component of `L` crushed to a point (the compact complement with a cone on each boundary torus), as Chen and Yang define the invariant of a 3-manifold with boundary; a relation with the value, at any root of unity `q`. -/
def IsTuraevViroInvariant {n : ℕ} (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (r : ℕ) (q : ℂˣ) (v : ℂ) : Prop :=
  TuraevViro.IsInvariant (IsTuraevViroInvariant.CrushedSphere L) r q v

end Link

end Knot
