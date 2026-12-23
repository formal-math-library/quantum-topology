/-
The lower polyhedra of a state surface.
-/
import Canon.Knot.AdaptedExterior
import Canon.Knot.StateSurface
import Canon.Knot.Stereographic
import Canon.Manifold3.CutAlongSurface
import Mathlib.Topology.Connected.Basic

/-!
# Lower polyhedra

The all-`A` state surface of a link diagram has its discs below the projection plane, so in the
exterior of the link cut along the surface there is one region above the plane and there are
several below it, between the discs.  Their closures are the upper and the lower polyhedra.

## Main definitions

* `Knot.lowerRegions L F`: the regions below the plane from which an undercrossing is seen.
* `Knot.pieceOver π C`: the closure of the points of the cut exterior lying over `C`.
* `Knot.lowerPolyhedra hF hE hπ`: the lower polyhedra in the exterior `E` of the link cut along
  the state surface `F` by the gluing map `π`.
-/

open scoped Manifold
open Metric Set

namespace Knot

/-- The **lower regions** of the link `L` and the surface `F`: the components of the open half-space
below the projection plane off `F` from which an undercrossing is seen, that is, which have a point
of `L` below the plane in their closures.  The regions over innermost discs see none. -/
noncomputable def lowerRegions {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (F : Set (EuclideanSpace ℝ (Fin 3))) : Set (Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
  {C | ∃ p ∈ stereoInv '' {q | q 2 < 0} \ stereoInv '' F,
    (∃ q ∈ L.carrier, q 2 < 0 ∧ stereoInv q ∈
      closure (connectedComponentIn (stereoInv '' {q | q 2 < 0} \ stereoInv '' F) p)) ∧
    C = connectedComponentIn (stereoInv '' {q | q 2 < 0} \ stereoInv '' F) p}

/-- The closure, taken in `X`, of the points of `X` lying over the set `C` of the sphere. -/
def pieceOver {E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {X : Type*} [TopologicalSpace X]
    (π : X → E) (C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : Set X :=
  closure ((fun x => (π x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ⁻¹' C)

/-- The **lower polyhedra** of an all-`A` state surface: `F` is such a surface of the link `L` in
position over the diagram `D`, `E` is an exterior of `L` in the 3-sphere adapted to `F`, and
`π : X → E` glues `X`, which is `E` cut along `F`, back to `E`.  Each region below the projection
plane between the discs from which an undercrossing is seen gives one: the closure, taken in `X`,
of the points of `X` lying over it.  The regions over innermost discs give none.  The points above
the plane make up the upper polyhedron.

See more: fkp-guts-surfaces-colored p.23
See more: fkp-guts-surfaces-colored p.24
Convention: the plane `z = 0` and ∞, through `Knot.stereoInv`, stand in for the white discs pushed slightly below; the regions of the non-trivial components, as they stand before any cutting along non-prime arcs, are those from which undercrossings are seen. -/
noncomputable def lowerPolyhedra {n : ℕ} {D : Diagram.PlaneDiagram n}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))} (_hF : D.IsAllAStateSurface L F)
    {E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (_hE : L.toSphere.IsExteriorAdaptedTo (stereoInv '' F) E)
    {X : Type*} [TopologicalSpace X] {π : X → E}
    (_hπ : Manifold3.IsCutAlongSurface (Subtype.val ⁻¹' (stereoInv '' F)) π) : Set (Set X) :=
  {P | ∃ C ∈ lowerRegions L F, P = pieceOver π C}

end Knot
