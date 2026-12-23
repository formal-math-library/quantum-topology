/-
The code of a plane diagram, and link diagrams of links in Euclidean 3-space and in the 3-sphere.
-/
import Canon.Diagram.Basic
import Canon.Diagram.Projection
import Canon.Knot.Sphere

/-!
# Codes of plane diagrams and diagrams of links

A plane diagram `D : Diagram.PlaneDiagram k` is a picture: closed curves in the plane with a chosen
branch at every double point.  A code `P : Diagram.PD` is the combinatorial record of such a
picture.  This file says when an oriented code is the record of a given picture, and hence when it
is a diagram of a given link.

## Main definitions

* `Diagram.PD.Presents P o D`: the code `P` with the orientation `o` is read off the plane diagram
  `D`.
* `Diagram.PD.IsDiagramOf P o L`: the oriented code `(P, o)` is a diagram of the link `L` in `ℝ³`.
* `Diagram.PD.IsDiagramOfSphere P o K`: the oriented code `(P, o)` is a diagram of the link `K` in
  the 3-sphere.

The curves of a plane diagram are parametrized, so a plane diagram is directed and its components
are numbered; a code has no numbering of its components, and its direction is the separate datum
`o`.  A statement about undirected diagrams quantifies over `o`.
-/

open scoped Manifold ContDiff

namespace Diagram

namespace PD

variable {k : ℕ}

/-- The functions `comp` and `par` place the darts of the code `P` on the plane diagram `D`: the
dart `d` sits at the point of parameter `par d` of the component `comp d`, which is a crossing of
`D`, and `d` is one of the two ends at that crossing of the branch through this parameter.  The
conditions, in the order in which they are written:

* the two darts of a strand through a crossing of `P` sit at the same parameter point;
* the darts `(c, 0)` and `(c, 1)` sit at the two different parameter points of one crossing of `D`;
* the strand through `(c, 1)` is the overcrossing of `P` exactly when the branch of `D` at the
  parameter of `(c, 1)` is the chosen one;
* the four darts at `c`, in their order `0`, `1`, `2`, `3`, leave the crossing counterclockwise,
  where a dart `d` leaves along the tangent vector of its branch if `o.out d` is true and against
  it otherwise: the tangent vectors at `(c, 0)` and `(c, 1)` form a positive pair exactly when
  these two darts are directed alike;
* the crossings of `P` correspond bijectively to the crossings of `D`;
* if the curve runs out of a crossing along the dart `d`, the first crossing that it meets
  afterwards is met at the parameter point of the dart `P.edge d`;
* the loops of `P` are as many as the components of `D` that pass through no crossing. -/
def IsMarking (P : PD) (o : P.Orientation) (D : PlaneDiagram k) (comp : P.Dart → Fin k)
    (par : P.Dart → ℝ) : Prop :=
  (∀ d, comp (P.opp d) = comp d ∧ par (P.opp d) = par d) ∧
    (∀ c, D (comp (c, 0)) (par (c, 0)) = D (comp (c, 1)) (par (c, 1)) ∧
      ¬ SameParam (comp (c, 0)) (comp (c, 1)) (par (c, 0)) (par (c, 1))) ∧
    (∀ c, P.oddOver c = true ↔ D.IsOver (comp (c, 1)) (par (c, 1))) ∧
    (∀ c, o.out (c, 0) = o.out (c, 1) ↔
      0 < planeDet (deriv (D (comp (c, 0))) (par (c, 0))) (deriv (D (comp (c, 1))) (par (c, 1)))) ∧
    Set.BijOn (fun c => D (comp (c, 0)) (par (c, 0))) Set.univ D.crossings ∧
    (∀ d, o.out d = true → ∃ δ > 0,
      SameParam (comp (P.edge d)) (comp d) (par (P.edge d)) (par d + δ) ∧
        ∀ θ ∈ Set.Ioo 0 δ, D (comp d) (par d + θ) ∉ D.crossings) ∧
    P.loops = Nat.card {i : Fin k // ∀ t, D i t ∉ D.crossings}

/-- The oriented code `(P, o)` is the code of the plane diagram `D`: the crossings of `P` are the
crossings of `D`; the four darts at a crossing are the four ends of the two branches of `D` through
it, in counterclockwise order; the overcrossing strand of `P` is the chosen branch of `D`; an arc
of `P` joins two darts exactly when `D` runs from one to the other without meeting a crossing in
between; `o.out d` tells whether `D`, in the direction of its parametrization, runs out of the
crossing along the dart `d`; and the loops of `P` count the components of `D` without crossings.

The plane diagram determines the code up to the relabelling `Diagram.PD.Iso`, together with the
directions `o.out` of its darts.  A component of `D` without crossings has no darts and enters the
code only through the number `P.loops`; reversing such a component of a link gives an isotopic
link, so the direction bit `o.loopDir` of a loop is not compared with `D`.

See more: hass-lagarias-pippenger-complexity p.8
See more: cdm-vassiliev-book p.21
Convention: the plane has its standard orientation, which fixes the counterclockwise order of the darts; the code forgets the numbering of the components of the plane diagram, and the position and the direction of its components without crossings. -/
def Presents (P : PD) (o : P.Orientation) (D : PlaneDiagram k) : Prop :=
  ∃ (comp : P.Dart → Fin k) (par : P.Dart → ℝ), P.IsMarking o D comp par

/-- The oriented code `(P, o)` is a diagram of the link `L` in `ℝ³`: it is the code of a plane
diagram of `L`, that is of the vertical projection of some parametrized link isotopic to `L`, with
the higher branch passing over at every crossing.  The direction `o` of the code is the direction
of `L`; the components of a code are not numbered.

See more: hass-lagarias-pippenger-complexity p.8
See more: cdm-vassiliev-book p.21
Convention: a link stands for its isotopy class, as in the source, so the projected link is any link isotopic to L whose vertical projection is regular; L is directed by its parametrization and o records this direction, and a diagram of the undirected link is a code with some such o. -/
def IsDiagramOf (P : PD) (o : P.Orientation)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k) : Prop :=
  ∃ D : PlaneDiagram k, P.Presents o D ∧ D.IsDiagramOf L

/-- The oriented code `(P, o)` is a diagram of the link `K` in the 3-sphere: `K` is isotopic in
the sphere to the image, under the inverse stereographic projection, of a link in `ℝ³` of which
`(P, o)` is a diagram.

See more: purcell-hyperbolic-knot-theory p.15
Convention: the 3-sphere is `ℝ³` with one point added, through `Knot.stereoInv`; a link of the sphere stands for its isotopy class; it is projected to the first two coordinates of `ℝ³`, seen from above; `o` records its direction, a diagram of the undirected link being a code with some such `o`. -/
def IsDiagramOfSphere (P : PD) (o : P.Orientation)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k) : Prop :=
  ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k,
    K.IsotopicB L.toSphere ∧ P.IsDiagramOf o L

end PD

end Diagram
