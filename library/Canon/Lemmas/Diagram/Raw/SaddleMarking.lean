/-
Raw codes with one crossing placed at a saddle of a plane diagram.
-/
import Canon.Lemmas.Diagram.Raw.Basic
import Canon.Diagram.Plane

/-!
# Raw codes with a crossing at a saddle

The raw counterpart of `Diagram.PD.IsSaddleMarking`: a raw code `Q` with one crossing `c` placed at
a round disc in which a plane diagram has no crossings, the four darts at `c` on the boundary
circle and the other darts at the crossings of the diagram.  Such a code is read off the diagram
before it is known to be planar (`Diagram.PlaneDiagram.exists_rawSaddleMarking`); it is planar
when the two arcs of the diagram in the disc face each other
(`Diagram.RawPD.IsSaddleMarking.isPlanar`).

## Main definitions

* `Diagram.RawPD.IsSaddleMarking Q c out D x r comp par`: the darts of the raw code `Q` are placed
  on the part of the plane diagram `D` off the open disc of radius `r` about `x`, the darts at the
  crossing `c` on the boundary circle.
-/

open Metric Set

namespace Diagram

namespace RawPD

variable {k : ℕ}

/-- The darts of the raw code `Q` are placed on the part of the plane diagram `D` off the open disc
of radius `r` about `x`; the function `out` tells at which darts the curves leave.

The darts at the crossings other than `c` are placed at the crossings of `D`, as in
`Diagram.RawPD.IsMarking`, and no crossing of `D` lies in the closed disc.  The four darts at `c`
are placed at four different points of the boundary circle; the curves leave the disc at the
darts `1` and `3` and enter it at the darts `0` and `2`.  From every dart `d` at which a curve
leaves a crossing or the disc, the curve runs to the place of the dart `Q.edge d` and meets
neither the closed disc nor a crossing on the way.  The loops of `Q` are as many as the curves
of `D` that meet neither a crossing nor the closed disc. -/
structure IsSaddleMarking (Q : RawPD) (c : Q.Crossing) (out : Q.Dart → Bool) (D : PlaneDiagram k)
    (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (comp : Q.Dart → Fin k) (par : Q.Dart → ℝ) : Prop where
  /-- An arc leaves exactly one of its two ends. -/
  out_edge : ∀ d, out (Q.edge d) = !out d
  /-- A strand leaves a crossing other than `c` opposite to where it arrives. -/
  out_opp : ∀ d, d.1 ≠ c → out (Q.opp d) = !out d
  /-- The curves leave the disc at the darts `1` and `3` of `c`. -/
  out_saddle : ∀ j, out (c, j) = decide (j = 1 ∨ j = 3)
  /-- The two darts of a strand through a crossing other than `c` sit at one parameter point. -/
  opp : ∀ d, d.1 ≠ c → comp (Q.opp d) = comp d ∧ par (Q.opp d) = par d
  /-- The darts `0` and `1` at a crossing other than `c` sit at the two parameter points of a
  crossing of `D`. -/
  point : ∀ c', c' ≠ c → D (comp (c', 0)) (par (c', 0)) = D (comp (c', 1)) (par (c', 1)) ∧
    ¬ SameParam (comp (c', 0)) (comp (c', 1)) (par (c', 0)) (par (c', 1))
  /-- The overcrossing strands are the chosen branches. -/
  isOver : ∀ c', c' ≠ c → (Q.oddOver c' = true ↔ D.IsOver (comp (c', 1)) (par (c', 1)))
  /-- The darts at a crossing other than `c` leave it in counterclockwise order. -/
  hand : ∀ c', c' ≠ c → (out (c', 0) = out (c', 1) ↔
    0 < planeDet (deriv (D (comp (c', 0))) (par (c', 0))) (deriv (D (comp (c', 1))) (par (c', 1))))
  /-- The crossings of `Q` other than `c` correspond to the crossings of `D`. -/
  bij : BijOn (fun c' => D (comp (c', 0)) (par (c', 0))) {c' | c' ≠ c} D.crossings
  /-- No crossing of `D` lies in the closed disc. -/
  free : ∀ z ∈ D.crossings, z ∉ closedBall x r
  /-- The darts at `c` sit on the boundary circle. -/
  mem_sphere : ∀ j, D (comp (c, j)) (par (c, j)) ∈ sphere x r
  /-- The darts at `c` sit at four different points. -/
  inj : Function.Injective fun j => D (comp (c, j)) (par (c, j))
  /-- From a dart at which it leaves, a curve runs to the place of the other end of the arc, off
  the closed disc and off the crossings. -/
  run : ∀ d, out d = true → ∃ δ > 0,
    SameParam (comp (Q.edge d)) (comp d) (par (Q.edge d)) (par d + δ) ∧
      ∀ θ ∈ Ioo 0 δ, D (comp d) (par d + θ) ∉ closedBall x r ∧
        D (comp d) (par d + θ) ∉ D.crossings
  /-- The loops of `Q` are the curves of `D` off the crossings and off the closed disc. -/
  loops : Q.loops =
    Nat.card {i : Fin k // (∀ t, D i t ∉ D.crossings) ∧ ∀ t, D i t ∉ closedBall x r}

end RawPD

end Diagram
