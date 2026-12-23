/-
Checkerboard colourings of the regions of a drawn link diagram.
-/
import Canon.Diagram.CheckerboardColouring
import Canon.Diagram.Presents

/-!
# Checkerboard colourings of drawn link diagrams

The curves of a link diagram drawn in the plane cut the plane into regions.  A checkerboard
colouring paints every region black or white, so that two regions that meet along an arc get
different colours.  A code of the diagram records the colours at the corners of the regions.

## Main definitions

* `Diagram.PlaneDiagram.IsCheckerboardColouring`: a colouring of the plane is a checkerboard
  colouring of the regions of a plane diagram.
* `Diagram.PD.IsCornerColouring`: the colours at the corners, named by the darts of a code.

This file contains auxiliary definitions only.
-/

open Set Filter
open scoped Topology

namespace Diagram

variable {k : ℕ}

/-- The point at `h` times the speed to the left of the `i`-th curve of the diagram at the parameter
`t`; for negative `h` it lies to the right. -/
noncomputable def PlaneDiagram.sidePoint (D : PlaneDiagram k) (i : Fin k) (t h : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  D i t + h • !₂[-(deriv (D i) t 1), deriv (D i) t 0]

/-- The map `f` is a **checkerboard colouring** of the plane diagram `D`: each region, a connected
component of the complement of the curves, has one of two colours, and two regions that meet along
an arc of `D` have different colours.

See more: standard textbooks
See more: purcell-hyperbolic-knot-theory p.249
Convention: the colours are the values of `f` off the curves; its values on the curves do not matter; the two regions along an arc are met just to the left and just to the right of a point of the arc that is no crossing. -/
def PlaneDiagram.IsCheckerboardColouring (D : PlaneDiagram k)
    (f : EuclideanSpace ℝ (Fin 2) → Bool) : Prop :=
  (∀ x, ∀ y ∈ connectedComponentIn (⋃ i, range (D i))ᶜ x, f y = f x) ∧
    ∀ i t, D i t ∉ D.crossings →
      ∀ᶠ h in 𝓝[>] (0 : ℝ), f (D.sidePoint i t h) = !f (D.sidePoint i t (-h))

/-- The colouring `χ` of the darts of a code of the plane diagram `D` has the colours of `f` at the
corners: `χ d` is the colour of the points just to the right of the arc that leaves its crossing at
the dart `d`, a short way along this arc.

See more: standard textbooks
Convention: the darts are placed on the diagram by `comp` and `par` as in `Diagram.PD.IsMarking`; an arc that leaves its crossing against the direction of its curve has its right on the left of the curve. -/
def PD.IsCornerColouring (P : PD) (o : P.Orientation) (D : PlaneDiagram k) (comp : P.Dart → Fin k)
    (par : P.Dart → ℝ) (f : EuclideanSpace ℝ (Fin 2) → Bool) (χ : P.Dart → Bool) : Prop :=
  ∀ d, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ),
    f (if o.out d then D.sidePoint (comp d) (par d + a) (-h)
      else D.sidePoint (comp d) (par d - a) h) = χ d

end Diagram
