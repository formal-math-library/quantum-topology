/-
Checkerboard colourings of a link diagram.
-/
import Canon.Diagram.Isthmus

/-!
# Checkerboard colourings of link diagrams

A link diagram drawn on the sphere cuts the sphere into regions.  A checkerboard colouring paints
every region black or white in such a way that the two regions on the two sides of an arc of the
diagram always get different colours, so that regions of one colour meet only at crossings.

## Main definitions

* `Diagram.PD.IsCheckerboardColouring D χ`: the colouring `χ` of the corners of the diagram `D`
  is a checkerboard colouring of the regions of `D`.
-/

namespace Diagram

namespace PD

/-- The colouring `χ` is a checkerboard colouring of the link diagram `D`, drawn on the sphere:
it gives every region of the complement of `D` one of two colours, black (`true`) or white
(`false`), and two regions that meet along an arc of `D` get different colours.

The colouring is recorded on the corners of the regions at the crossings: `χ d` is the colour of
the region with the corner named by the dart `d`, which is the region on the right of the arc
that leaves its crossing at `d`.  The first condition says that the colour does not change along
the walk `Diagram.PD.nextCorner` around the boundary of a region, so that `χ` colours the regions.
The second says that the region on the right of an arc, which has the corner named by the end `d`
of the arc, and the region on its left, which has the corner named by the other end `D.edge d`,
differ in colour.

The code `D` does not record where its pieces lie on the sphere.  A region with no corner, that
is, a side of a loop without crossings, is therefore not coloured, and a region that touches
several pieces is coloured once through each of them.  Every `χ` with the two conditions comes
from a checkerboard colouring of the diagram for a suitable placing of its pieces and loops, and
every checkerboard colouring of a placed diagram gives such a `χ`; for a diagram in one piece
with a crossing the regions are the orbits of the corners, and nothing is lost.

See more: kindred-geometric-flyping p.6
See more: purcell-hyperbolic-knot-theory p.249
See more: kindred-geometric-flyping p.6
See more: purcell-hyperbolic-knot-theory p.249
Convention: a code is a diagram up to the places of its pieces: `χ` colours the regions that have a corner, through their corners (the darts, as for `Diagram.PD.nextCorner`), and is the corner colouring of a checkerboard colouring for a suitable placing of the pieces; black is `true`, white `false`. -/
def IsCheckerboardColouring (D : PD) (χ : D.Dart → Bool) : Prop :=
  (∀ d, χ (D.nextCorner d) = χ d) ∧ ∀ d, χ (D.edge d) = !χ d

instance (D : PD) (χ : D.Dart → Bool) : Decidable (D.IsCheckerboardColouring χ) := by
  unfold IsCheckerboardColouring
  infer_instance

end PD

end Diagram
