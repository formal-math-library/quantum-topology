/-
The graph of twist, braiding and fusion moves between markings with standard seams.
-/
import Canon.Surface.LegoGraph

/-!
# The moves of the genus zero Lego game

## Main definitions

* `BordismPresentation.planarMoveGraph X`: the graph of twist, braiding and fusion moves on the
  markings with standard seams of the e-surface `X`, up to isotopy.
-/

open scoped Manifold ContDiff
open Surface

namespace BordismPresentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- The **graph of twist, braiding and fusion moves** of an e-surface.  Its vertices are the
markings with standard seams, up to isotopy fixing the boundary pointwise.  Two different
vertices are adjacent when there are representatives `M` and `M'` of the two, in one order or
the other, such that `M'` comes from `M` by a twist about a curve of `M` or about a curve
parallel to the boundary, by a braiding in one pair of pants, or by a fusion across one curve.
These are the moves which suffice in genus zero; the S-move, which needs a handle, is absent.

This is not the source's complex of markings, but a graph in place of its one-skeleton.  The
vertices of the complex are all markings, cut into spheres with any number of holes with a
distinguished edge in each; its directed edges come from the Z-, F- and B-moves, and its two-cells
are the relations between them.  Here all pieces are pairs of pants, the distinguished edges are
forgotten, so that Z- and F-moves are absent, the twist and the fusion across a curve, which are
paths in the complex, are edges, a move and its inverse give one edge, and there are no two-cells.

See more: bakalov-kirillov-lego-teichmuller-game p.8
See more: bakalov-kirillov-lego-teichmuller-game p.16
See more: bakalov-kirillov-lego-teichmuller-game p.17
Convention: 1-skeleton only (no 2-cells: connectedness ignores them), edges undirected. Genus zero, so no S. Vertices are maximal markings in seam form: they forget the distinguished edge, so a Z-move is a loop, dropped; pieces are trinions, so no F; the Dehn twist, a path of Z, F, B, is one edge; A is fusion. -/
def planarMoveGraph (X : ESurface I S) : SimpleGraph (StandardMarkingClass X) :=
  SimpleGraph.fromRel fun a b => ∃ M M' : Marking X, M.toClass = a.1 ∧ M'.toClass = b.1 ∧
    (M.IsTwistMove M' ∨ M.IsBraidingMove M' ∨ M.IsFusionMove M')

end BordismPresentation
