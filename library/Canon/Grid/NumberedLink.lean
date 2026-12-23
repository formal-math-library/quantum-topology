/-
The oriented link presented by a planar grid diagram, its components numbered through the `O`s.
-/
import Canon.Grid.Link

/-!
# The link presented by a grid diagram, with numbered components

A planar grid diagram is the picture of an oriented link: the horizontal segments join the `O` to
the `X` of each row, the vertical segments join the `X` to the `O` of each column, and the vertical
segments are the overpasses.  For a link with several components one also wants to know which
component runs through which decoration; the grid complex records this by letting every `O` point
to a component of the link.

## Main definitions

* `Grid.Diagram.PresentsNumbered G e K`: the link `K` in the 3-sphere has the grid presentation
  `G`, and the `O` of column `i` lies on the component number `e i` of `K`.

The link with unnumbered components is `Grid.Diagram.Presents`, and `Grid.Diagram.PresentsAt`
names only one `O` on each component.
-/

open scoped Manifold ContDiff

namespace Grid

namespace Diagram

variable {n : ℕ}

/-- The planar grid diagram `G` presents the oriented link `K` of the 3-sphere, and the map `e`
numbers the components of `K` through the `O`s of `G`.

Place `G` in the plane with its bottom left corner at the origin and squares of edge length one.
In every row draw the horizontal segment from the `O` to the `X`, in every column the vertical
segment from the `X` to the `O`, and let the vertical segment be the overpass wherever two
segments meet.  This is an oriented link diagram, and `G` presents `K` with the numbering `e` when
`K` is the link of this diagram and the component of `K` that runs through the `O` of column `i`
is its component number `e i`, for every column `i`.

In terms of `Grid.Diagram.PresentsAt`: there are columns `marked 0`, …, `marked (l - 1)` such that
`G` presents `K` with the `k`-th component of `K` running through the `O` of column `marked k`,
and every column `i` lies on the component of the diagram that contains the column
`marked (e i)`.

See more: most-combinatorial-link-floer p.1
See more: most-combinatorial-link-floer p.2
See more: manolescu-ozsvath-sarkar-combinatorial p.2
See more: most-combinatorial-link-floer p.1
See more: manolescu-ozsvath-sarkar-combinatorial p.2
Convention: the O's are named by their columns 0, ..., n - 1 and the components of K by 0, ..., l - 1, so the numbering is a map from columns to component indices; the link is taken in the 3-sphere up to isotopy and the picture is placed as in Grid.Diagram.Presents; grid number 0, the empty diagram, is allowed, and it presents only links without components. -/
def PresentsNumbered (G : Diagram n) {l : ℕ} (e : Fin n → Fin l)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l) : Prop :=
  ∃ marked : Fin l → Fin n, G.PresentsAt marked K ∧ ∀ i, G.comp i = G.comp (marked (e i))

end Diagram

end Grid
