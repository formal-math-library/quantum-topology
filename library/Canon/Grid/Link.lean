/-
The oriented link presented by a planar grid diagram.
-/
import Canon.Grid.Diagram
import Canon.Knot.Sphere
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# The link of a planar grid diagram

A planar grid diagram `G`, placed in the plane with the decoration of the square in column `i` and
row `j` at the point `(i + 1/2, j + 1/2)`, is the picture of an oriented link: in each column a
vertical segment runs from the `X` to the `O`, in each row a horizontal segment runs from the `O`
to the `X`, and where two segments meet the vertical one passes over the horizontal one.

## Main definitions

* `Grid.Diagram.IsGridCurve G i c`: the closed curve `c` in `ℝ³` runs along the segments of the
  component of column `i` in the picture of `G`, above the plane of the picture along the vertical
  segments and below it along the horizontal ones.
* `Grid.Diagram.Presents G K`: the link `K` in the 3-sphere has the grid presentation `G`.
* `Grid.Diagram.PresentsAt G marked K`: the link `K` in the 3-sphere has the grid presentation
  `G`, and the `O` of column `marked k` lies on the `k`-th component of `K`.

That every grid diagram presents a link, and that this link is determined up to isotopy, is proved
in `Canon/Lemmas/Grid`.
-/

open scoped Manifold ContDiff

namespace Grid

namespace Diagram

variable {n : ℕ}

/-- The closed curve `c` in `ℝ³` draws the component of the column `i` in the picture of the grid
diagram `G`, lifted off the plane of the picture, starting at the `X` of column `i`.

With `p` the number of columns on this component (the period of `i` under `G.next`), the
parameter interval of length `2π` is cut into `2p` parts of equal length `π / p`, and for every
integer `q`, writing `j` for the `q`-th column after `i` along the link,

* on the part number `2q` the curve stays above or below the vertical line through the centres of
  the squares of column `j`, it moves with nowhere vanishing velocity from the side of the `X` of
  column `j` to the side of its `O`, and its height is positive in the interior of the part;
* on the part number `2q + 1` the curve stays above or below the horizontal line through the
  centres of the squares of the row of that `O`, it moves with nowhere vanishing velocity from the
  side of column `j` to the side of the next column, and its height is negative in the interior of
  the part. -/
def IsGridCurve (G : Diagram n) (i : Fin n) (c : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ q : ℤ,
    (∀ s ∈ Set.Icc (2 * q * (Real.pi / Function.minimalPeriod G.next i))
        ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i)),
      c s 0 = ((G.next ^ q) i : ℕ) + 1 / 2) ∧
    (∀ s ∈ Set.Ioo (2 * q * (Real.pi / Function.minimalPeriod G.next i))
        ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i)),
      0 < (((G.O ((G.next ^ q) i) : ℕ) : ℝ) - (G.X ((G.next ^ q) i) : ℕ)) *
          deriv (fun t => c t 1) s ∧ 0 < c s 2) ∧
    (∀ s ∈ Set.Icc ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i))
        ((2 * q + 2) * (Real.pi / Function.minimalPeriod G.next i)),
      c s 1 = (G.O ((G.next ^ q) i) : ℕ) + 1 / 2) ∧
    (∀ s ∈ Set.Ioo ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i))
        ((2 * q + 2) * (Real.pi / Function.minimalPeriod G.next i)),
      0 < ((((G.next ^ (q + 1)) i : ℕ) : ℝ) - ((G.next ^ q) i : ℕ)) *
          deriv (fun t => c t 0) s ∧ c s 2 < 0)

/-- The link `L` of `ℝ³` is in grid position for the grid diagram `G`, its `k`-th component
through the column `start k`: the columns `start k` single out one column on each component of
`G`, and the `k`-th component of `L` draws the component of the column `start k` in the picture of
`G`, lifted off the plane as in `Grid.Diagram.IsGridCurve`. -/
def IsGridLink (G : Diagram n) {l : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l)
    (start : Fin l → Fin n) : Prop :=
  Function.Bijective (G.comp ∘ start) ∧ ∀ k, G.IsGridCurve (start k) (L k)

/-- The oriented link `K` in the 3-sphere has a grid presentation given by the planar grid
diagram `G`: `K` is isotopic to a link of `ℝ³ ⊆ S³` whose projection to the plane is the picture
of `G` placed in standard position (the bottom left corner at the origin, every square of edge
length one, every decoration in the middle of its square), made of the horizontal segments from
the `O` to the `X` of each row and of the vertical segments from the `X` to the `O` of each
column, and which passes above the plane along the vertical segments and below it along the
horizontal ones, so that at every intersection point the vertical segment is the overpass.

See more: most-combinatorial-link-floer p.1
See more: most-combinatorial-link-floer p.2
See more: manolescu-ozsvath-sarkar-combinatorial p.2
Convention: the picture lies in the plane of the first two coordinates of ℝ³, seen from the side of the positive third coordinate; ℝ³ sits in the 3-sphere by the inverse stereographic projection; the components of K are numbered, and any numbering is allowed. -/
def Presents (G : Diagram n) {l : ℕ}
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l) : Prop :=
  ∃ (start : Fin l → Fin n) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l),
    G.IsGridLink L start ∧ L.toSphere.IsotopicB K

/-- The grid diagram `G` is a grid presentation of the oriented link `K` in the 3-sphere in which
the `O`s of the columns `marked 0`, …, `marked (l - 1)` correspond to the different components of
`K`, in this order: these `O`s lie on different components of `G`, one on each, and `K` is
isotopic to a link of `ℝ³ ⊆ S³` in grid position for `G`, as in `Grid.Diagram.Presents`, whose
`k`-th component runs through the `O` of the column `marked k`.

See more: most-combinatorial-link-floer p.4
See more: most-combinatorial-link-floer p.1
See more: most-combinatorial-link-floer p.2
Convention: the source numbers the O's so that the first l of them correspond to different components of the link; here the O's are named by their columns, marked k is the column of the k-th of these l, and it lies on the k-th component of K; the rest is as in Grid.Diagram.Presents. -/
def PresentsAt (G : Diagram n) {l : ℕ} (marked : Fin l → Fin n)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l) : Prop :=
  ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l,
    G.IsGridLink L marked ∧ L.toSphere.IsotopicB K

end Diagram

end Grid
