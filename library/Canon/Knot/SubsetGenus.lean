/-
Seifert surfaces for subsets of a 3-manifold, and the genus of a subset.
-/
import Canon.Surface.Basic
import Canon.TopManifold.Submanifold
import Mathlib.Data.ENat.Lattice

/-!
# The genus of a subset of a 3-manifold

A Seifert surface for a subset `X` of a 3-manifold is a compact, connected, orientable surface,
tamely embedded in the manifold, whose boundary is `X`.  The genus of `X` is the least genus of a
Seifert surface for `X`, and it is infinite when `X` has no Seifert surface: this is a function
on all subsets, with values in `ℕ ∪ {∞}`.  On the image of a knot it is finite as soon as the
knot has a Seifert surface; the empty set is the boundary of the closed surfaces.

Tameness is local flatness, in the topological category: near each of its points off `X` some
chart of the ambient space carries the surface onto a plane, and near each point of `X` some
chart carries it onto a closed half-plane with that point on the edge.  A chart is any
homeomorphism from an open subset of the ambient space onto an open subset of `ℝ³`, as in
`TopManifold.IsSubmanifold`; so smooth surfaces and piecewise-linear surfaces are tame, and no
smooth structure of the ambient space is used.

## Main definitions

* `Knot.IsSeifertSurfaceOf X F`: helper, the set `F` is a Seifert surface for the set `X`.
* `Knot.subsetGenus X`: the genus of the subset `X`, an element of `ℕ∞`.

The ambient space `M` is any topological space; the 3-sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1` and `EuclideanSpace ℝ (Fin 3)` are instances.
-/

namespace Knot

variable {M : Type*} [TopologicalSpace M]

/-- The subset `F` of the space `M` is a Seifert surface for the subset `X`: a compact,
connected, orientable surface, tamely embedded in `M`, whose boundary is `X`.  In detail: with
the subspace topology `F` is a connected orientable surface of some genus with some number of
boundary circles and no puncture (`Surface.IsOfType`, which makes it compact); `X` lies in `F`;
every point of `F` off `X` has a chart of `M` into `ℝ³` that carries `F` onto the coordinate
plane `y₂ = 0` (`TopManifold.HasFlatChartAt 3 2`); and every point of `X` has a chart of `M`
into `ℝ³` that carries `F` onto the closed half-plane `y₂ = 0`, `y₀ ≥ 0` and the point into the
edge `y₀ = 0` of that half-plane (`TopManifold.HasInteriorBoundaryChartAt 3 2`).  So `F` is a
locally flat surface in `M`, and `X` is the set of its boundary points. -/
def IsSeifertSurfaceOf (X F : Set M) : Prop :=
  (∃ g b : ℕ, Surface.IsOfType F g b 0) ∧ X ⊆ F ∧
    (∀ p ∈ F \ X, TopManifold.HasFlatChartAt 3 2 F p) ∧
      ∀ p ∈ X, TopManifold.HasInteriorBoundaryChartAt 3 2 F p

/-- The **genus** `g(X)` of a subset `X` of the space `M`, an element of `ℕ ∪ {∞}`: the least
genus of a Seifert surface for `X`, and `∞` when `X` has no Seifert surface.  A Seifert surface
for `X` is a compact connected orientable surface `F`, tamely embedded in `M`, with boundary `X`
(`Knot.IsSeifertSurfaceOf`), and its genus is the number `g` for which `F` is a surface of genus
`g` with some number `b` of boundary circles (`Surface.IsOfType F g b 0`).  The infimum of the
empty family is `⊤`.  For a knot `K` the number `g(K)` is called the genus of `K`; it is a
natural number as soon as `K` has a Seifert surface.

See more: clay-rolfsen-ordered-groups p.42
See more: livingston-survey-knot-concordance p.4
See more: clay-rolfsen-ordered-groups p.42
Convention: tamely embedded is read as locally flat (flattened by charts of the ambient space near each point of the surface); the surfaces carry no orientation, which does not change the genera; the ambient space is any topological space, the source's being the 3-sphere. -/
noncomputable def subsetGenus (X : Set M) : ℕ∞ :=
  ⨅ (F : Set M) (g : ℕ) (_ : IsSeifertSurfaceOf X F ∧ ∃ b : ℕ, Surface.IsOfType F g b 0), (g : ℕ∞)

end Knot
