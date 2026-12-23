/-
Cubes of resolutions of links in an oriented 3-manifold.
-/
import Canon.Knot.UnorientedSkeinTriple

/-!
# Cubes of resolutions

A cube of resolutions is a family of links `K v` of an oriented 3-manifold, one for each `v` in
`(ℤ/3)^N`.  There are `N` round balls, no two of which meet, and in each ball three pairs of
arcs, which join four points of its boundary sphere, the vertices of a regular tetrahedron, in
pairs in the three possible ways.  The three pairs of arcs of a ball are numbered by `0`, `1`,
`2` modulo `3`: a right-handed third of a turn about a vertex takes the pair of arcs with the
number `j` to one isotopic to the pair of arcs with the number `j - 1`.  All the links are the
same outside the balls, and the link `K v` meets the ball with the index `i` in the pair of arcs
with the number `v i`.

The balls are oriented coordinate balls of the manifold (`Skein.IsOrientedBall`), and the picture
in each of them is drawn in the closed unit ball of `ℝ³`, with the three pictures
`Knot.skeinPicture` of an unoriented skein triple: pairs of opposite edges of the tetrahedron
`Knot.tetraVertex`, which the third of a turn `Knot.thirdTurn` permutes.

## Main definitions

* `Knot.IsCubeOfResolutions o K`: the family of links `K` is a cube of resolutions.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The family of links `K v` of the oriented manifold `M`, closed or not, where `v` runs through
`(ℤ/3)^N` with `N ≥ 0` and `K v` has `n v` components, is a cube of resolutions: there are
oriented coordinate balls `φ i` of `M`, one for each index `i` in `Fin N`, such that, `B i`
being the image under `φ i` of the closed unit ball of `ℝ³`,

* no two of the balls `B i` meet;
* in each ball there are three pairs of arcs `T i 2`, `T i 1`, `T i 0`, and `T i j` is isotopic
  to the picture `Knot.skeinPicture j`: the first to the two opposite edges `v₀v₁`, `v₂v₃` of
  the regular tetrahedron with the vertices `Knot.tetraVertex`, the second to these two edges
  turned by the third of a turn `Knot.thirdTurn` about `v₀`, the edges `v₀v₃` and `v₁v₂`, and
  the third to the two edges turned twice, the edges `v₀v₂` and `v₃v₁`;
* the link `K v` meets the ball `B i` in the image of the pair of arcs `T i (v i)`;
* all the links `K v` are the same set outside the union of the balls.

In the source the pair of edges `2` is a crossing, the pair `0` its 0-smoothing in Khovanov's
convention (p.110), joining tails to heads at a positive crossing, and the pair `1` its
1-smoothing; the twisted rectangle with sides `2`, `1` makes a right-handed quarter turn, that
with sides `1`, `0` a left-handed one (p.96).  So the third of a turn `(x, y, z) ↦ (y, z, x)`
is right-handed for the axis from the vertex to the centre, clockwise seen from outside; for
the outward axis `1` and `0` would be exchanged.

Arcs isotopic to edges are the images of the edges under a homeomorphism of `ℝ³` that fixes
every point outside the open unit ball (`Knot.IsBallIsotopic`).  So every link meets the boundary
sphere of `B i` in the images of the four vertices, and the three pairs of arcs join these four
points in pairs in the three possible ways.

An oriented coordinate ball carries the standard orientation of `ℝ³` to the orientation of
`M`.  Turning the pair of edges with the number `j` gives the pair of edges with the number
`j - 1`, modulo `3`.  The family of the source on `ℤ^N`, with the period `3` in every
coordinate, is `fun v ↦ K (fun i ↦ (v i : ZMod 3))`.  A link is a `Knot.Link`, a parametrization
with numbered components, of which only the image matters here, and the number of components
depends on `v`.

See more: kronheimer-mrowka-unknot-detector p.78
Convention: any oriented smooth manifold replaces the closed 3-manifold, and `N = 0` is allowed; indices in `(ℤ/3)^N` for the 3-periodic family on `ℤ^N`; round ball, isotopic and right-handed third of a turn (clockwise seen from outside the ball) as for `Knot.IsUnorientedSkeinTriple`. -/
def IsCubeOfResolutions (o : Manifold.Orientation I M) {N : ℕ} {n : (Fin N → ZMod 3) → ℕ}
    (K : ∀ v, Link I M (n v)) : Prop :=
  ∃ (φ : Fin N → EuclideanSpace ℝ (Fin 3) → M)
    (T : Fin N → ZMod 3 → Set (EuclideanSpace ℝ (Fin 3))),
    (∀ i, Skein.IsOrientedBall o (φ i)) ∧
    Pairwise (fun i j => Disjoint (φ i '' Metric.closedBall 0 1) (φ j '' Metric.closedBall 0 1)) ∧
    (∀ i j, IsBallIsotopic (skeinPicture j) (T i j)) ∧
    (∀ v i, (K v).carrier ∩ φ i '' Metric.closedBall 0 1 = φ i '' T i (v i)) ∧
    ∀ v w, (K v).carrier \ ⋃ i, φ i '' Metric.closedBall 0 1 =
      (K w).carrier \ ⋃ i, φ i '' Metric.closedBall 0 1

end Knot
