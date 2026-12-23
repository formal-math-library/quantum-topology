/-
Unoriented skein triples of links in an oriented 3-manifold.
-/
import Canon.Knot.Basic
import Canon.Knot.TetrahedronPairing
import Canon.Skein.Module
import Mathlib.Data.ZMod.Defs

/-!
# Unoriented skein triples

Three links `K₂`, `K₁`, `K₀` of an oriented 3-manifold form an unoriented skein triple when they
are the same outside a round ball, whose boundary sphere each of them meets in the same four
points, the vertices of a regular tetrahedron, and inside the ball they are the three ways of
joining these four points in pairs, by arcs isotopic to edges of the tetrahedron.  The three
pairings come in a cyclic order: a right-handed third of a turn about a vertex takes the
picture of `Kᵢ` to the picture of `Kᵢ₋₁`.

The ball is an oriented coordinate ball of the manifold (`Skein.IsOrientedBall`), and the
picture is drawn in the closed unit ball of `ℝ³`, with coordinates `(x, y, z)`:

* the tetrahedron has the vertices `v₀ = (1, 1, 1)/√3`, `v₁ = (1, -1, -1)/√3`,
  `v₂ = (-1, 1, -1)/√3`, `v₃ = (-1, -1, 1)/√3` (`Knot.tetraVertex`);
* the third of a turn is `(x, y, z) ↦ (y, z, x)` (`Knot.thirdTurn`), which fixes `v₀` and takes
  `v₁` to `v₃`, `v₃` to `v₂` and `v₂` to `v₁`; it is right-handed for the axis that points from
  the vertex `v₀` to the centre of the ball, so an eye outside the ball that looks at `v₀` sees
  the ball turn clockwise;
* the picture of `K₂` is the pair of edges `v₀v₁`, `v₂v₃` (`Knot.tetraEdgePair`), so the picture
  of `K₁` is the pair `v₀v₃`, `v₁v₂` and the picture of `K₀` is the pair `v₀v₂`, `v₃v₁`
  (`Knot.skeinPicture`).

## Main definitions

* `Knot.skeinPicture i`: the picture of the link `Kᵢ`, for an index `i` modulo `3`.
* `Knot.IsUnorientedSkeinTriple o K₂ K₁ K₀`: the three links form an unoriented skein triple.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- The picture of the link `Kᵢ` of an unoriented skein triple in the closed unit ball of `ℝ³`,
for an index `i` modulo `3`: a pair of opposite edges of the regular tetrahedron with the
vertices `Knot.tetraVertex`.  The picture of `K₂` is the pair of edges `v₀v₁`, `v₂v₃`; the
picture of `K₁` is its image under the third of a turn `Knot.thirdTurn`, the pair of edges
`v₀v₃`, `v₁v₂`; the picture of `K₀` is the image of the picture of `K₁` under the third of a
turn, the pair of edges `v₀v₂`, `v₃v₁`. -/
def skeinPicture (i : ZMod 3) : Set (EuclideanSpace ℝ (Fin 3)) :=
  ![thirdTurn '' (thirdTurn '' tetraEdgePair), thirdTurn '' tetraEdgePair, tetraEdgePair] i

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The links `K₂`, `K₁`, `K₀` of the oriented manifold `M`, closed or not, form an unoriented
skein triple: there is an oriented coordinate ball `φ` of `M` such that, `B` being the image
under `φ` of the closed unit ball of `ℝ³`,

* the three links are the same set outside `B`;
* `K₂` meets `B` in the image of a pair of arcs isotopic to the picture `Knot.skeinPicture 2`,
  the two opposite edges `v₀v₁`, `v₂v₃` of the regular tetrahedron with the vertices
  `Knot.tetraVertex`;
* `K₁` meets `B` in the image of a pair of arcs isotopic to the picture `Knot.skeinPicture 1`,
  these two edges turned by the third of a turn `Knot.thirdTurn` about `v₀`: the edges `v₀v₃`
  and `v₁v₂`;
* `K₀` meets `B` in the image of a pair of arcs isotopic to the picture `Knot.skeinPicture 0`,
  the two edges turned twice: the edges `v₀v₂` and `v₃v₁`.

Two other places of the source fix the cyclic order.  The edges of `K₂` are a crossing, `K₀`
is its 0-smoothing in Khovanov's convention (p.110) and `K₁` its 1-smoothing: if the edges are
directed so that they cross positively, `K₀` joins the tail of each to the head of the other.
The twisted rectangle with sides `K₂`, `K₁` makes a right-handed quarter turn, the one with
sides `K₁`, `K₀` a left-handed one (p.96).  So the third of a turn `(x, y, z) ↦ (y, z, x)`,
which takes the picture of `Kᵢ` to that of `Kᵢ₋₁`, is right-handed for the axis from the vertex
to the centre, clockwise seen from outside; for the outward axis `K₁` and `K₀` would be
exchanged.

The oriented coordinate ball carries the standard orientation of `ℝ³` to the orientation of
`M`.

Arcs isotopic to edges are the images of the edges under a homeomorphism of `ℝ³` that fixes
every point outside the open unit ball (`Knot.IsBallIsotopic`), one homeomorphism for each of
the three links.  So each link meets the boundary sphere of `B` in the images of the four
vertices, and the three links join these four points in pairs in the three possible ways.

Turning the picture of `Kᵢ` gives the picture of `Kᵢ₋₁`, and turning the picture of `K₀` gives
that of `K₂`: the indices are read modulo `3`, and `Kᵢ` for any other integer `i` stands for the
link whose index is `i` modulo `3`.  A link is a `Knot.Link`, a parametrization with numbered
components, of which only the image matters here; an oriented coordinate ball is a smooth
orientation-preserving map from `ℝ³` which is injective on the cube `[-3, 3]³`, and these exist
only in dimension three.

See more: kronheimer-mrowka-unknot-detector p.76
See more: kronheimer-mrowka-unknot-detector p.77
Convention: any oriented smooth manifold replaces the closed 3-manifold; round ball: image of the unit ball under an oriented coordinate ball; isotopic: by a homeomorphism fixing the sphere; right-handed third of a turn: about the axis from the vertex to the centre, clockwise seen from outside. -/
def IsUnorientedSkeinTriple (o : Manifold.Orientation I M) {n₂ n₁ n₀ : ℕ} (K₂ : Link I M n₂)
    (K₁ : Link I M n₁) (K₀ : Link I M n₀) : Prop :=
  ∃ (φ : EuclideanSpace ℝ (Fin 3) → M) (T₂ T₁ T₀ : Set (EuclideanSpace ℝ (Fin 3))),
    Skein.IsOrientedBall o φ ∧
    IsBallIsotopic (skeinPicture 2) T₂ ∧
    IsBallIsotopic (skeinPicture 1) T₁ ∧
    IsBallIsotopic (skeinPicture 0) T₀ ∧
    K₂.carrier ∩ φ '' Metric.closedBall 0 1 = φ '' T₂ ∧
    K₁.carrier ∩ φ '' Metric.closedBall 0 1 = φ '' T₁ ∧
    K₀.carrier ∩ φ '' Metric.closedBall 0 1 = φ '' T₀ ∧
    K₁.carrier \ φ '' Metric.closedBall 0 1 = K₂.carrier \ φ '' Metric.closedBall 0 1 ∧
    K₀.carrier \ φ '' Metric.closedBall 0 1 = K₂.carrier \ φ '' Metric.closedBall 0 1

end Knot
