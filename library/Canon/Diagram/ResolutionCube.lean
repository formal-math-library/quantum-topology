/-
The cube of resolutions of a link diagram, as links of Euclidean 3-space, and its checkerboard
orientation.
-/
import Canon.Diagram.Presents
import Canon.Knot.CubeOfResolutions

/-!
# The cube of resolutions of a link diagram

Let `K` be a link of `ℝ³` whose vertical projection is a diagram with `N` crossings.  Smoothing
each crossing in one of its two ways, or keeping it, gives `3^N` links `K v`, one for each `v`
in `(ℤ/3)^N`: at the crossing `i` the link `K v` has the crossing itself if `v i = 2`, its
0-smoothing if `v i = 0` and its 1-smoothing if `v i = 1`.  The links differ only inside `N`
balls, one around each crossing, and they form a cube of resolutions (`Knot.IsCubeOfResolutions`).

The picture of a crossing with its two smoothings is the picture of an unoriented skein triple in
the closed unit ball of `ℝ³`, with coordinates `(x, y, z)`, seen from the positive `x`-axis: the
edge `v₀v₁` of the tetrahedron `Knot.tetraVertex` passes over the edge `v₂v₃`, and the two
smoothings are the pairs of edges `v₀v₂`, `v₃v₁` and `v₀v₃`, `v₁v₂`, which do not cross.  A ball
around a crossing of the diagram is therefore a coordinate ball that carries the lines parallel
to the `x`-axis to vertical lines.

## Main definitions

* `Diagram.PD.IsResolutionCube P o K φ`: the family of links `K` is the cube of resolutions of the
  diagram with the oriented code `(P, o)`, with the balls `φ` around the crossings.
* `Diagram.IsCheckerboardOriented P o K φ`: the family is the cube of resolutions of the diagram
  and its links without crossings are directed as the boundary of the black regions of a
  checkerboard colouring of the diagram.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Diagram

/-- The map `φ` of `ℝ³`, with coordinates `(x, y, z)` on its source, carries every line parallel
to the `x`-axis into a vertical line, a line parallel to the third coordinate axis, and upwards:
moving a point in the direction of the positive `x`-axis does not change the vertical projection
of its image and raises the height of its image. -/
def IsVerticalChart (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ (p : EuclideanSpace ℝ (Fin 3)) (h : ℝ), 0 < h →
    vertProj (φ (p + h • EuclideanSpace.single 0 1)) = vertProj (φ p) ∧
      φ p 2 < φ (p + h • EuclideanSpace.single 0 1) 2

/-- The cube inscribed in the unit ball of `ℝ³` with its edges parallel to the coordinate axes:
the points all of whose coordinates lie between `-1/√3` and `1/√3`.  Four of its corners are the
vertices of the tetrahedron `Knot.tetraVertex`, and its six faces contain the six edges of the
tetrahedron as diagonals. -/
def tetraCube : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∀ k, |p k| ≤ (√3)⁻¹}

namespace PD

/-- The family of links `K v` of `ℝ³`, where `v` runs through `(ℤ/3)^N` for the number `N` of
crossings of the code `P`, is the cube of resolutions of the diagram with the oriented code
`(P, o)`, and `φ i` is the ball around the crossing `i`.  That is:

* the vertical projection of the link `K (2, …, 2)` is a plane diagram of which `(P, o)` is the
  code, for a marking that places the crossing `i` of `P` in the shadow of the cube
  `Diagram.tetraCube` under `φ i`;
* every `φ i` is an oriented coordinate ball of `ℝ³` that carries the lines parallel to the
  `x`-axis upwards into vertical lines, and no two of the balls `B i`, the images of the closed
  unit ball, meet;
* the family is a cube of resolutions with these balls: all the links are the same set outside
  the balls, and `K v` meets `B i` in the image under `φ i` of a pair of arcs `T i (v i)`, where
  `T i j` is isotopic in the unit ball, with the sphere fixed, to the picture
  `Knot.skeinPicture j`;
* the part of `K (2, …, 2)` that lies above or below the image under `φ i` of the inscribed cube
  `Diagram.tetraCube` is its part in the ball `B i`.

Seen along the `x`-axis from its positive end, the edge `v₀v₁` of the picture `2` passes over the
edge `v₂v₃`, the edges `v₀v₂`, `v₃v₁` of the picture `0` join each end of the upper edge to the
next end clockwise, which is the 0-smoothing or `A`-smoothing of `Diagram.PD.smooth`, and the
edges `v₀v₃`, `v₁v₂` of the picture `1` are the 1-smoothing; all three pictures lie in the cube,
over the square that is its shadow, with their ends over the corners.  The last condition makes
`φ i` a ball around the crossing `i` and nothing else: over the image of the square the diagram
shows the two arcs of `K (2, …, 2)` in `B i` only, which run between opposite corners and cross
at the crossing `i`.  So for `v` in `{0, 1}^N` the link `K v` is the diagram smoothed at every
crossing, and `K (2, …, 2)` is the link of the diagram.

See more: kronheimer-mrowka-unknot-detector p.110
See more: kronheimer-mrowka-unknot-detector p.78
Convention: the link lies in `ℝ³`, projected to the first two coordinates, seen from above; index `2` keeps a crossing, `0` and `1` are its 0- and 1-smoothing in Khovanov's convention (`Diagram.PD.smooth`), as in Figure 6; the balls of the crossings are an argument; smoothings are up to isotopy in the balls. -/
def IsResolutionCube (P : PD) (o : P.Orientation) {n : (P.Crossing → ZMod 3) → ℕ}
    (K : ∀ v, Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n v))
    (φ : P.Crossing → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ (D : PlaneDiagram (n fun _ => 2)) (comp : P.Dart → Fin (n fun _ => 2)) (par : P.Dart → ℝ)
    (T : P.Crossing → ZMod 3 → Set (EuclideanSpace ℝ (Fin 3))),
    P.IsMarking o D comp par ∧ D.IsProjectionOf (K fun _ => 2) ∧
    (∀ i, D (comp (i, 0)) (par (i, 0)) ∈ vertProj '' (φ i '' tetraCube)) ∧
    (∀ i, Skein.IsOrientedBall (Manifold.Orientation.euclidean 3) (φ i) ∧ IsVerticalChart (φ i)) ∧
    Pairwise (fun i j => Disjoint (φ i '' Metric.closedBall 0 1) (φ j '' Metric.closedBall 0 1)) ∧
    (∀ i j, Knot.IsBallIsotopic (Knot.skeinPicture j) (T i j)) ∧
    (∀ v i, (K v).carrier ∩ φ i '' Metric.closedBall 0 1 = φ i '' T i (v i)) ∧
    (∀ v w, (K v).carrier \ ⋃ i, φ i '' Metric.closedBall 0 1 =
      (K w).carrier \ ⋃ i, φ i '' Metric.closedBall 0 1) ∧
    ∀ i, (K fun _ => 2).carrier ∩ vertProj ⁻¹' (vertProj '' (φ i '' tetraCube)) =
      (K fun _ => 2).carrier ∩ φ i '' Metric.closedBall 0 1

end PD

/-- The quarter turn of the plane, counterclockwise: `(a, b) ↦ (-b, a)`.  It takes a vector to
the vector of the same length that points to its left. -/
def leftTurn (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := !₂[-u 1, u 0]

/-- The links `K v` without crossings of the cube of resolutions of the diagram with the oriented
code `(P, o)` are directed as the boundary of the black regions of a checkerboard colouring of
that diagram.  That is, the family `K` with the balls `φ` is the cube of resolutions of the
diagram (`Diagram.PD.IsResolutionCube`), so that `K (2, …, 2)` is the link of the diagram and, for
`v` in `{0, 1}^N`, `K v` is the diagram smoothed at every crossing, and there is a colouring `c` of
the plane, black (`true`) or white (`false`), such that:

* `c` is a checkerboard colouring of the diagram: it is constant near every point off the diagram,
  the projection of `K (2, …, 2)`, and at every point of the diagram that is no crossing, the
  projection of one point only of `K (2, …, 2)`, the two sides of the arc through it have
  different colours;
* every `K v` with all `v i` in `{0, 1}` runs, outside the balls, with black on its left and
  white on its right: at a point of `K v` outside the balls, the points of the plane close to its
  projection in the direction of the velocity of `K v` turned by a quarter turn to the left are
  black, and those in the opposite direction are white.

The direction of a link is the direction of its parametrization; those of the links `K v` with a
crossing, among them `K (2, …, 2)`, are not constrained, and of the code's orientation `o` only
`Diagram.PD.IsResolutionCube` makes use.

See more: kronheimer-mrowka-unknot-detector p.111
Convention: as in `Diagram.PD.IsResolutionCube`, index `2` keeps a crossing, `0`, `1` are its smoothings and the balls are an argument; the plane has its standard orientation, a region lies on the left of its boundary; black is `true`; the colouring counts only away from the diagram. -/
def IsCheckerboardOriented (P : PD) (o : P.Orientation) {n : (P.Crossing → ZMod 3) → ℕ}
    (K : ∀ v, Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n v))
    (φ : P.Crossing → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  P.IsResolutionCube o K φ ∧ ∃ c : EuclideanSpace ℝ (Fin 2) → Bool,
    (∀ x, x ∉ vertProj '' (K fun _ => 2).carrier → ∀ᶠ y in 𝓝 x, c y = c x) ∧
    (∀ j s, (∀ j' s', vertProj ((K fun _ => 2) j' s') = vertProj ((K fun _ => 2) j s) →
        (K fun _ => 2) j' s' = (K fun _ => 2) j s) →
      ∃ ε > (0 : ℝ), ∀ r ∈ Set.Ioo 0 ε,
        c (vertProj ((K fun _ => 2) j s) +
            r • leftTurn (vertProj (deriv ((K fun _ => 2) j) s))) ≠
          c (vertProj ((K fun _ => 2) j s) -
            r • leftTurn (vertProj (deriv ((K fun _ => 2) j) s)))) ∧
    ∀ v, (∀ i, v i ≠ 2) → ∀ j s, K v j s ∉ ⋃ i, φ i '' Metric.closedBall 0 1 →
      ∃ ε > (0 : ℝ), ∀ r ∈ Set.Ioo 0 ε,
        c (vertProj (K v j s) + r • leftTurn (vertProj (deriv (K v j) s))) = true ∧
        c (vertProj (K v j s) - r • leftTurn (vertProj (deriv (K v j) s))) = false

end Diagram
