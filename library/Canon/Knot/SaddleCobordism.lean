/-
The edge cobordisms of a cube of resolutions: saddles in some of the balls, a product elsewhere.
-/
import Canon.Knot.UnorientedSkeinTriple

/-!
# The edge cobordisms of a cube of resolutions

Let `K v`, for `v` in `(ℤ/3)^N`, be the links of a cube of resolutions of an oriented 3-manifold
`M`: they agree outside `N` balls, no two of which meet, and the link `K v` meets the ball `i` in
the pair of arcs with the number `v i` of an unoriented skein triple, a pair of opposite edges of
a tetrahedron up to isotopy.  For two vertices `v`, `u` such that every `v i` is `u i` or
`u i + 1`, there is a standard surface `S_vu` in `M × [0, 1]` from `K v` to `K u`: a saddle in
each ball where `v i = u i + 1`, and a product everywhere else.

The balls and the links are one datum: an edge cobordism is defined for the balls to which the
cube is attached, and the surface is smooth, with its boundary on the two ends.

The saddle is drawn in the closed unit ball of `ℝ³` times `[0, 1]`.  From the picture `2` to the
picture `1` it is the graph of a function with one saddle point on the twisted rectangle
`√3 y = 3 x z` spanned by the four edges `v₀v₁`, `v₁v₂`, `v₂v₃`, `v₃v₀` of the tetrahedron
`Knot.tetraVertex`; the two others are obtained by the third of a turn `Knot.thirdTurn`.

## Main definitions

* `Knot.twistedRectangle`, `Knot.saddleHeight`, `Knot.saddlePicture`: the twisted rectangle, the
  height function on it, and the model of the saddle in the unit ball times `[0, 1]`.
* `Knot.IsCubeOfResolutionsWith o K φ`: the family `K` is a cube of resolutions attached to the
  balls `φ`.
* `Knot.IsSlabSurface I S`: the set `S` is a smooth surface in `M × [0, 1]` that meets the two
  ends transversally, in its boundary.
* `Knot.IsEdgeCobordism o K φ v u S`: the set `S` is the surface `S_vu` from `K v` to `K u` for
  the cube `K` attached to the balls `φ`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- The twisted rectangle in the closed unit ball of `ℝ³`: the point `(a, a b, b) / √3` for the
parameters `a`, `b` in `[-1, 1]`.  Its corners `(1, 1)`, `(1, -1)`, `(-1, -1)`, `(-1, 1)` are the
vertices `v₀`, `v₁`, `v₂`, `v₃` of the tetrahedron `Knot.tetraVertex`; the sides `a = 1` and
`a = -1` are the edges `v₀v₁` and `v₃v₂`, and the sides `b = 1` and `b = -1` are the edges `v₀v₃`
and `v₁v₂`. -/
def twistedRectangle (a b : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (√3)⁻¹ • !₂[a, a * b, b]

/-- The height function on the twisted rectangle without its corners, in the parameters `a`, `b`:
`(1 - a²) / ((1 - a²) + (1 - b²))`.  It is `0` on the sides `a = ±1`, it is `1` on the sides
`b = ±1`, and its only critical point is the centre `a = b = 0`, a saddle point, where its value
is `1/2`.  At the corners, where the quotient is `0 / 0`, the value is `0` as in Mathlib. -/
def saddleHeight (a b : ℝ) : ℝ :=
  (1 - a ^ 2) / ((1 - a ^ 2) + (1 - b ^ 2))

/-- The model, in the closed unit ball of `ℝ³` times `[0, 1]`, of the standard cobordism from the
picture `j` of an unoriented skein triple to the picture `j - 1`, for an index `j` modulo `3`.

For `j = 2` it is the graph of the height function `Knot.saddleHeight` over the twisted rectangle
`Knot.twistedRectangle` without its corners, together with the four segments `{vₖ} × [0, 1]`
over the corners: its level `0` is the pair of edges `v₀v₁`, `v₂v₃`, the picture `2`, its level
`1` is the pair of edges `v₀v₃`, `v₁v₂`, the picture `1`, and the height has one critical point
on it, a saddle point at the centre of the ball at the level `1/2`.  For `j = 1` and `j = 0` it
is the image of this set under the third of a turn `Knot.thirdTurn` of the ball, applied once
and twice. -/
def saddlePicture (j : ZMod 3) : Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  ![Prod.map (thirdTurn ∘ thirdTurn) id, Prod.map thirdTurn id, id] j ''
    ({p | ∃ a b : ℝ, |a| ≤ 1 ∧ |b| ≤ 1 ∧ ¬(|a| = 1 ∧ |b| = 1) ∧
        p = (twistedRectangle a b, saddleHeight a b)} ∪
      Set.range tetraVertex ×ˢ Set.Icc (0 : ℝ) 1)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The family of links `K w`, `w` in `(ℤ/3)^N`, is a cube of resolutions attached to the maps
`φ i`, that is, with the images `B i` of the closed unit ball under them as its balls: the `φ i`
are oriented coordinate balls, no two of the `B i` meet, all the links are one set outside the
union of the `B i`, and there are three pairs of arcs `T i j` in each ball, isotopic to the three
pictures `Knot.skeinPicture j`, such that the link `K w` meets `B i` in the pair `T i (w i)`.
These are the conditions of `Knot.IsCubeOfResolutions`, with the balls given. -/
def IsCubeOfResolutionsWith (o : Manifold.Orientation I M) {N : ℕ} {n : (Fin N → ZMod 3) → ℕ}
    (K : ∀ w, Link I M (n w)) (φ : Fin N → EuclideanSpace ℝ (Fin 3) → M) : Prop :=
  (∀ i, Skein.IsOrientedBall o (φ i)) ∧
    Pairwise (fun i j => Disjoint (φ i '' Metric.closedBall 0 1) (φ j '' Metric.closedBall 0 1)) ∧
    (∃ T : Fin N → ZMod 3 → Set (EuclideanSpace ℝ (Fin 3)),
      (∀ i j, IsBallIsotopic (skeinPicture j) (T i j)) ∧
        ∀ w i, (K w).carrier ∩ φ i '' Metric.closedBall 0 1 = φ i '' T i (w i)) ∧
    ∀ w w', (K w).carrier \ ⋃ i, φ i '' Metric.closedBall 0 1 =
      (K w').carrier \ ⋃ i, φ i '' Metric.closedBall 0 1

variable (I) in
/-- The set `S` is a smooth surface in `M × [0, 1]` whose boundary lies on the two ends
`M × {0}`, `M × {1}` and which meets them transversally.  Every point of `S` has a
parametrisation `ψ` by an open set `W` of the plane: a smooth injective immersion into `M × ℝ`
that maps the open subsets of `W`, cut down to the heights `0` to `1`, onto the open subsets of a
piece of `S`, and whose height has a non-zero differential wherever it is `0` or `1`. -/
def IsSlabSurface (S : Set (M × ℝ)) : Prop :=
  S ⊆ Set.univ ×ˢ Set.Icc (0 : ℝ) 1 ∧
    ∀ p ∈ S, ∃ (W : Set (ℝ × ℝ)) (ψ : ℝ × ℝ → M × ℝ),
      IsOpen W ∧ p ∈ ψ '' W ∧ Set.InjOn ψ W ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ ψ W ∧
        (∀ q ∈ W, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ψ q)) ∧
        (∀ q ∈ W, (ψ q).2 = 0 ∨ (ψ q).2 = 1 → fderiv ℝ (fun q => (ψ q).2) q ≠ 0) ∧
        ∀ W' ⊆ W, IsOpen W' →
          ∃ U, IsOpen U ∧ ψ '' W' ∩ Set.univ ×ˢ Set.Icc (0 : ℝ) 1 = S ∩ U

/-- The set `S` of points of `M × ℝ` is the edge cobordism `S_vu` from the link `K v` to the link
`K u` of the cube of resolutions `K` attached to the balls `φ i`, one for each `i` in `Fin N`,
of the oriented manifold `M`.  Write `B i` for the image under `φ i` of the closed unit ball of
`ℝ³`.  The conditions are:

* `K` is a cube of resolutions attached to these balls (`Knot.IsCubeOfResolutionsWith`): the
  `φ i` are oriented coordinate balls, no two of the `B i` meet, all the links `K w`, for `w` in
  `(ℤ/3)^N`, are one set outside the balls, and each of them meets `B i` in the pair of arcs of
  an unoriented skein triple with the number `w i`, the same pair for all `w` with the same
  `w i`;
* every coordinate of `v` is the coordinate of `u` or the next one: `v i = u i` or
  `v i = u i + 1`, modulo `3`;
* the level `0` of `S` is the link `K v`, and the level `1` is the link `K u`;
* outside the balls `B i` with `v i = u i + 1`, the set `S` is the product of the part of `K v`
  there with the interval `[0, 1]` of heights;
* for every `i` with `v i = u i + 1`, the part of `S` over the ball `B i` is the image under
  `φ i`, at every height, of the model `Knot.saddlePicture (v i)` of the saddle from the picture
  `v i` to the picture `u i`, moved by a homeomorphism of `ℝ³ × ℝ` that preserves the height
  and fixes every point `(x, t)` with `x` outside the open unit ball;
* `S` is a smooth surface in `M × [0, 1]` (`Knot.IsSlabSurface`), transverse to the two ends.

The numbers are those of Figure 6 and of `Knot.IsUnorientedSkeinTriple`: in projection along the
first axis the picture `2`, the edges `v₀v₁` and `v₂v₃`, is a crossing with `v₀v₁` on top, `0` is
its 0-smoothing and `1` its 1-smoothing, and the third of a turn `Knot.thirdTurn`, right-handed
about the axis from the vertex `v₀` to the centre, takes the picture `j` to the picture `j - 1`.
The three twisted rectangles are congruent by these turns.  The signs of quarter turns on p.96
refer to one segment `δ` that the rectangles `2 → 1` and `1 → 0` share, between the middle points
of the arcs of the picture `1`: it joins a pair of opposite sides in each of them, the outgoing
ones in the first and the incoming ones in the second, and so the turn is right-handed in the
first and left-handed in the second, although the rectangles are congruent.

The model is the graph of a function on the twisted rectangle whose four sides are the two arcs
of the picture `v i` and the two arcs of the picture `u i`; the function is `0` on the first
two, `1` on the other two, and has one critical point, a saddle point at the centre of the ball
with the value `1/2`.  So over `B i` the set `S` is a copy of the product surface with one
handle of index one added.  Where `v i = u i` the two links are the same in `B i` and `S` is a
product over it; for `v = u` the conditions on `S` say that it is the product of `K v` with
`[0, 1]`.

In each ball the surface is fixed up to an isotopy of the ball at each height, as the pairs of
arcs of a cube of resolutions are fixed up to isotopy.  The homeomorphism is not a
diffeomorphism, since it rounds the model at the four segments over the vertices, where the
union with the product part would otherwise have a crease; the last condition says that the
result is smooth.

The surface lies in the slab of heights `0` to `1`.

See more: kronheimer-mrowka-unknot-detector p.78
See more: kronheimer-mrowka-unknot-detector p.78
Convention: any oriented smooth manifold (dimension 3 once there is a ball); height last; `ℤ/3` for periodic `ℤ`; `2`, `0`, `1` are a crossing, its 0- and 1-smoothing; right-handed third of a turn: about the axis from the vertex to the centre, clockwise seen from outside, as for `Knot.IsUnorientedSkeinTriple`. -/
def IsEdgeCobordism (o : Manifold.Orientation I M) {N : ℕ} {n : (Fin N → ZMod 3) → ℕ}
    (K : ∀ v, Link I M (n v)) (φ : Fin N → EuclideanSpace ℝ (Fin 3) → M)
    (v u : Fin N → ZMod 3) (S : Set (M × ℝ)) : Prop :=
  IsCubeOfResolutionsWith o K φ ∧
    (∀ i, v i = u i ∨ v i = u i + 1) ∧
    {x | (x, (0 : ℝ)) ∈ S} = (K v).carrier ∧
    {x | (x, (1 : ℝ)) ∈ S} = (K u).carrier ∧
    S \ (⋃ i ∈ {i | v i = u i + 1}, φ i '' Metric.closedBall 0 1) ×ˢ Set.univ =
      ((K v).carrier \ ⋃ i ∈ {i | v i = u i + 1}, φ i '' Metric.closedBall 0 1) ×ˢ
        Set.Icc (0 : ℝ) 1 ∧
    (∀ i, v i = u i + 1 →
      ∃ H : (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₜ (EuclideanSpace ℝ (Fin 3) × ℝ),
        (∀ q, (H q).2 = q.2) ∧ (∀ q, 1 ≤ ‖q.1‖ → H q = q) ∧
          S ∩ (φ i '' Metric.closedBall 0 1) ×ˢ Set.univ =
            Prod.map (φ i) id '' (H '' saddlePicture (v i))) ∧
    IsSlabSurface I S

end Knot
