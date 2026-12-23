/-
Tests for cubes of resolutions.
-/
import Canon.Knot.CubeOfResolutions
import Canon.Lemmas.Knot.CubeOfResolutions.Basic
import Canon.Lemmas.Knot.CubeOfResolutions.Model
import Canon.Lemmas.Knot.CubeOfResolutions.Square
import Canon.Lemmas.Knot.UnorientedSkeinTriple.Corner
import Canon.Lemmas.Knot.UnorientedSkeinTriple.Handedness

namespace Knot

namespace CubeOfResolutionsSanity

open Set Metric

open scoped Manifold ContDiff

/-! ### A model cube -/

/-- A model cube in `ℝ³`, with one ball, the unit ball.  Outside the ball the three links are two
arcs, from the vertex `v₀` to the vertex `v₁` and from `v₂` to `v₃`.  Inside the ball the link
with the index `2`, `Knot.tetraLinkTwo`, joins `v₀` to `v₁` and `v₂` to `v₃`, and so has two
components; the link with the index `1`, the knot `Knot.tetraLinkOne`, joins `v₀` to `v₃` and
`v₁` to `v₂`; the link with the index `0`, the knot `Knot.tetraLinkZero`, joins `v₀` to `v₂` and
`v₃` to `v₁`. -/
theorem tetra :
    IsCubeOfResolutions (Manifold.Orientation.euclidean 3) fun v : Fin 1 → ZMod 3 =>
      Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo (v 0) :=
  isCubeOfResolutions_tetra

/-- The model cube in the 3-sphere, a closed oriented 3-manifold. -/
theorem tetra_toSphere :
    IsCubeOfResolutions (Manifold.sphereOrientation 3) fun v : Fin 1 → ZMod 3 =>
      (Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo (v 0)).toSphere :=
  isCubeOfResolutions_tetra.toSphere

/-- The inverse stereographic projection carries every cube of resolutions of `ℝ³` to a cube of
resolutions of the 3-sphere. -/
theorem toSphere {N : ℕ} {n : (Fin N → ZMod 3) → ℕ}
    {K : ∀ v, Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n v)}
    (h : IsCubeOfResolutions (Manifold.Orientation.euclidean 3) K) :
    IsCubeOfResolutions (Manifold.sphereOrientation 3) fun v => (K v).toSphere :=
  h.toSphere

/-- The model cube with the link of the index `1` in the place `0` is not a cube of
resolutions. -/
theorem not_tetra_repeat :
    ¬ IsCubeOfResolutions (Manifold.Orientation.euclidean 3) fun v : Fin 1 → ZMod 3 =>
      Link.ofTriple tetraLinkOne tetraLinkOne tetraLinkTwo (v 0) :=
  fun h => h.carrier_ne (v := fun _ => 0) (w := fun _ => 1)
    (fun e => absurd (congrFun e 0) (by decide)) rfl

/-- The model cube with the link of the index `2` in the place `1` is not a cube of
resolutions. -/
theorem not_tetra_repeat_last :
    ¬ IsCubeOfResolutions (Manifold.Orientation.euclidean 3) fun v : Fin 1 → ZMod 3 =>
      Link.ofTriple tetraLinkZero tetraLinkTwo tetraLinkTwo (v 0) :=
  fun h => h.carrier_ne (v := fun _ => 1) (w := fun _ => 2)
    (fun e => absurd (congrFun e 0) (by decide)) rfl

/-- The model cube with the link of the index `1` in the place `2` is not a cube of
resolutions. -/
theorem not_tetra_repeat_top :
    ¬ IsCubeOfResolutions (Manifold.Orientation.euclidean 3) fun v : Fin 1 → ZMod 3 =>
      Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkOne (v 0) :=
  fun h => h.carrier_ne (v := fun _ => 1) (w := fun _ => 2)
    (fun e => absurd (congrFun e 0) (by decide)) rfl

/-- The family all of whose links are the model link with the index `2` is not a cube of
resolutions. -/
theorem not_tetra_const :
    ¬ IsCubeOfResolutions (Manifold.Orientation.euclidean 3) fun _ : Fin 1 → ZMod 3 =>
      tetraLinkTwo :=
  fun h => h.carrier_ne (v := fun _ => 0) (w := fun _ => 1)
    (fun e => absurd (congrFun e 0) (by decide)) rfl

/-- The model cube and the right-handed third of a turn about any corner.  Let `R` be the
rotation by the angle `θ = 2π/3` about the unit vector `u = -vⱼ`, which points from a vertex
`vⱼ` of the tetrahedron to the centre, by the right-hand rule: it takes `p` to
`cos θ • p + sin θ • (u × p) + (1 - cos θ) ⟪u, p⟫ • u`.  Inside the closed unit ball the link
with the index `1` of the model cube, `Knot.tetraLinkOne`, is a pair of arcs isotopic to the
picture with the index `2` turned by `R`, the link with the index `0`, `Knot.tetraLinkZero`, to
the picture with the index `1` turned by `R`, and the link with the index `2`,
`Knot.tetraLinkTwo`, to the picture with the index `0` turned by `R`: the turn about any of the
four corners lowers the index by one. -/
theorem tetra_corner (j : Fin 4) (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hR : ∀ p, R p =
      Real.cos (2 * Real.pi / 3) • p +
        Real.sin (2 * Real.pi / 3) •
          WithLp.toLp 2 (crossProduct (WithLp.ofLp (-tetraVertex j)) (WithLp.ofLp p)) +
        ((1 - Real.cos (2 * Real.pi / 3)) * inner ℝ (-tetraVertex j) p) • -tetraVertex j) :
    (IsCubeOfResolutions (Manifold.Orientation.euclidean 3) fun v : Fin 1 → ZMod 3 =>
        Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo (v 0)) ∧
      IsBallIsotopic (R '' skeinPicture 2) (tetraLinkOne.carrier ∩ closedBall 0 1) ∧
      IsBallIsotopic (R '' skeinPicture 1) (tetraLinkZero.carrier ∩ closedBall 0 1) ∧
      IsBallIsotopic (R '' skeinPicture 0) (tetraLinkTwo.carrier ∩ closedBall 0 1) := by
  refine ⟨isCubeOfResolutions_tetra, ?_, ?_, ?_⟩
  · rw [image_skeinPicture_of_rotation j R hR 2, carrier_tetraLinkOne_inter]
    exact isBallIsotopic_image_ballSqueeze (thirdTurn '' tetraEdgePair)
  · rw [image_skeinPicture_of_rotation j R hR 1, carrier_tetraLinkZero_inter]
    exact isBallIsotopic_image_ballSqueeze (thirdTurn '' (thirdTurn '' tetraEdgePair))
  · rw [image_skeinPicture_of_rotation j R hR 0, carrier_tetraLinkTwo_inter]
    exact isBallIsotopic_image_ballSqueeze tetraEdgePair

/-- The pairs of arcs of the model cube and the right-handed quarter turn.  Inside the closed
unit ball the link with the index `2` of the model cube, `Knot.tetraLinkTwo`, is a pair of arcs
isotopic to the edges `v₀v₁`, `v₂v₃`, and the link with the index `1`, `Knot.tetraLinkOne`, to
the edges `v₀v₃`, `v₁v₂`: the four sides of a skew quadrilateral.  The straight segments from the
point `(1 - s) v₀ + s v₁` of the first edge to the point `(1 - s) v₃ + s v₂` of the second sweep
out the twisted rectangle with these four sides, and their midpoints run along its core, from
the midpoint of `v₀v₃` to the midpoint of `v₁v₂`.  The direction `v₃ - v₀` of the first segment,
the direction `v₂ - v₁` of the last and the direction of the core form a positively oriented
frame of `ℝ³`, and the first two are perpendicular. -/
theorem tetra_quarterTurn_two_one :
    (IsCubeOfResolutions (Manifold.Orientation.euclidean 3) fun v : Fin 1 → ZMod 3 =>
        Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo (v 0)) ∧
      IsBallIsotopic
        (segment ℝ (tetraVertex 0) (tetraVertex 1) ∪ segment ℝ (tetraVertex 2) (tetraVertex 3))
        (tetraLinkTwo.carrier ∩ closedBall 0 1) ∧
      IsBallIsotopic
        (segment ℝ (tetraVertex 0) (tetraVertex 3) ∪ segment ℝ (tetraVertex 1) (tetraVertex 2))
        (tetraLinkOne.carrier ∩ closedBall 0 1) ∧
      0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        ![tetraVertex 3 - tetraVertex 0, tetraVertex 2 - tetraVertex 1,
          midpoint ℝ (tetraVertex 1) (tetraVertex 2) -
            midpoint ℝ (tetraVertex 0) (tetraVertex 3)] ∧
      inner ℝ (tetraVertex 3 - tetraVertex 0) (tetraVertex 2 - tetraVertex 1) = 0 := by
  refine ⟨isCubeOfResolutions_tetra, ?_, ?_, det_tetraVertex_quarterTurn_pos⟩
  · rw [carrier_tetraLinkTwo_inter]
    exact isBallIsotopic_image_ballSqueeze tetraEdgePair
  · rw [carrier_tetraLinkOne_inter, ← image_thirdTurn_tetraEdgePair]
    exact isBallIsotopic_image_ballSqueeze _

/-- The pairs of arcs of the model cube and the left-handed quarter turn.  Inside the closed unit
ball the link with the index `1` of the model cube, `Knot.tetraLinkOne`, is a pair of arcs
isotopic to the edges `v₀v₃`, `v₁v₂`, and the link with the index `0`, `Knot.tetraLinkZero`, to
the edges `v₀v₂`, `v₃v₁`: the four sides of a skew quadrilateral.  The straight segments from the
point `(1 - s) v₀ + s v₂` of one edge of the second pair to the point `(1 - s) v₃ + s v₁` of the
other sweep out the twisted rectangle with these four sides, and their midpoints run along its
core, from the midpoint of `v₀v₃` to the midpoint of `v₂v₁`.  The direction `v₃ - v₀` of the
first segment, the direction `v₁ - v₂` of the last and the direction of the core form a
negatively oriented frame of `ℝ³`, and the first two are perpendicular. -/
theorem tetra_quarterTurn_one_zero :
    (IsCubeOfResolutions (Manifold.Orientation.euclidean 3) fun v : Fin 1 → ZMod 3 =>
        Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo (v 0)) ∧
      IsBallIsotopic
        (segment ℝ (tetraVertex 0) (tetraVertex 3) ∪ segment ℝ (tetraVertex 1) (tetraVertex 2))
        (tetraLinkOne.carrier ∩ closedBall 0 1) ∧
      IsBallIsotopic
        (segment ℝ (tetraVertex 0) (tetraVertex 2) ∪ segment ℝ (tetraVertex 3) (tetraVertex 1))
        (tetraLinkZero.carrier ∩ closedBall 0 1) ∧
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
          ![tetraVertex 3 - tetraVertex 0, tetraVertex 1 - tetraVertex 2,
            midpoint ℝ (tetraVertex 2) (tetraVertex 1) -
              midpoint ℝ (tetraVertex 0) (tetraVertex 3)] < 0 ∧
      inner ℝ (tetraVertex 3 - tetraVertex 0) (tetraVertex 1 - tetraVertex 2) = 0 := by
  refine ⟨isCubeOfResolutions_tetra, ?_, ?_, det_tetraVertex_quarterTurn_neg⟩
  · rw [carrier_tetraLinkOne_inter, ← image_thirdTurn_tetraEdgePair]
    exact isBallIsotopic_image_ballSqueeze _
  · rw [carrier_tetraLinkZero_inter, ← image_thirdTurn_image_thirdTurn_tetraEdgePair]
    exact isBallIsotopic_image_ballSqueeze _

/-- The model cube as a crossing with its two smoothings.  Inside the closed unit ball the link
with the index `2` of the model cube, `Knot.tetraLinkTwo`, is a pair of arcs isotopic to the
edges `v₁v₀`, `v₂v₃`.  Directed from `v₁` to `v₀` and from `v₂` to `v₃`, these two edges cross
positively: their directions and the vector from `v₂`, on the second edge, to `v₁`, on the
first, form a positively oriented frame of `ℝ³`.  The link with the index `0`,
`Knot.tetraLinkZero`, is a pair of arcs isotopic to the edge from the tail `v₁` of the first to
the head `v₃` of the second and the edge from the tail `v₂` of the second to the head `v₀` of
the first: the smoothing that respects the directions, which is the 0-smoothing of a positive
crossing.  The link with the index `1`, `Knot.tetraLinkOne`, is a pair of arcs isotopic to the
other smoothing, the edges `v₀v₃`, `v₁v₂`, which join head to head and tail to tail. -/
theorem tetra_crossing :
    (IsCubeOfResolutions (Manifold.Orientation.euclidean 3) fun v : Fin 1 → ZMod 3 =>
        Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo (v 0)) ∧
      IsBallIsotopic
        (segment ℝ (tetraVertex 1) (tetraVertex 0) ∪ segment ℝ (tetraVertex 2) (tetraVertex 3))
        (tetraLinkTwo.carrier ∩ closedBall 0 1) ∧
      0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        ![tetraVertex 0 - tetraVertex 1, tetraVertex 3 - tetraVertex 2,
          tetraVertex 1 - tetraVertex 2] ∧
      IsBallIsotopic
        (segment ℝ (tetraVertex 1) (tetraVertex 3) ∪ segment ℝ (tetraVertex 2) (tetraVertex 0))
        (tetraLinkZero.carrier ∩ closedBall 0 1) ∧
      IsBallIsotopic
        (segment ℝ (tetraVertex 0) (tetraVertex 3) ∪ segment ℝ (tetraVertex 1) (tetraVertex 2))
        (tetraLinkOne.carrier ∩ closedBall 0 1) := by
  refine ⟨isCubeOfResolutions_tetra, ?_, det_tetraVertex_crossing_pos, ?_, ?_⟩
  · rw [segment_symm ℝ (tetraVertex 1), carrier_tetraLinkTwo_inter]
    exact isBallIsotopic_image_ballSqueeze tetraEdgePair
  · rw [segment_symm ℝ (tetraVertex 1), segment_symm ℝ (tetraVertex 2), union_comm,
      carrier_tetraLinkZero_inter, ← image_thirdTurn_image_thirdTurn_tetraEdgePair]
    exact isBallIsotopic_image_ballSqueeze _
  · rw [carrier_tetraLinkOne_inter, ← image_thirdTurn_tetraEdgePair]
    exact isBallIsotopic_image_ballSqueeze _

/-! ### A model cube with two balls -/

/-- A model cube in `ℝ³` with two balls: the unit ball, and the unit ball moved by the
translation by the vector `Knot.tetraShift`, which points from the centre to the vertex `v₀` and
is so long that the model links moved by it stay away from the unit ball and from the model
links.  The link with the indices `(a, b)` is the union of the model link with the index `a` and
of the moved model link with the index `b`, and so has two, three or four components.  In the
first ball it is the pair of arcs with the number `a`, in the second ball the moved pair of arcs
with the number `b`, and outside the two balls the nine links are the same four arcs. -/
theorem tetra_square :
    IsCubeOfResolutions (Manifold.Orientation.euclidean 3) fun v : Fin 2 → ZMod 3 =>
      (Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo (v 0)).append
        ((Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo (v 1)).translate tetraShift)
        (ofTriple_tetra_ne_translate (v 0) (v 1)) :=
  isCubeOfResolutions_tetraSquare

/-- The model cube with two balls in the 3-sphere, a closed oriented 3-manifold. -/
theorem tetra_square_toSphere :
    IsCubeOfResolutions (Manifold.sphereOrientation 3) fun v : Fin 2 → ZMod 3 =>
      ((Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo (v 0)).append
        ((Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo (v 1)).translate tetraShift)
        (ofTriple_tetra_ne_translate (v 0) (v 1))).toSphere :=
  isCubeOfResolutions_tetraSquare.toSphere

/-! ### Nine links in one ball -/

/-- Nine links that are not a cube of resolutions, although the three links on every edge of the
square form an unoriented skein triple: the link with the indices `(a, b)` is the model link with
the index `a + b`.  On every edge these are the three model links in one of their cyclic orders,
and all these skein triples lie in one and the same ball, the unit ball.  In a cube with two
balls the pairs of arcs in the two balls are chosen independently, and the nine links are nine
different sets; here there are only three. -/
theorem not_tetra_sum :
    (∀ (v : Fin 2 → ZMod 3) (i : Fin 2),
      IsUnorientedSkeinTriple (Manifold.Orientation.euclidean 3)
        (Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo
          (Function.update v i 2 0 + Function.update v i 2 1))
        (Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo
          (Function.update v i 1 0 + Function.update v i 1 1))
        (Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo
          (Function.update v i 0 0 + Function.update v i 0 1))) ∧
      ¬ IsCubeOfResolutions (Manifold.Orientation.euclidean 3) fun v : Fin 2 → ZMod 3 =>
        Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo (v 0 + v 1) :=
  ⟨isUnorientedSkeinTriple_tetra_sum,
    fun h => h.carrier_ne (v := ![0, 1]) (w := ![1, 0]) (by decide) rfl⟩

/-- Nine links that do not depend on the second index are not a cube of resolutions: the second
ball has to change the link. -/
theorem not_tetra_fst :
    ¬ IsCubeOfResolutions (Manifold.Orientation.euclidean 3) fun v : Fin 2 → ZMod 3 =>
      Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo (v 0) :=
  fun h => h.carrier_ne (v := ![0, 0]) (w := ![0, 1]) (by decide) rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-! ### One ball and no ball -/

/-- A cube of resolutions with one ball is an unoriented skein triple: the links with the indices
`2`, `1`, `0`, in this order. -/
theorem one_iff {n : (Fin 1 → ZMod 3) → ℕ} {K : ∀ v, Link I M (n v)} :
    IsCubeOfResolutions o K ↔
      IsUnorientedSkeinTriple o (K fun _ => 2) (K fun _ => 1) (K fun _ => 0) :=
  isCubeOfResolutions_one_iff

/-- With no ball, every link is a cube of resolutions. -/
theorem zero {n : (Fin 0 → ZMod 3) → ℕ} (K : ∀ v, Link I M (n v)) : IsCubeOfResolutions o K :=
  isCubeOfResolutions_zero K

/-! ### The links of a cube -/

variable {N : ℕ} {n : (Fin N → ZMod 3) → ℕ} {K : ∀ v, Link I M (n v)}

/-- The three links on an edge of a cube of resolutions form an unoriented skein triple: the
links whose indices are `2`, `1`, `0` at the place `i` and agree with `v` at the other places. -/
theorem isUnorientedSkeinTriple (h : IsCubeOfResolutions o K) (v : Fin N → ZMod 3) (i : Fin N) :
    IsUnorientedSkeinTriple o (K (Function.update v i 2)) (K (Function.update v i 1))
      (K (Function.update v i 0)) :=
  h.isUnorientedSkeinTriple v i

/-- Fixing the index `j` at the first place of a cube of resolutions with `N + 1` balls leaves a
cube of resolutions with `N` balls. -/
theorem face {n : (Fin (N + 1) → ZMod 3) → ℕ} {K : ∀ v, Link I M (n v)}
    (h : IsCubeOfResolutions o K) (j : ZMod 3) :
    IsCubeOfResolutions o fun v : Fin N → ZMod 3 => K (Fin.cons j v) :=
  h.face j

/-- The links at two different vertices of a cube of resolutions are different subsets of the
manifold. -/
theorem carrier_ne (h : IsCubeOfResolutions o K) {v w : Fin N → ZMod 3} (hvw : v ≠ w) :
    (K v).carrier ≠ (K w).carrier :=
  h.carrier_ne hvw

/-- Let `v`, `w` be two vertices of a cube of resolutions, and let the vertices `v'`, `w'` arise
from them by exchanging the indices at some of the places.  Then the union of the links at `v`
and `w` is the union of the links at `v'` and `w'`: what a link is in one ball does not depend
on its indices at the other balls. -/
theorem union_carrier_eq (h : IsCubeOfResolutions o K) {v w v' w' : Fin N → ZMod 3}
    (hvw : ∀ i, (v' i = v i ∧ w' i = w i) ∨ (v' i = w i ∧ w' i = v i)) :
    (K v).carrier ∪ (K w).carrier = (K v').carrier ∪ (K w').carrier :=
  h.union_carrier_eq hvw

/-- A family with at least one ball all of whose links are the same is not a cube of
resolutions. -/
theorem not_const {m : ℕ} (L : Link I M m) :
    ¬ IsCubeOfResolutions o fun _ : Fin (N + 1) → ZMod 3 => L :=
  fun h => h.carrier_ne (v := fun _ => 0) (w := fun _ => 1)
    (fun e => absurd (congrFun e 0) (by decide)) rfl

/-- Cubes of resolutions with at least one ball exist only in manifolds of dimension three. -/
theorem finrank_eq (h : IsCubeOfResolutions o K) (i : Fin N) : Module.finrank ℝ E = 3 :=
  h.finrank_eq i

end CubeOfResolutionsSanity

end Knot
