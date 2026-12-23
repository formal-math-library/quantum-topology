/-
Tests for unoriented skein triples.
-/
import Canon.Knot.UnorientedSkeinTriple
import Canon.Lemmas.Knot.CubeOfResolutions.Family
import Canon.Lemmas.Knot.UnorientedSkeinTriple.Basic
import Canon.Lemmas.Knot.UnorientedSkeinTriple.Boundary
import Canon.Lemmas.Knot.UnorientedSkeinTriple.Corner
import Canon.Lemmas.Knot.UnorientedSkeinTriple.Handedness
import Canon.Lemmas.Knot.UnorientedSkeinTriple.Mirror
import Canon.Lemmas.Knot.UnorientedSkeinTriple.Triple

namespace Knot

namespace UnorientedSkeinTripleSanity

open Set Metric

open scoped Manifold ContDiff

/-! ### A model triple -/

/-- A model triple in `ℝ³`, in the unit ball.  Outside the ball the three links are two arcs,
from the vertex `v₀` to the vertex `v₁` and from `v₂` to `v₃`.  Inside the ball the link
`Knot.tetraLinkTwo` joins `v₀` to `v₁` and `v₂` to `v₃`, and so has two components; the knot
`Knot.tetraLinkOne` joins `v₀` to `v₃` and `v₁` to `v₂`; the knot `Knot.tetraLinkZero` joins
`v₀` to `v₂` and `v₃` to `v₁`. -/
theorem tetra :
    IsUnorientedSkeinTriple (Manifold.Orientation.euclidean 3) tetraLinkTwo tetraLinkOne
      tetraLinkZero :=
  isUnorientedSkeinTriple_tetra

/-- The model triple is an unoriented skein triple, and its three links take the three pictures
in their places.  Inside the closed unit ball the link `Knot.tetraLinkTwo` is a pair of arcs
isotopic to the straight edges `v₀v₁`, `v₂v₃`, the knot `Knot.tetraLinkOne` to the edges `v₀v₃`,
`v₁v₂` and the knot `Knot.tetraLinkZero` to the edges `v₀v₂`, `v₃v₁`; and these pairs of arcs
are isotopic to the pictures with the indices `2`, `1` and `0`. -/
theorem tetra_pictures :
    IsUnorientedSkeinTriple (Manifold.Orientation.euclidean 3) tetraLinkTwo tetraLinkOne
        tetraLinkZero ∧
      IsBallIsotopic
        (segment ℝ (tetraVertex 0) (tetraVertex 1) ∪ segment ℝ (tetraVertex 2) (tetraVertex 3))
        (tetraLinkTwo.carrier ∩ closedBall 0 1) ∧
      IsBallIsotopic
        (segment ℝ (tetraVertex 0) (tetraVertex 3) ∪ segment ℝ (tetraVertex 1) (tetraVertex 2))
        (tetraLinkOne.carrier ∩ closedBall 0 1) ∧
      IsBallIsotopic
        (segment ℝ (tetraVertex 0) (tetraVertex 2) ∪ segment ℝ (tetraVertex 3) (tetraVertex 1))
        (tetraLinkZero.carrier ∩ closedBall 0 1) ∧
      IsBallIsotopic (skeinPicture 2) (tetraLinkTwo.carrier ∩ closedBall 0 1) ∧
      IsBallIsotopic (skeinPicture 1) (tetraLinkOne.carrier ∩ closedBall 0 1) ∧
      IsBallIsotopic (skeinPicture 0) (tetraLinkZero.carrier ∩ closedBall 0 1) := by
  refine ⟨isUnorientedSkeinTriple_tetra, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [carrier_tetraLinkTwo_inter]
    exact isBallIsotopic_image_ballSqueeze tetraEdgePair
  · rw [carrier_tetraLinkOne_inter, ← image_thirdTurn_tetraEdgePair]
    exact isBallIsotopic_image_ballSqueeze _
  · rw [carrier_tetraLinkZero_inter, ← image_thirdTurn_image_thirdTurn_tetraEdgePair]
    exact isBallIsotopic_image_ballSqueeze _
  · rw [carrier_tetraLinkTwo_inter]
    exact isBallIsotopic_image_ballSqueeze tetraEdgePair
  · rw [carrier_tetraLinkOne_inter]
    exact isBallIsotopic_image_ballSqueeze (thirdTurn '' tetraEdgePair)
  · rw [carrier_tetraLinkZero_inter]
    exact isBallIsotopic_image_ballSqueeze (thirdTurn '' (thirdTurn '' tetraEdgePair))

/-- The model triple and the right-handed third of a turn about any corner.  Let `R` be the
rotation by the angle `θ = 2π/3` about the unit vector `u = -vⱼ`, which points from a vertex
`vⱼ` of the tetrahedron to the centre, by the right-hand rule: it takes `p` to
`cos θ • p + sin θ • (u × p) + (1 - cos θ) ⟪u, p⟫ • u`.  Inside the closed unit ball the knot
`Knot.tetraLinkOne` is a pair of arcs isotopic to the picture with the index `2` turned by `R`,
the knot `Knot.tetraLinkZero` to the picture with the index `1` turned by `R`, and the link
`Knot.tetraLinkTwo` to the picture with the index `0` turned by `R`. -/
theorem tetra_corner (j : Fin 4) (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hR : ∀ p, R p =
      Real.cos (2 * Real.pi / 3) • p +
        Real.sin (2 * Real.pi / 3) •
          WithLp.toLp 2 (crossProduct (WithLp.ofLp (-tetraVertex j)) (WithLp.ofLp p)) +
        ((1 - Real.cos (2 * Real.pi / 3)) * inner ℝ (-tetraVertex j) p) • -tetraVertex j) :
    IsUnorientedSkeinTriple (Manifold.Orientation.euclidean 3) tetraLinkTwo tetraLinkOne
        tetraLinkZero ∧
      IsBallIsotopic (R '' skeinPicture 2) (tetraLinkOne.carrier ∩ closedBall 0 1) ∧
      IsBallIsotopic (R '' skeinPicture 1) (tetraLinkZero.carrier ∩ closedBall 0 1) ∧
      IsBallIsotopic (R '' skeinPicture 0) (tetraLinkTwo.carrier ∩ closedBall 0 1) := by
  obtain ⟨h, -, -, -, h₂, h₁, h₀⟩ := tetra_pictures
  refine ⟨h, ?_, ?_, ?_⟩
  · rw [image_skeinPicture_of_rotation j R hR 2]
    exact h₁
  · rw [image_skeinPicture_of_rotation j R hR 1]
    exact h₀
  · rw [image_skeinPicture_of_rotation j R hR 0]
    exact h₂

/-- The twisted rectangle between the first two links of the model triple makes a right-handed
quarter turn.  Inside the closed unit ball the link `Knot.tetraLinkTwo` is a pair of arcs
isotopic to the edges `v₀v₁`, `v₂v₃` and the knot `Knot.tetraLinkOne` to the edges `v₀v₃`,
`v₁v₂`: the four sides of a skew quadrilateral.  The straight segments from the point
`(1 - s) v₀ + s v₁` of the first edge to the point `(1 - s) v₃ + s v₂` of the second sweep out
the twisted rectangle with these four sides, and their midpoints run along its core, from the
midpoint of `v₀v₃` to the midpoint of `v₁v₂`.  The direction `v₃ - v₀` of the first segment, the
direction `v₂ - v₁` of the last and the direction of the core form a positively oriented frame
of `ℝ³`, and the first two are perpendicular. -/
theorem tetra_quarterTurn_two_one :
    IsUnorientedSkeinTriple (Manifold.Orientation.euclidean 3) tetraLinkTwo tetraLinkOne
        tetraLinkZero ∧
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
      inner ℝ (tetraVertex 3 - tetraVertex 0) (tetraVertex 2 - tetraVertex 1) = 0 :=
  ⟨tetra_pictures.1, tetra_pictures.2.1, tetra_pictures.2.2.1, det_tetraVertex_quarterTurn_pos⟩

/-- The twisted rectangle between the last two links of the model triple makes a left-handed
quarter turn.  Inside the closed unit ball the knot `Knot.tetraLinkOne` is a pair of arcs
isotopic to the edges `v₀v₃`, `v₁v₂` and the knot `Knot.tetraLinkZero` to the edges `v₀v₂`,
`v₃v₁`: the four sides of a skew quadrilateral.  The straight segments from the point
`(1 - s) v₀ + s v₂` of one edge of the second pair to the point `(1 - s) v₃ + s v₁` of the other
sweep out the twisted rectangle with these four sides, and their midpoints run along its core,
from the midpoint of `v₀v₃` to the midpoint of `v₂v₁`.  The direction `v₃ - v₀` of the first
segment, the direction `v₁ - v₂` of the last and the direction of the core form a negatively
oriented frame of `ℝ³`, and the first two are perpendicular. -/
theorem tetra_quarterTurn_one_zero :
    IsUnorientedSkeinTriple (Manifold.Orientation.euclidean 3) tetraLinkTwo tetraLinkOne
        tetraLinkZero ∧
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
      inner ℝ (tetraVertex 3 - tetraVertex 0) (tetraVertex 1 - tetraVertex 2) = 0 :=
  ⟨tetra_pictures.1, tetra_pictures.2.2.1, tetra_pictures.2.2.2.1,
    det_tetraVertex_quarterTurn_neg⟩

/-- The model triple as a crossing with its two smoothings.  Inside the closed unit ball the link
`Knot.tetraLinkTwo` is a pair of arcs isotopic to the edges `v₁v₀`, `v₂v₃`.  Directed from `v₁`
to `v₀` and from `v₂` to `v₃`, these two edges cross positively: their directions and the vector
from `v₂`, on the second edge, to `v₁`, on the first, form a positively oriented frame of `ℝ³`.
The knot `Knot.tetraLinkZero` is a pair of arcs isotopic to the edge from the tail `v₁` of the
first to the head `v₃` of the second and the edge from the tail `v₂` of the second to the head
`v₀` of the first: the smoothing that respects the directions, which is the 0-smoothing of a
positive crossing.  The knot `Knot.tetraLinkOne` is a pair of arcs isotopic to the other
smoothing, the edges `v₀v₃`, `v₁v₂`, which join head to head and tail to tail. -/
theorem tetra_crossing :
    IsUnorientedSkeinTriple (Manifold.Orientation.euclidean 3) tetraLinkTwo tetraLinkOne
        tetraLinkZero ∧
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
  refine ⟨tetra_pictures.1, ?_, det_tetraVertex_crossing_pos, ?_, tetra_pictures.2.2.1⟩
  · rw [segment_symm ℝ (tetraVertex 1)]
    exact tetra_pictures.2.1
  · rw [segment_symm ℝ (tetraVertex 1), segment_symm ℝ (tetraVertex 2), union_comm]
    exact tetra_pictures.2.2.2.1

/-- The model triple in the 3-sphere, a closed oriented 3-manifold. -/
theorem tetra_toSphere :
    IsUnorientedSkeinTriple (Manifold.sphereOrientation 3) tetraLinkTwo.toSphere
      tetraLinkOne.toSphere tetraLinkZero.toSphere :=
  isUnorientedSkeinTriple_tetra_toSphere

/-- The inverse stereographic projection carries every unoriented skein triple of `ℝ³` to an
unoriented skein triple of the 3-sphere. -/
theorem toSphere {n₂ n₁ n₀ : ℕ} {K₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₂}
    {K₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁} {K₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀}
    (h : IsUnorientedSkeinTriple (Manifold.Orientation.euclidean 3) K₂ K₁ K₀) :
    IsUnorientedSkeinTriple (Manifold.sphereOrientation 3) K₂.toSphere K₁.toSphere K₀.toSphere :=
  h.toSphere

/-- The first two links of the model triple, with the second one repeated, do not form an
unoriented skein triple. -/
theorem not_tetra_repeat :
    ¬ IsUnorientedSkeinTriple (Manifold.Orientation.euclidean 3) tetraLinkTwo tetraLinkOne
      tetraLinkOne :=
  fun h => h.rotate.carrier_ne rfl

/-- The model triple with its first link in the place of the second is not an unoriented skein
triple. -/
theorem not_tetra_repeat_first :
    ¬ IsUnorientedSkeinTriple (Manifold.Orientation.euclidean 3) tetraLinkTwo tetraLinkTwo
      tetraLinkZero :=
  fun h => h.carrier_ne rfl

/-- The model triple with its first link in the place of the third is not an unoriented skein
triple. -/
theorem not_tetra_repeat_outer :
    ¬ IsUnorientedSkeinTriple (Manifold.Orientation.euclidean 3) tetraLinkTwo tetraLinkOne
      tetraLinkTwo :=
  fun h => h.rotate.rotate.carrier_ne rfl

/-- The model triple with its third link in the place of the first is not an unoriented skein
triple. -/
theorem not_tetra_repeat_zero :
    ¬ IsUnorientedSkeinTriple (Manifold.Orientation.euclidean 3) tetraLinkZero tetraLinkOne
      tetraLinkZero :=
  fun h => h.rotate.rotate.carrier_ne rfl

/-- The first link of the model triple taken three times is not an unoriented skein triple. -/
theorem not_tetra_self :
    ¬ IsUnorientedSkeinTriple (Manifold.Orientation.euclidean 3) tetraLinkTwo tetraLinkTwo
      tetraLinkTwo :=
  fun h => h.carrier_ne rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n₂ n₁ n₀ : ℕ} {o : Manifold.Orientation I M} {K₂ : Link I M n₂}
  {K₁ : Link I M n₁} {K₀ : Link I M n₀}

/-! ### The three links and the ball -/

/-- Three links that are the same outside an oriented coordinate ball and meet the ball in the
images of the straight edges `v₀v₁` and `v₂v₃` for `K₂`, `v₀v₃` and `v₁v₂` for `K₁`, `v₀v₂` and
`v₃v₁` for `K₀`, form an unoriented skein triple. -/
theorem of_segment {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : Skein.IsOrientedBall o φ)
    (e₂ : K₂.carrier ∩ φ '' closedBall 0 1 = φ '' (segment ℝ (tetraVertex 0) (tetraVertex 1) ∪
      segment ℝ (tetraVertex 2) (tetraVertex 3)))
    (e₁ : K₁.carrier ∩ φ '' closedBall 0 1 = φ '' (segment ℝ (tetraVertex 0) (tetraVertex 3) ∪
      segment ℝ (tetraVertex 1) (tetraVertex 2)))
    (e₀ : K₀.carrier ∩ φ '' closedBall 0 1 = φ '' (segment ℝ (tetraVertex 0) (tetraVertex 2) ∪
      segment ℝ (tetraVertex 3) (tetraVertex 1)))
    (d₁ : K₁.carrier \ φ '' closedBall 0 1 = K₂.carrier \ φ '' closedBall 0 1)
    (d₀ : K₀.carrier \ φ '' closedBall 0 1 = K₂.carrier \ φ '' closedBall 0 1) :
    IsUnorientedSkeinTriple o K₂ K₁ K₀ :=
  isUnorientedSkeinTriple_of_segment hφ e₂ e₁ e₀ d₁ d₀

/-- The orientation of the ball decides the cyclic order.  Three links that are the same outside
a coordinate ball which is oriented for the reversed orientation of the manifold, and meet the
ball in the images of the straight edges `v₀v₁` and `v₂v₃` for `K₂`, `v₀v₃` and `v₁v₂` for `K₁`,
`v₀v₂` and `v₃v₁` for `K₀`, form an unoriented skein triple in the other cyclic order:
`(K₂, K₀, K₁)`. -/
theorem of_segment_neg {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : Skein.IsOrientedBall (-o) φ)
    (e₂ : K₂.carrier ∩ φ '' closedBall 0 1 = φ '' (segment ℝ (tetraVertex 0) (tetraVertex 1) ∪
      segment ℝ (tetraVertex 2) (tetraVertex 3)))
    (e₁ : K₁.carrier ∩ φ '' closedBall 0 1 = φ '' (segment ℝ (tetraVertex 0) (tetraVertex 3) ∪
      segment ℝ (tetraVertex 1) (tetraVertex 2)))
    (e₀ : K₀.carrier ∩ φ '' closedBall 0 1 = φ '' (segment ℝ (tetraVertex 0) (tetraVertex 2) ∪
      segment ℝ (tetraVertex 3) (tetraVertex 1)))
    (d₁ : K₁.carrier \ φ '' closedBall 0 1 = K₂.carrier \ φ '' closedBall 0 1)
    (d₀ : K₀.carrier \ φ '' closedBall 0 1 = K₂.carrier \ φ '' closedBall 0 1) :
    IsUnorientedSkeinTriple o K₂ K₀ K₁ :=
  isUnorientedSkeinTriple_neg_iff.1 (isUnorientedSkeinTriple_of_segment hφ e₂ e₁ e₀ d₁ d₀)

/-- The three links of an unoriented skein triple are three different subsets of the manifold:
they pair the four points in three different ways. -/
theorem carrier_pairwise_ne (h : IsUnorientedSkeinTriple o K₂ K₁ K₀) :
    K₂.carrier ≠ K₁.carrier ∧ K₁.carrier ≠ K₀.carrier ∧ K₀.carrier ≠ K₂.carrier :=
  h.carrier_pairwise_ne

/-- No link forms an unoriented skein triple with itself. -/
theorem not_self {n : ℕ} (K : Link I M n) : ¬ IsUnorientedSkeinTriple o K K K :=
  fun h => h.carrier_ne rfl

/-- The three links of an unoriented skein triple have four different points in common. -/
theorem exists_common_points (h : IsUnorientedSkeinTriple o K₂ K₁ K₀) :
    ∃ p : Fin 4 → M, Function.Injective p ∧
      ∀ k, p k ∈ K₂.carrier ∧ p k ∈ K₁.carrier ∧ p k ∈ K₀.carrier :=
  h.exists_common_points

/-- There is an oriented coordinate ball on whose boundary sphere each of the three links has
exactly the images of the four vertices of the tetrahedron, and outside of which the three links
are the same. -/
theorem exists_inter_sphere (h : IsUnorientedSkeinTriple o K₂ K₁ K₀) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → M, Skein.IsOrientedBall o φ ∧
      K₂.carrier ∩ φ '' sphere 0 1 = φ '' range tetraVertex ∧
      K₁.carrier ∩ φ '' sphere 0 1 = φ '' range tetraVertex ∧
      K₀.carrier ∩ φ '' sphere 0 1 = φ '' range tetraVertex ∧
      K₁.carrier \ φ '' closedBall 0 1 = K₂.carrier \ φ '' closedBall 0 1 ∧
      K₀.carrier \ φ '' closedBall 0 1 = K₂.carrier \ φ '' closedBall 0 1 :=
  h.exists_inter_sphere

/-- Unoriented skein triples exist only in manifolds of dimension three. -/
theorem finrank_eq (h : IsUnorientedSkeinTriple o K₂ K₁ K₀) : Module.finrank ℝ E = 3 :=
  h.finrank_eq

/-! ### The cyclic order -/

/-- The indices may be read modulo `3`: the triple `(K₁, K₀, K₂)` is an unoriented skein triple
exactly when `(K₂, K₁, K₀)` is. -/
theorem rotate_iff :
    IsUnorientedSkeinTriple o K₁ K₀ K₂ ↔ IsUnorientedSkeinTriple o K₂ K₁ K₀ :=
  ⟨fun h => h.rotate.rotate, fun h => h.rotate⟩

/-- The family with the period `3`.  Let `Kᵢ`, for `i` modulo `3`, be the link among `K₀`, `K₁`,
`K₂` with this index (`Knot.Link.ofTriple`).  Then for every `i` the triple
`(Kᵢ₊₂, Kᵢ₊₁, Kᵢ)` is an unoriented skein triple exactly when `(K₂, K₁, K₀)` is. -/
theorem periodic (i : ZMod 3) :
    IsUnorientedSkeinTriple o (Link.ofTriple K₀ K₁ K₂ (i + 2)) (Link.ofTriple K₀ K₁ K₂ (i + 1))
        (Link.ofTriple K₀ K₁ K₂ i) ↔
      IsUnorientedSkeinTriple o K₂ K₁ K₀ := by
  fin_cases i
  · exact Iff.rfl
  · exact ⟨fun h => h.rotate, fun h => h.rotate.rotate⟩
  · exact ⟨fun h => h.rotate.rotate, fun h => h.rotate⟩

/-- The cyclic order depends on the orientation of the manifold: for the reversed orientation the
triple `(K₂, K₁, K₀)` is an unoriented skein triple exactly when `(K₂, K₀, K₁)` is one for the
given orientation. -/
theorem neg_iff :
    IsUnorientedSkeinTriple (-o) K₂ K₁ K₀ ↔ IsUnorientedSkeinTriple o K₂ K₀ K₁ :=
  isUnorientedSkeinTriple_neg_iff

/-! ### The three pictures -/

/-- The three pictures: the pair of edges `v₀v₁`, `v₂v₃` for `K₂`, the pair `v₀v₃`, `v₁v₂` for
`K₁` and the pair `v₀v₂`, `v₃v₁` for `K₀`. -/
theorem skeinPicture_eq_segment :
    skeinPicture 2 =
        segment ℝ (tetraVertex 0) (tetraVertex 1) ∪ segment ℝ (tetraVertex 2) (tetraVertex 3) ∧
      skeinPicture 1 =
        segment ℝ (tetraVertex 0) (tetraVertex 3) ∪ segment ℝ (tetraVertex 1) (tetraVertex 2) ∧
      skeinPicture 0 =
        segment ℝ (tetraVertex 0) (tetraVertex 2) ∪ segment ℝ (tetraVertex 3) (tetraVertex 1) :=
  Knot.skeinPicture_eq_segment

/-- The third of a turn takes the picture of the link with the index `i` to the picture of the
link with the index `i - 1`, the indices being read modulo `3`. -/
theorem image_thirdTurn_skeinPicture (i : ZMod 3) :
    thirdTurn '' skeinPicture i = skeinPicture (i - 1) :=
  Knot.image_thirdTurn_skeinPicture i

/-- Two of the three pictures are isotopic in the ball only when they have the same index. -/
theorem isBallIsotopic_skeinPicture_iff {i j : ZMod 3} :
    IsBallIsotopic (skeinPicture i) (skeinPicture j) ↔ i = j :=
  Knot.isBallIsotopic_skeinPicture_iff

/-! ### The tetrahedron and the handedness of the third of a turn -/

/-- The tetrahedron is regular and inscribed in the unit sphere. -/
theorem tetraVertex_regular :
    (∀ k, ‖tetraVertex k‖ = 1) ∧ ∀ j k, j ≠ k → dist (tetraVertex j) (tetraVertex k) = √(8 / 3) :=
  ⟨norm_tetraVertex, fun _ _ h => dist_tetraVertex h⟩

/-- The third of a turn fixes the vertex `v₀` and takes `v₁` to `v₃`, `v₃` to `v₂` and `v₂` to
`v₁`; it has determinant `1`. -/
theorem thirdTurn_tetraVertex :
    thirdTurn (tetraVertex 0) = tetraVertex 0 ∧ thirdTurn (tetraVertex 1) = tetraVertex 3 ∧
      thirdTurn (tetraVertex 3) = tetraVertex 2 ∧ thirdTurn (tetraVertex 2) = tetraVertex 1 ∧
      LinearMap.det (thirdTurn.toLinearEquiv :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 1 :=
  ⟨thirdTurn_tetraVertex_zero, thirdTurn_tetraVertex_one, thirdTurn_tetraVertex_three,
    thirdTurn_tetraVertex_two, det_thirdTurn⟩

/-- The third of a turn is right-handed for the axis that points from the vertex `v₀` to the
centre: it is the rotation by the angle `θ = 2π/3` about the unit vector `u = -v₀` by the
right-hand rule, which takes `p` to `cos θ • p + sin θ • (u × p) + (1 - cos θ) ⟪u, p⟫ • u`. -/
theorem thirdTurn_eq_rotation (p : EuclideanSpace ℝ (Fin 3)) :
    thirdTurn p =
      Real.cos (2 * Real.pi / 3) • p +
        Real.sin (2 * Real.pi / 3) •
          WithLp.toLp 2 (crossProduct (WithLp.ofLp (-tetraVertex 0)) (WithLp.ofLp p)) +
        ((1 - Real.cos (2 * Real.pi / 3)) * inner ℝ (-tetraVertex 0) p) • -tetraVertex 0 :=
  Knot.thirdTurn_eq_rotation p

/-- The cyclic order does not depend on the corner.  Let `R` be the right-handed third of a turn
about the axis from any vertex `vⱼ` of the tetrahedron to the centre: the rotation by the angle
`θ = 2π/3` about the unit vector `u = -vⱼ`, which takes `p` to
`cos θ • p + sin θ • (u × p) + (1 - cos θ) ⟪u, p⟫ • u`.  Then `R` takes the picture of the link
with the index `i` to the picture of the link with the index `i - 1`. -/
theorem corner (j : Fin 4) (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hR : ∀ p, R p =
      Real.cos (2 * Real.pi / 3) • p +
        Real.sin (2 * Real.pi / 3) •
          WithLp.toLp 2 (crossProduct (WithLp.ofLp (-tetraVertex j)) (WithLp.ofLp p)) +
        ((1 - Real.cos (2 * Real.pi / 3)) * inner ℝ (-tetraVertex j) p) • -tetraVertex j)
    (i : ZMod 3) : R '' skeinPicture i = skeinPicture (i - 1) :=
  image_skeinPicture_of_rotation j R hR i

/-- The twisted rectangle between the pictures of `K₂` and `K₁` makes a right-handed quarter
turn.  The straight segments from the point `(1 - s) v₀ + s v₁` of one edge of `K₂` to the point
`(1 - s) v₃ + s v₂` of the other sweep out a rectangle whose other two sides are the edges
`v₀v₃`, `v₁v₂` of `K₁`.  Their midpoints run along the core, from the midpoint of `v₀v₃` to the
midpoint of `v₁v₂`.  The direction `v₃ - v₀` of the first segment, the direction `v₂ - v₁` of
the last and the direction of the core form a positively oriented frame of `ℝ³`, and the first
two are perpendicular. -/
theorem quarterTurn_two_one :
    0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        ![tetraVertex 3 - tetraVertex 0, tetraVertex 2 - tetraVertex 1,
          midpoint ℝ (tetraVertex 1) (tetraVertex 2) -
            midpoint ℝ (tetraVertex 0) (tetraVertex 3)] ∧
      inner ℝ (tetraVertex 3 - tetraVertex 0) (tetraVertex 2 - tetraVertex 1) = 0 :=
  det_tetraVertex_quarterTurn_pos

/-- The twisted rectangle between the pictures of `K₁` and `K₀` makes a left-handed quarter turn
along the same core.  The straight segments from the point `(1 - s) v₀ + s v₂` of one edge of
`K₀` to the point `(1 - s) v₃ + s v₁` of the other sweep out a rectangle whose other two sides
are the edges `v₀v₃`, `v₂v₁` of `K₁`.  The direction `v₃ - v₀` of the first segment, the
direction `v₁ - v₂` of the last and the direction of the core, from the midpoint of `v₀v₃` to
the midpoint of `v₂v₁`, form a negatively oriented frame, and the first two are perpendicular. -/
theorem quarterTurn_one_zero :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        ![tetraVertex 3 - tetraVertex 0, tetraVertex 1 - tetraVertex 2,
          midpoint ℝ (tetraVertex 2) (tetraVertex 1) -
            midpoint ℝ (tetraVertex 0) (tetraVertex 3)] < 0 ∧
      inner ℝ (tetraVertex 3 - tetraVertex 0) (tetraVertex 1 - tetraVertex 2) = 0 :=
  det_tetraVertex_quarterTurn_neg

/-- The picture of `K₀` is the smoothing of a positive crossing that respects the directions.
The edges of the picture of `K₂`, directed from `v₁` to `v₀` and from `v₂` to `v₃`, cross
positively: the two directions and the vector from `v₂`, on the second edge, to `v₁`, on the
first, form a positively oriented frame.  The picture of `K₀` is the edge from the tail `v₁` of
the first to the head `v₃` of the second with the edge from the tail `v₂` of the second to the
head `v₀` of the first. -/
theorem crossing :
    0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        ![tetraVertex 0 - tetraVertex 1, tetraVertex 3 - tetraVertex 2,
          tetraVertex 1 - tetraVertex 2] ∧
      skeinPicture 0 =
        segment ℝ (tetraVertex 1) (tetraVertex 3) ∪ segment ℝ (tetraVertex 2) (tetraVertex 0) :=
  ⟨det_tetraVertex_crossing_pos, skeinPicture_zero_eq_segment⟩

end UnorientedSkeinTripleSanity

end Knot
