/-
Tests for piecewise linear knots in the 3-sphere and piecewise linear ambient isotopy.
-/
import Canon.Knot.PiecewiseLinear
import Canon.Knot.Ambient
import Canon.Topology.OrientationPreserving
import Canon.Lemmas.Topology.SphereIsotopyOrientation
import Canon.Lemmas.PiecewiseLinear.CubeKnots
import Canon.Lemmas.PiecewiseLinear.Push
import Canon.Lemmas.PiecewiseLinear.CubeInverse
import Canon.Lemmas.PiecewiseLinear.CubeTrefoil
import Canon.Lemmas.PiecewiseLinear.CubeSymmetry
import Canon.Lemmas.Knot.PolygonTube
import Canon.Lemmas.Knot.TameOfTube

/-!
# Tests for `Knot.IsPiecewiseLinearKnot` and `Knot.PLAmbientIsotopic`

The radial projection to the cube: values, and the fact that it is a continuous bijection of the
round sphere onto the boundary of the cube.

Piecewise linear knots: the great circle `x₂ = x₃ = 0` is one, and so are the subset over a hexagon
in a facet of the cube drawn after the trefoil knot and the subset over a polygon with twenty
vertices on the torus `∂[-1, 1]² × ∂[-1, 1]²`, a trefoil knot; the subsets of the sphere over the
simple closed polygons of the boundary of the cube are exactly the piecewise linear knots; such a
knot is a simple closed curve and has a regular tubular neighbourhood; the empty
set, a point and the round circle `x₀ = 4/5`, `x₃ = 0` are not piecewise linear knots.  The notion
does not depend on the cube: the piecewise linear knots are the central projections of the
polygonal knots of `ℝ⁴`, and the rotations of the sphere preserve them.

Piecewise linear ambient isotopy: it is an equivalence relation (the inverse of a piecewise linear
homeomorphism of the sphere is piecewise linear); the isotopy may be taken to start at the
identity; the symmetries of the cube, which permute the coordinates and change their signs,
preserve it; a push moves a small square knot around the point `(0, 0, 0, 1)` onto a different one;
it implies ambient isotopy and coarse equivalence; it relates piecewise linear knots to piecewise
linear knots only, so the great circle is not isotopic to the round circle `x₀ = 4/5`, `x₃ = 0`;
the empty set is isotopic to nothing else, and the great circle is not isotopic to the union of two
great circles, the Hopf link; the trefoil knot with twenty vertices is knotted: it is not isotopic
to the great circle.
-/

namespace Knot

open Metric

/-- Value. The projection to the cube divides the coordinate vector by its maximum norm. -/
theorem cubeProjection_eq_smul (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    cubeProjection x = ‖(x : EuclideanSpace ℝ (Fin 4)).ofLp‖⁻¹ •
      (x : EuclideanSpace ℝ (Fin 4)).ofLp :=
  cubeNormalize_eq _

/-- Value. The point `(3/5, 4/5, 0, 0)` of the sphere projects to the point `(3/4, 1, 0, 0)` of
the boundary of the cube. -/
theorem cubeProjection_of_eq (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hx : (x : EuclideanSpace ℝ (Fin 4)) = WithLp.toLp 2 ![3 / 5, 4 / 5, 0, 0]) :
    cubeProjection x = ![3 / 4, 1, 0, 0] := by
  funext i
  fin_cases i <;> simp [cubeProjection, hx] <;> norm_num

/-- Property. The projection of a point of the sphere lies on the boundary of the cube: its
largest coordinate has absolute value `1`. -/
theorem norm_cubeProjection (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ‖cubeProjection x‖ = 1 :=
  norm_cubeNormalize_coe x

/-- Property. The projection to the cube is injective. -/
theorem injective_cubeProjection : Function.Injective cubeProjection :=
  injective_cubeNormalize_coe

/-- Property. The projection to the cube maps the sphere onto the boundary of the cube. -/
theorem range_cubeProjection : Set.range cubeProjection = sphere (0 : Fin 4 → ℝ) 1 :=
  range_cubeNormalize_coe

/-- Property. The projection to the cube is continuous. -/
theorem continuous_cubeProjection : Continuous cubeProjection :=
  continuous_cubeNormalize_coe

/-- Example. The great circle `x₂ = x₃ = 0` of the `3`-sphere is a piecewise linear knot: its
projection is the square with vertices `(±1, ±1, 0, 0)`. -/
theorem isPiecewiseLinearKnot_greatCircle :
    IsPiecewiseLinearKnot
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 0 ∧ x.1 3 = 0} := by
  have h := isPolygonal_cubeSquare
  rw [← image_cubeNormalize_greatCircle] at h
  exact h

/-- Property. The subset of the sphere over a subset `P` of the boundary of the cube is a
piecewise linear knot exactly when `P` is a polygonal knot. -/
theorem isPiecewiseLinearKnot_preimage_iff {P : Set (Fin 4 → ℝ)}
    (hP : P ⊆ sphere (0 : Fin 4 → ℝ) 1) :
    IsPiecewiseLinearKnot (cubeProjection ⁻¹' P) ↔ IsPolygonal P := by
  have h : cubeProjection '' (cubeProjection ⁻¹' P) = P :=
    image_cubeNormalize_preimage hP
  rw [IsPiecewiseLinearKnot, h]

/-- Property. The piecewise linear knots do not depend on the cube: a subset `K` of the
`3`-sphere is a piecewise linear knot exactly when it is the central projection of a polygonal
knot `P` of Euclidean `4`-space that misses the origin and on which the central projection
`y ↦ y / ‖y‖` is injective.  (The central projection of a straight segment is an arc of a great
circle.) -/
theorem isPiecewiseLinearKnot_iff_exists_polygonal
    {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} :
    IsPiecewiseLinearKnot K ↔
      ∃ P : Set (EuclideanSpace ℝ (Fin 4)), IsPolygonal P ∧
        (0 : EuclideanSpace ℝ (Fin 4)) ∉ P ∧
        Set.InjOn (fun y : EuclideanSpace ℝ (Fin 4) => ‖y‖⁻¹ • y) P ∧
        Subtype.val '' K = (fun y : EuclideanSpace ℝ (Fin 4) => ‖y‖⁻¹ • y) '' P :=
  isPolygonal_image_cubeNormalize_iff

/-- Property. The rotations and reflections of the `3`-sphere carry piecewise linear knots to
piecewise linear knots, although they do not preserve the cube. -/
theorem IsPiecewiseLinearKnot.image_linearIsometryEquiv
    {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : IsPiecewiseLinearKnot K)
    (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :
    IsPiecewiseLinearKnot {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      ∃ y ∈ K, (x : EuclideanSpace ℝ (Fin 4)) = R y} :=
  isPolygonal_image_cubeNormalize_linearIsometryEquiv h R

/-- Property. A piecewise linear knot is a simple closed curve in the `3`-sphere. -/
theorem IsPiecewiseLinearKnot.isSimpleClosedCurve
    {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : IsPiecewiseLinearKnot K) :
    Surface.IsSimpleClosedCurve K :=
  isSimpleClosedCurve_of_image_cubeNormalize (IsPolygonal.isSimpleClosedCurve h)

/-- Property. A piecewise linear knot is a connected subset of the `3`-sphere: it has one
component. -/
theorem IsPiecewiseLinearKnot.isConnected
    {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : IsPiecewiseLinearKnot K) :
    IsConnected K := by
  obtain ⟨γ, hγ, rfl⟩ := h.isSimpleClosedCurve
  exact isConnected_range hγ.continuous

/-- Property. A piecewise linear knot is a compact subset of the `3`-sphere. -/
theorem IsPiecewiseLinearKnot.isCompact
    {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : IsPiecewiseLinearKnot K) :
    IsCompact K := by
  obtain ⟨γ, hγ, rfl⟩ := h.isSimpleClosedCurve
  exact isCompact_range hγ.continuous

/-- Property. A piecewise linear knot has a regular tubular neighbourhood, as the source remarks
after its definition: some embedding of the solid torus `S¹ × D²`, with `D²` the closed unit disc
of the complex plane, into the `3`-sphere maps the core circle `S¹ × {0}` onto the knot, and its
image is a neighbourhood of the knot. -/
theorem IsPiecewiseLinearKnot.exists_isEmbedding_solidTorus
    {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : IsPiecewiseLinearKnot K) :
    ∃ ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Topology.IsEmbedding ν ∧ ν '' {p | (p.2 : ℂ) = 0} = K ∧ Set.range ν ∈ nhdsSet K := by
  obtain ⟨n, v, hinj, himg⟩ := h
  have hK : roundNormalize '' (cubeProjection '' K) = K := by
    rw [Set.image_image]
    exact (Set.image_congr fun x _ => roundNormalize_cubeNormalize_coe x).trans (Set.image_id K)
  obtain ⟨ν, hc, hi, hν⟩ := exists_solidTorus_of_closedPolygon_sphere v (polygonPath v)
    (fun _ _ => rfl) hinj (fun p hp => by
      obtain ⟨x, -, hx⟩ : polygonPath v p ∈ cubeProjection '' K := himg ▸ Set.mem_image_of_mem _ hp
      rw [← hx]
      exact norm_cubeProjection x)
  rw [himg, hK] at hν
  exact ⟨ν, (hc.isClosedEmbedding hi).isEmbedding, hν,
    hν ▸ range_mem_nhdsSet_image_core_of_chartedSpace hc hi⟩

/-- Example. The subset `x₂ = 0`, `x₃ > 0`, `max (|x₀|, |x₁|) = x₃ / 4` of the `3`-sphere, a closed
curve of four arcs of great circles around the point `(0, 0, 0, 1)`, is a piecewise linear
knot. -/
theorem isPiecewiseLinearKnot_square :
    IsPiecewiseLinearKnot {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      x.1 2 = 0 ∧ 0 < x.1 3 ∧ max |x.1 0| |x.1 1| = x.1 3 / 4} :=
  isPolygonal_image_cubeNormalize_sphereSquare

/-- Example. The subset `x₂ = 0`, `x₃ > 0`, `max (|x₀ - x₃ / 8|, |x₁|) = x₃ / 4` of the
`3`-sphere is a piecewise linear knot. -/
theorem isPiecewiseLinearKnot_square_shift :
    IsPiecewiseLinearKnot {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      x.1 2 = 0 ∧ 0 < x.1 3 ∧ max |x.1 0 - x.1 3 / 8| |x.1 1| = x.1 3 / 4} :=
  isPolygonal_image_cubeNormalize_sphereSquareShift

/-- Example. The subset of the `3`-sphere over the closed hexagon through the six points
`(-1/2, 1/2, 0, 1)`, `(0, 0, 1/2, 1)`, `(1/2, 0, -1/2, 1)`, `(0, 1/2, 0, 1)`, `(0, -1/2, 1/2, 1)`,
`(1/2, 0, 0, 1)` of the facet `y₃ = 1` of the cube is a piecewise linear knot.  The hexagon is
drawn after a picture of the trefoil knot with six edges; that it is knotted is not proved. -/
theorem isPiecewiseLinearKnot_hexagon :
    IsPiecewiseLinearKnot (cubeProjection ⁻¹' ⋃ i : Fin 6, segment ℝ
      ((![![-1 / 2, 1 / 2, 0, 1], ![0, 0, 1 / 2, 1], ![1 / 2, 0, -1 / 2, 1], ![0, 1 / 2, 0, 1],
        ![0, -1 / 2, 1 / 2, 1], ![1 / 2, 0, 0, 1]] : Fin 6 → Fin 4 → ℝ) i)
      ((![![-1 / 2, 1 / 2, 0, 1], ![0, 0, 1 / 2, 1], ![1 / 2, 0, -1 / 2, 1], ![0, 1 / 2, 0, 1],
        ![0, -1 / 2, 1 / 2, 1], ![1 / 2, 0, 0, 1]] : Fin 6 → Fin 4 → ℝ) (i + 1))) :=
  (isPiecewiseLinearKnot_preimage_iff facetHexagon_subset_sphere).mpr isPolygonal_facetHexagon

/-- Example. A trefoil knot.  The function `c` is the wave of period `8` that is `1` on
`[-1, 1]`, falls linearly to `-1` on `[1, 3]`, is `-1` on `[3, 5]` and rises linearly to `1` on
`[5, 7]`, so that `(c u, c (u - 2))` runs once around the boundary of the square `[-1, 1]²` while
`u` runs through a period.  The closed curve `γ` therefore lies on the torus
`∂[-1, 1]² × ∂[-1, 1]²` in the boundary of the cube and runs twice around the first square while
it runs three times around the second: it is a closed polygon with twenty vertices.  The subset
of the `3`-sphere over it is a piecewise linear knot. -/
theorem isPiecewiseLinearKnot_trefoil (c : ℝ → ℝ)
    (hc : ∀ u, c u = max (-1) (min 1 (|8 * Int.fract (u / 8) - 4| - 2)))
    (γ : ℝ → Fin 4 → ℝ) (hγ : ∀ t, γ t = ![c (2 * t), c (2 * t - 2), c (3 * t), c (3 * t - 2)]) :
    IsPiecewiseLinearKnot (cubeProjection ⁻¹' Set.range γ) := by
  obtain rfl : c = squareWave := funext hc
  obtain rfl : γ = cubeTrefoilCurve := funext hγ
  exact (isPiecewiseLinearKnot_preimage_iff range_cubeTrefoilCurve_subset_sphere).mpr
    isPolygonal_range_cubeTrefoilCurve

/-- Non-example. The empty set is not a piecewise linear knot. -/
theorem not_isPiecewiseLinearKnot_empty :
    ¬ IsPiecewiseLinearKnot (∅ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  intro h
  have h2 := IsPolygonal.nonempty h
  simp at h2

/-- Non-example. A single point is not a piecewise linear knot. -/
theorem not_isPiecewiseLinearKnot_singleton (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ¬ IsPiecewiseLinearKnot {x} := by
  intro h
  obtain ⟨n, v, hinj, himage⟩ := h
  rw [Set.image_singleton] at himage
  have h0 : polygonPath v (0, 0) ∈ ({cubeProjection x} : Set (Fin 4 → ℝ)) := by
    rw [← himage]
    exact ⟨(0, 0), ⟨Set.mem_univ _, by simp⟩, rfl⟩
  have h1 : polygonPath v (0 + 1, 0) ∈ ({cubeProjection x} : Set (Fin 4 → ℝ)) := by
    rw [← himage]
    exact ⟨(0 + 1, 0), ⟨Set.mem_univ _, by simp⟩, rfl⟩
  rw [Set.mem_singleton_iff] at h0 h1
  rw [polygonPath_zero] at h0 h1
  exact polygonPath_vertex_ne hinj 0 (h0.trans h1.symm)

/-- Non-example. The round circle `x₀ = 4/5`, `x₃ = 0` of the `3`-sphere is not a piecewise linear
knot: its projection is a round circle in a facet of the cube. -/
theorem not_isPiecewiseLinearKnot_latitude :
    ¬ IsPiecewiseLinearKnot
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 0 = 4 / 5 ∧ x.1 3 = 0} :=
  not_isPolygonal_image_cubeNormalize_latitude

/-- Example. Every subset of the `3`-sphere is piecewise linearly ambient isotopic to itself. -/
theorem PLAmbientIsotopic.refl (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    PLAmbientIsotopic K K := by
  refine ⟨fun p => p.1, ⟨continuous_fst, {AffineMap.fst}, fun p => ?_⟩, fun t => ?_, ?_, ?_⟩
  · exact ⟨AffineMap.fst, Finset.mem_singleton_self _, rfl⟩
  · exact IsHomeomorph.id
  · simp
  · simp

/-- Example. The two piecewise linear knots `x₂ = 0`, `x₃ > 0`, `max (|x₀|, |x₁|) = x₃ / 4` and
`x₂ = 0`, `x₃ > 0`, `max (|x₀ - x₃ / 8|, |x₁|) = x₃ / 4` are different subsets of the
`3`-sphere. -/
theorem square_ne_square_shift :
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        x.1 2 = 0 ∧ 0 < x.1 3 ∧ max |x.1 0| |x.1 1| = x.1 3 / 4} ≠
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        x.1 2 = 0 ∧ 0 < x.1 3 ∧ max |x.1 0 - x.1 3 / 8| |x.1 1| = x.1 3 / 4} :=
  sphereSquare_ne_sphereSquareShift

/-- Example. The piecewise linear knot `x₂ = 0`, `x₃ > 0`, `max (|x₀|, |x₁|) = x₃ / 4` is
piecewise linearly ambient isotopic to the different knot `x₂ = 0`, `x₃ > 0`,
`max (|x₀ - x₃ / 8|, |x₁|) = x₃ / 4`: a push along the first coordinate, supported near the point
`(0, 0, 0, 1)`, moves the one onto the other. -/
theorem plAmbientIsotopic_square_shift :
    PLAmbientIsotopic
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        x.1 2 = 0 ∧ 0 < x.1 3 ∧ max |x.1 0| |x.1 1| = x.1 3 / 4}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        x.1 2 = 0 ∧ 0 < x.1 3 ∧ max |x.1 0 - x.1 3 / 8| |x.1 1| = x.1 3 / 4} := by
  refine ⟨cubeLift squarePush, ⟨continuous_cubeLift_squarePush, ?_⟩,
    isHomeomorph_cubeLift_squarePush, ?_, image_cubeLift_squarePush_one⟩
  · obtain ⟨A, hA⟩ := isAffineSelectionOn_squarePush
    refine ⟨A, fun p => ?_⟩
    obtain ⟨a, ha, h⟩ := hA (cubeProjection p.1, (p.2 : ℝ)) (Set.mem_univ _)
    exact ⟨a, ha, (cubeNormalize_cubeLift_squarePush p).trans h⟩
  · convert Set.image_id _ using 1
    exact Set.image_congr fun x _ => cubeLift_squarePush_zero x

/-- Property. If `K₁` is piecewise linearly ambient isotopic to `K₂`, some homeomorphism of the
`3`-sphere maps `K₁` onto `K₂`: the two are coarsely equivalent. -/
theorem PLAmbientIsotopic.coarseEquivalent {K₁ K₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : PLAmbientIsotopic K₁ K₂) : CoarseEquivalent K₁ K₂ := by
  obtain ⟨h, -, hhom, -, h1⟩ := h
  exact ⟨(hhom 1).homeomorph, h1⟩

/-- Property. Piecewise linear ambient isotopy implies ambient isotopy: the homotopy may be
taken to start at the identity, and it is continuous. -/
theorem PLAmbientIsotopic.ambientIsotopic {K₁ K₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : PLAmbientIsotopic K₁ K₂) : AmbientIsotopic K₁ K₂ := by
  obtain ⟨h, ⟨hc, -⟩, hhom, h0, h1⟩ := h
  have hsymm : (hhom 0).homeomorph.symm '' K₁ = K₁ := by
    conv_lhs => rw [← h0]
    rw [Set.image_image]
    convert Set.image_id K₁ using 1
    apply Set.image_congr
    intro x _
    exact (hhom 0).homeomorph.symm_apply_apply x
  refine ⟨fun t => (hhom 0).homeomorph.symm.trans (hhom t).homeomorph, ?_, ?_, ?_⟩
  · exact hc.comp (((hhom 0).homeomorph.symm.continuous.comp continuous_snd).prodMk continuous_fst)
  · exact Homeomorph.ext fun x => (hhom 0).homeomorph.apply_symm_apply x
  · have hcomp : ⇑((hhom 0).homeomorph.symm.trans (hhom 1).homeomorph) =
        (fun x => h (x, 1)) ∘ ⇑(hhom 0).homeomorph.symm := rfl
    show ⇑((hhom 0).homeomorph.symm.trans (hhom 1).homeomorph) '' K₁ = K₂
    rw [hcomp, Set.image_comp, hsymm]
    exact h1

/-- Property. The initial map of the isotopy may be taken to be the identity: two subsets are
piecewise linearly ambient isotopic exactly when a piecewise linear family of homeomorphisms of
the `3`-sphere that starts at the identity moves the first onto the second. -/
theorem plAmbientIsotopic_iff_exists_id {K₁ K₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} :
    PLAmbientIsotopic K₁ K₂ ↔
      ∃ h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × unitInterval →
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        IsPiecewiseLinearHomotopy h ∧ (∀ t : unitInterval, IsHomeomorph fun x => h (x, t)) ∧
          (∀ x, h (x, 0) = x) ∧ (fun x => h (x, 1)) '' K₁ = K₂ := by
  constructor
  · rintro ⟨h, ⟨hc, A, hA⟩, hhom, h0, h1⟩
    obtain ⟨B, hB⟩ := exists_inverse_selection_slice hc hA 0 (hhom 0).injective
    have hB' : ∀ x, ∃ b ∈ B,
        cubeNormalize ((hhom 0).homeomorph.symm x : EuclideanSpace ℝ (Fin 4)).ofLp =
          b (cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp) := by
      intro x
      obtain ⟨b, hb, h2⟩ := hB ((hhom 0).homeomorph.symm x)
      refine ⟨b, hb, ?_⟩
      rw [← h2]
      exact congrArg (fun z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        b (cubeNormalize (z : EuclideanSpace ℝ (Fin 4)).ofLp))
        ((hhom 0).homeomorph.apply_symm_apply x)
    obtain ⟨A', hA'⟩ := exists_selection_comp hA hB' (AffineMap.id ℝ ℝ) (s := id)
      (T := Set.univ) (fun t _ => rfl)
    refine ⟨fun p => h ((hhom 0).homeomorph.symm p.1, p.2), ⟨?_, A', fun p => hA' p trivial⟩,
      fun t => ?_, fun x => ?_, ?_⟩
    · exact hc.comp (((hhom 0).homeomorph.symm.continuous.comp continuous_fst).prodMk
        continuous_snd)
    · exact (hhom t).comp (hhom 0).homeomorph.symm.isHomeomorph
    · exact (hhom 0).homeomorph.apply_symm_apply x
    · have hsymm : (hhom 0).homeomorph.symm '' K₁ = K₁ := by
        conv_lhs => rw [← h0]
        rw [← Set.image_comp]
        convert Set.image_id K₁ using 1
        exact Set.image_congr fun x _ => (hhom 0).homeomorph.symm_apply_apply x
      rw [← h1]
      conv_rhs => rw [← hsymm]
      rw [← Set.image_comp]
      rfl
  · rintro ⟨h, hpl, hhom, h0, h1⟩
    refine ⟨h, hpl, hhom, ?_, h1⟩
    convert Set.image_id K₁ using 1
    exact Set.image_congr fun x _ => h0 x

/-- Property. The converse of the theorem of Gordon and Luecke.  If a closed subset `K₁` of the
`3`-sphere, for instance a piecewise linear knot, is piecewise linearly ambient isotopic to `K₂`,
then the complement of `K₁` is homeomorphic to the complement of `K₂` by a homeomorphism that
preserves orientation. -/
theorem PLAmbientIsotopic.exists_orientationPreserving_homeomorph_compl
    {K₁ K₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : PLAmbientIsotopic K₁ K₂)
    (hK : IsClosed K₁) : ∃ f : ↥K₁ᶜ ≃ₜ ↥K₂ᶜ, Sphere.IsOrientationPreserving f := by
  obtain ⟨h, ⟨hc, -⟩, hhom, h0, h1⟩ := plAmbientIsotopic_iff_exists_id.mp h
  have hiff : ∀ x, x ∈ K₁ᶜ ↔ IsHomeomorph.homeomorph _ (hhom 1) x ∈ K₂ᶜ := by
    intro x
    rw [Set.mem_compl_iff, Set.mem_compl_iff, ← h1]
    exact not_congr ((hhom 1).injective.mem_set_image).symm
  exact ⟨(IsHomeomorph.homeomorph _ (hhom 1)).subtype hiff,
    Sphere.isOrientationPreserving_of_isotopy hK.isOpen_compl hc (fun t => (hhom t).injective) h0
      fun _ => rfl⟩

/-- Property. Piecewise linear ambient isotopy is symmetric: the isotopy is run backwards, after
the inverse of its final map, which is piecewise linear again. -/
theorem PLAmbientIsotopic.symm {K₁ K₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : PLAmbientIsotopic K₁ K₂) : PLAmbientIsotopic K₂ K₁ := by
  obtain ⟨h, ⟨hc, A, hA⟩, hhom, h0, h1⟩ := h
  obtain ⟨B, hB⟩ := exists_inverse_selection_slice hc hA 1 (hhom 1).injective
  have hB' : ∀ x, ∃ b ∈ B,
      cubeNormalize ((hhom 1).homeomorph.symm x : EuclideanSpace ℝ (Fin 4)).ofLp =
        b (cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp) := by
    intro x
    obtain ⟨b, hb, h2⟩ := hB ((hhom 1).homeomorph.symm x)
    refine ⟨b, hb, ?_⟩
    rw [← h2]
    exact congrArg (fun z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      b (cubeNormalize (z : EuclideanSpace ℝ (Fin 4)).ofLp))
      ((hhom 1).homeomorph.apply_symm_apply x)
  obtain ⟨A', hA'⟩ := exists_selection_comp hA hB'
    (AffineMap.const ℝ ℝ (1 : ℝ) - AffineMap.id ℝ ℝ) (s := unitInterval.symm)
    (T := Set.univ) (fun t _ => by simp [unitInterval.coe_symm_eq])
  have hsymm : (hhom 1).homeomorph.symm '' K₂ = K₁ := by
    rw [← h1, ← Set.image_comp]
    convert Set.image_id K₁ using 1
    exact Set.image_congr fun x _ => (hhom 1).homeomorph.symm_apply_apply x
  refine ⟨fun p => h ((hhom 1).homeomorph.symm p.1, unitInterval.symm p.2),
    ⟨?_, A', fun p => hA' p trivial⟩, fun t => ?_, ?_, ?_⟩
  · exact hc.comp (((hhom 1).homeomorph.symm.continuous.comp continuous_fst).prodMk
      (unitInterval.continuous_symm.comp continuous_snd))
  · exact (hhom (unitInterval.symm t)).comp (hhom 1).homeomorph.symm.isHomeomorph
  · convert Set.image_id K₂ using 1
    refine Set.image_congr fun x _ => ?_
    show h ((hhom 1).homeomorph.symm x, unitInterval.symm 0) = x
    rw [unitInterval.symm_zero]
    exact (hhom 1).homeomorph.apply_symm_apply x
  · conv_rhs => rw [← h0, ← hsymm]
    rw [← Set.image_comp]
    refine Set.image_congr fun x _ => ?_
    show h ((hhom 1).homeomorph.symm x, unitInterval.symm 1) = _
    rw [unitInterval.symm_one]
    rfl

/-- Property. Piecewise linear ambient isotopy is transitive: the first isotopy is run at double
speed, then the second one, after the inverse of its initial map. -/
theorem PLAmbientIsotopic.trans {K₁ K₂ K₃ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h₁₂ : PLAmbientIsotopic K₁ K₂) (h₂₃ : PLAmbientIsotopic K₂ K₃) : PLAmbientIsotopic K₁ K₃ := by
  classical
  obtain ⟨h, ⟨hc, A, hA⟩, hhom, h0, h1⟩ := h₁₂
  obtain ⟨h', ⟨hc', A', hA'⟩, hhom', h0', h1'⟩ := h₂₃
  obtain ⟨B, hB⟩ := exists_inverse_selection_slice hc' hA' 0 (hhom' 0).injective
  have hφ : ∀ x, ∃ b ∈ Finset.image₂ (fun (b : (Fin 4 → ℝ) →ᵃ[ℝ] (Fin 4 → ℝ))
        (a : ((Fin 4 → ℝ) × ℝ) →ᵃ[ℝ] (Fin 4 → ℝ)) =>
        b.comp (a.comp ((AffineMap.id ℝ (Fin 4 → ℝ)).prod
          (AffineMap.const ℝ (Fin 4 → ℝ) (1 : ℝ))))) B A,
      cubeNormalize ((hhom' 0).homeomorph.symm (h (x, 1)) : EuclideanSpace ℝ (Fin 4)).ofLp =
        b (cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp) := by
    intro x
    obtain ⟨b, hb, h2⟩ := hB ((hhom' 0).homeomorph.symm (h (x, 1)))
    obtain ⟨a, ha, h3⟩ := hA (x, 1)
    refine ⟨_, Finset.mem_image₂_of_mem hb ha, ?_⟩
    have h4 : h' ((hhom' 0).homeomorph.symm (h (x, 1)), 0) = h (x, 1) :=
      (hhom' 0).homeomorph.apply_symm_apply _
    rw [← h2, h4]
    have h5 : cubeNormalize (h (x, 1) : EuclideanSpace ℝ (Fin 4)).ofLp =
        a (cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp, 1) := by
      refine h3.trans ?_
      show a (cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp, ((1 : unitInterval) : ℝ)) = _
      rw [Set.Icc.coe_one]
    rw [h5]
    simp
  obtain ⟨A₁, hA₁⟩ := exists_selection_comp hA (φ := id)
    (B := {AffineMap.id ℝ (Fin 4 → ℝ)}) (fun x => ⟨_, Finset.mem_singleton_self _, rfl⟩)
    ((2 : ℝ) • AffineMap.id ℝ ℝ) (s := fun t => Set.projIcc 0 1 zero_le_one (2 * (t : ℝ)))
    (T := {t : unitInterval | (t : ℝ) ≤ 1 / 2}) (fun t ht => by
      have h0 := t.2.1
      have ht' : (t : ℝ) ≤ 1 / 2 := ht
      rw [Set.coe_projIcc, min_eq_right (by linarith), max_eq_right (by linarith)]
      simp)
  obtain ⟨A₂, hA₂⟩ := exists_selection_comp hA' hφ
    ((2 : ℝ) • AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ (1 : ℝ))
    (s := fun t => Set.projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1))
    (T := {t : unitInterval | 1 / 2 < (t : ℝ)}) (fun t ht => by
      have h1 := t.2.2
      have ht' : 1 / 2 < (t : ℝ) := ht
      rw [Set.coe_projIcc, min_eq_right (by linarith), max_eq_right (by linarith)]
      simp)
  have hzero : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * ((0 : unitInterval) : ℝ)) = 0 := by
    apply Subtype.ext
    rw [Set.coe_projIcc]
    simp
  have hone : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * ((1 : unitInterval) : ℝ) - 1) = 1 := by
    apply Subtype.ext
    rw [Set.coe_projIcc]
    norm_num
  refine ⟨fun p => if (p.2 : ℝ) ≤ 1 / 2 then
      h (p.1, Set.projIcc 0 1 zero_le_one (2 * (p.2 : ℝ)))
    else h' ((hhom' 0).homeomorph.symm (h (p.1, 1)),
      Set.projIcc 0 1 zero_le_one (2 * (p.2 : ℝ) - 1)),
    ⟨?_, A₁ ∪ A₂, fun p => ?_⟩, fun t => ?_, ?_, ?_⟩
  · refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_snd) continuous_const ?_
    · exact hc.comp (continuous_fst.prodMk (continuous_projIcc.comp
        (continuous_const.mul (continuous_subtype_val.comp continuous_snd))))
    · exact hc'.comp (((hhom' 0).homeomorph.symm.continuous.comp
        (hc.comp (continuous_fst.prodMk continuous_const))).prodMk (continuous_projIcc.comp
          ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub
            continuous_const)))
    · intro p hp
      have e1 : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (p.2 : ℝ)) = 1 := by
        apply Subtype.ext
        rw [Set.coe_projIcc, hp]
        norm_num
      have e2 : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (p.2 : ℝ) - 1) = 0 := by
        apply Subtype.ext
        rw [Set.coe_projIcc, hp]
        norm_num
      rw [e1, e2]
      exact ((hhom' 0).homeomorph.apply_symm_apply _).symm
  · by_cases hp : (p.2 : ℝ) ≤ 1 / 2
    · obtain ⟨a, ha, h2⟩ := hA₁ p hp
      refine ⟨a, Finset.mem_union_left _ ha, ?_⟩
      simp only [if_pos hp]
      exact h2
    · obtain ⟨a, ha, h2⟩ := hA₂ p (not_le.mp hp)
      refine ⟨a, Finset.mem_union_right _ ha, ?_⟩
      simp only [if_neg hp]
      exact h2
  · by_cases ht : (t : ℝ) ≤ 1 / 2
    · simp only [if_pos ht]
      exact hhom _
    · simp only [if_neg ht]
      exact ((hhom' _).comp (hhom' 0).homeomorph.symm.isHomeomorph).comp (hhom 1)
  · have hfun : ∀ x, (if (((0 : unitInterval) : ℝ)) ≤ 1 / 2 then
          h (x, Set.projIcc 0 1 zero_le_one (2 * ((0 : unitInterval) : ℝ)))
        else h' ((hhom' 0).homeomorph.symm (h (x, 1)),
          Set.projIcc 0 1 zero_le_one (2 * ((0 : unitInterval) : ℝ) - 1))) = h (x, 0) := by
      intro x
      rw [if_pos (by norm_num), hzero]
    conv_rhs => rw [← h0]
    exact Set.image_congr fun x _ => hfun x
  · have hfun : ∀ x, (if (((1 : unitInterval) : ℝ)) ≤ 1 / 2 then
          h (x, Set.projIcc 0 1 zero_le_one (2 * ((1 : unitInterval) : ℝ)))
        else h' ((hhom' 0).homeomorph.symm (h (x, 1)),
          Set.projIcc 0 1 zero_le_one (2 * ((1 : unitInterval) : ℝ) - 1))) =
        h' ((hhom' 0).homeomorph.symm (h (x, 1)), 1) := by
      intro x
      rw [if_neg (by norm_num), hone]
    have hsymm : (hhom' 0).homeomorph.symm '' K₂ = K₂ := by
      conv_lhs => rw [← h0']
      rw [← Set.image_comp]
      convert Set.image_id K₂ using 1
      exact Set.image_congr fun x _ => (hhom' 0).homeomorph.symm_apply_apply x
    conv_rhs => rw [← h1', ← hsymm, ← h1]
    rw [← Set.image_comp, ← Set.image_comp]
    exact Set.image_congr fun x _ => hfun x

/-- Property. Piecewise linear ambient isotopy is a relation among knots, as in the source: a
subset of the `3`-sphere that is piecewise linearly ambient isotopic to a piecewise linear knot is
a piecewise linear knot. -/
theorem PLAmbientIsotopic.isPiecewiseLinearKnot
    {K₁ K₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : PLAmbientIsotopic K₁ K₂)
    (h₁ : IsPiecewiseLinearKnot K₁) : IsPiecewiseLinearKnot K₂ := by
  obtain ⟨h, ⟨hc, A, hA⟩, hhom, -, rfl⟩ := h
  exact isPolygonal_image_cubeNormalize_image (hhom 1).continuous (hhom 1).injective A 1
    (fun x => hA (x, 1)) h₁

/-- Property. Piecewise linearly ambient isotopic subsets of the `3`-sphere are piecewise linear
knots together. -/
theorem PLAmbientIsotopic.isPiecewiseLinearKnot_iff
    {K₁ K₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : PLAmbientIsotopic K₁ K₂) :
    IsPiecewiseLinearKnot K₁ ↔ IsPiecewiseLinearKnot K₂ :=
  ⟨h.isPiecewiseLinearKnot, h.symm.isPiecewiseLinearKnot⟩

/-- Property. The relation does not depend on the position of the cube among the coordinate
axes: a symmetry of the cube `[-1, 1]⁴`, that is a linear isometry `R` of Euclidean `4`-space that
permutes the coordinates by `σ` and multiplies them by signs `ε`, carries piecewise linearly
ambient isotopic subsets of the `3`-sphere to piecewise linearly ambient isotopic subsets. -/
theorem PLAmbientIsotopic.image_cubeSymmetry
    {K₁ K₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : PLAmbientIsotopic K₁ K₂)
    (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) (σ : Equiv.Perm (Fin 4))
    (ε : Fin 4 → ℝ) (hR : ∀ x i, R x i = ε i * x (σ i)) :
    PLAmbientIsotopic
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        ∃ y ∈ K₁, (x : EuclideanSpace ℝ (Fin 4)) = R y}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        ∃ y ∈ K₂, (x : EuclideanSpace ℝ (Fin 4)) = R y} := by
  obtain ⟨h, ⟨hc, A, hA⟩, hhom, h0, h1⟩ := h
  have hmem : ∀ x : EuclideanSpace ℝ (Fin 4), x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↔
      R x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun x => by
    simp
  let Rs : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    R.toHomeomorph.subtype hmem
  have hset : ∀ K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        ∃ y ∈ K, (x : EuclideanSpace ℝ (Fin 4)) = R y} = Rs '' K := by
    intro K
    ext x
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact ⟨y, hy, Subtype.ext hxy.symm⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
  obtain ⟨A', hA'⟩ := exists_selection_conj_signedPerm hA R σ ε hR (f := Rs) (g := Rs.symm)
    (fun x => rfl) (fun x => rfl)
  rw [hset, hset]
  refine ⟨fun p => Rs (h (Rs.symm p.1, p.2)), ⟨?_, A', hA'⟩, fun t => ?_, ?_, ?_⟩
  · exact Rs.continuous.comp
      (hc.comp ((Rs.symm.continuous.comp continuous_fst).prodMk continuous_snd))
  · exact Rs.isHomeomorph.comp ((hhom t).comp Rs.symm.isHomeomorph)
  · rw [← Set.image_comp]
    conv_rhs => rw [← h0, ← Set.image_comp]
    exact Set.image_congr fun x _ => by simp
  · rw [← Set.image_comp, ← h1, ← Set.image_comp]
    exact Set.image_congr fun x _ => by simp

/-- Non-example. A piecewise linear knot is not equivalent to a circle that is not one: the great
circle `x₂ = x₃ = 0` is not piecewise linearly ambient isotopic to the round circle `x₀ = 4/5`,
`x₃ = 0`. -/
theorem not_plAmbientIsotopic_greatCircle_latitude :
    ¬ PLAmbientIsotopic
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 0 ∧ x.1 3 = 0}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 0 = 4 / 5 ∧ x.1 3 = 0} := fun h =>
  not_isPiecewiseLinearKnot_latitude (h.isPiecewiseLinearKnot isPiecewiseLinearKnot_greatCircle)

/-- Non-example. A knot is not equivalent to a link of two components: the great circle
`x₂ = x₃ = 0` is not piecewise linearly ambient isotopic to the union of the great circles
`x₂ = x₃ = 0` and `x₀ = x₁ = 0`, the Hopf link, which is not connected. -/
theorem not_plAmbientIsotopic_greatCircle_hopfLink :
    ¬ PLAmbientIsotopic
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 0 ∧ x.1 3 = 0}
      ({x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 0 ∧ x.1 3 = 0} ∪
        {x | x.1 0 = 0 ∧ x.1 1 = 0}) := by
  rintro ⟨h, -, hhom, -, h1⟩
  have hc := (isPiecewiseLinearKnot_greatCircle.isConnected.image _
    (hhom 1).continuous.continuousOn).isPreconnected
  rw [h1] at hc
  exact not_isPreconnected_greatCircle_union hc

/-- Non-example. The trefoil knot is knotted: the piecewise linear knot over the closed polygon
`γ` of `isPiecewiseLinearKnot_trefoil`, which runs twice around the first square of the torus
`∂[-1, 1]² × ∂[-1, 1]²` while it runs three times around the second, is not piecewise linearly
ambient isotopic to the great circle `x₂ = x₃ = 0`, the unknot.  No homeomorphism of the
`3`-sphere carries the one onto the other, since the complement of the trefoil has a fundamental
group that is not commutative. -/
theorem not_plAmbientIsotopic_trefoil_greatCircle (c : ℝ → ℝ)
    (hc : ∀ u, c u = max (-1) (min 1 (|8 * Int.fract (u / 8) - 4| - 2)))
    (γ : ℝ → Fin 4 → ℝ) (hγ : ∀ t, γ t = ![c (2 * t), c (2 * t - 2), c (3 * t), c (3 * t - 2)]) :
    ¬ PLAmbientIsotopic (cubeProjection ⁻¹' Set.range γ)
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 0 ∧ x.1 3 = 0} := by
  obtain rfl : c = squareWave := funext hc
  obtain rfl : γ = cubeTrefoilCurve := funext hγ
  exact fun h => not_exists_homeomorph_image_cubeTrefoil h.coarseEquivalent

/-- Non-example. A subset that is piecewise linearly ambient isotopic to the empty set is
empty, so the great circle `x₂ = x₃ = 0` is not isotopic to the empty set. -/
theorem plAmbientIsotopic_empty_iff {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} :
    PLAmbientIsotopic K ∅ ↔ K = ∅ := by
  constructor
  · rintro ⟨h, -, -, -, h1⟩
    exact Set.image_eq_empty.mp h1
  · rintro rfl
    exact PLAmbientIsotopic.refl ∅

end Knot
