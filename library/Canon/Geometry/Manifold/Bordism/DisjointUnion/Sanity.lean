import Canon.Geometry.Manifold.Bordism.DisjointUnion
import Canon.AlgebraicTopology.TQFT.OpenClosed.Basic.Widening.DiscGenus
import Canon.Geometry.Manifold.Bordism.NormalSide
import Canon.Lemmas.Manifold.BoundaryDirection
import Canon.Lemmas.Manifold.FlatCylinder
import Canon.Lemmas.Manifold.HalfPlaneEdge
import Canon.Lemmas.Topology.NotHomeomorph
import Canon.Models.InvarianceOfDomain.Final
import Canon.Models.RiemannSphereOnePoint
import Canon.Skein.Surface.SimpleDiagram.Sanity
import Canon.Surface.Basic.Witnesses.ProjectivePlane
import Canon.Surface.BorderedGenus
import Canon.Lemmas.StableMappingClass.Moduli.PolygonModel.Genus
import Canon.Lemmas.Surface.BorderedModel
import Canon.Lemmas.FurtherTheory.SurfaceGenusClosed
import Canon.Lemmas.Surface.TypeEuler
import Canon.Geometry.Manifold.Bordism.OneDimensional.Oriented
import Canon.Geometry.Manifold.Bordism.OrientedDiffeomorph
import Canon.Lemmas.Manifold.CobordismUnion
import Canon.Lemmas.Manifold.ConnectedSum.Arc
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# Tests for `Canon.Geometry.Manifold.Bordism.DisjointUnion`

Outward vectors, positive normals, in-boundaries and out-boundaries: the half-space, the left end
point of the interval `[0, 1]` with either orientation, and the edge of the half-plane; in positive
dimension the two ends of an oriented cobordism, so the two circles of the cylinder
`(ℝ / ℤ) × [0, 1]`, and the exchange of the two notions when the orientation is reversed.

The genus of a surface with boundary: the sphere and the closed disc have genus `0`, the torus has
genus `1` and not `0`, the sphere has not genus `1` (invariance of domain), and neither the empty
space nor the projective plane has a genus. A space has at most one genus, so the least one is the
only one: the closed surface of genus `g` has genus `g`, with or without holes, `χ + k = 2 - 2g`
holds with `k` the number of boundary circles, and there is a surface of genus `4` with `4` boundary
circles.

Disjoint unions: of closed manifolds they are the orientation-preserving diffeomorphisms from the
sum, `S⁰` is the union of a positive and a negative point and not of two positive ones; of
cobordisms they are the tensor products of the bordism category, unique up to diffeomorphism.
-/

namespace BoundaryDirectionTests

open Set Module Filter Manifold Manifold.BoundaryDirection Manifold.HalfPlaneEdge
open scoped Manifold Topology ContDiff

/-- On the half-space `Hⁿ = {x₁ ≥ 0}` a vector `w` points outward at `x` exactly when `x` lies on
the boundary `x₁ = 0` and the first coordinate of `w` is negative. -/
theorem pointsOutward_halfSpace_iff {n : ℕ} [NeZero n] (x : EuclideanHalfSpace n)
    (w : EuclideanSpace ℝ (Fin n)) :
    PointsOutward (𝓡∂ n) x w ↔ x.1 0 = 0 ∧ w 0 < 0 :=
  eventually_notMem_range_halfSpace_iff x w

/-- Example: at the end point `0` of the half-line `H¹ = [0, ∞)` the vector `-e₁` points
outward. -/
theorem pointsOutward_neg_e1 :
    PointsOutward (𝓡∂ 1) (0 : EuclideanHalfSpace 1) (-EuclideanSpace.single 0 1) :=
  (pointsOutward_halfSpace_iff _ _).2 ⟨rfl, by simp⟩

/-- Non-instance: at the end point `0` of the half-line `H¹ = [0, ∞)` the vector `e₁` points
inward, not outward. -/
theorem not_pointsOutward_e1 :
    ¬ PointsOutward (𝓡∂ 1) (0 : EuclideanHalfSpace 1) (EuclideanSpace.single 0 1) := fun h =>
  absurd ((pointsOutward_halfSpace_iff _ _).1 h).2 (by simp)

/-- Non-instance: no vector points outward on a manifold without boundary. -/
theorem not_pointsOutward_of_boundaryless {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless] {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] (x : M) (w : TangentSpace I x) :
    ¬ PointsOutward I x w := by
  intro h
  obtain ⟨t, ht⟩ := h.exists
  exact ht (I.range_eq_univ ▸ mem_univ _)

/-- At the left end point of `[0, 1]`, whose chart is `t ↦ t`, a vector points outward exactly
when its coordinate is negative. -/
theorem pointsOutward_bot_iff (w : EuclideanSpace ℝ (Fin 1)) :
    PointsOutward (𝓡∂ 1) (⊥ : Icc (0 : ℝ) 1) w ↔ w 0 < 0 :=
  eventually_notMem_range_iff w

/-- What the basis `stdLine` of the next tests is: the coordinate vector `e₁` of the line `ℝ¹`. -/
theorem stdLine_eq : stdLine = (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis := rfl

/-- What the basis `stdPlane` of the tests below is: the coordinate basis `(e₁, e₂)` of the plane
`ℝ²`. -/
theorem stdPlane_eq : stdPlane = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis :=
  (EuclideanSpace.basisFun_toBasis (Fin 2) ℝ).symm

/-- The left end point of `[0, 1]`, as a `0`-manifold with orientation `σ`, is an in-boundary for
the orientations `o` of the tangent lines exactly when: `e₁`, which points inward there, is
positive for `o` iff the point is positively oriented. -/
theorem isInBoundary_bot_iff
    (o : ∀ x : Icc (0 : ℝ) 1, Orientation ℝ (TangentSpace (𝓡∂ 1) x) (Fin (0 + 1)))
    (σ : ∀ y : EuclideanSpace ℝ (Fin 0), Orientation ℝ (TangentSpace (𝓡 0) y) (Fin 0)) :
    IsInBoundary (𝓡∂ 1) (𝓡 0) o σ (fun _ : EuclideanSpace ℝ (Fin 0) => (⊥ : Icc (0 : ℝ) 1)) ↔
      (o ⊥ = stdLine.orientation ↔ σ 0 = positiveOrientation) := by
  constructor
  · rintro ⟨-, -, -, -, h⟩
    obtain ⟨w, ⟨e, c, -, hc, hiff⟩, hw⟩ := h 0
    let w' : EuclideanSpace ℝ (Fin 1) := w
    let c' : Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1)) := c
    have hcw : c' 0 = w' := hc
    have hw' : (-w') 0 < 0 := (eventually_notMem_range_iff (-w')).1 hw
    have h1 : c.orientation = stdLine.orientation :=
      (orientation_eq_stdLine_iff c').2 (by
        rw [hcw]
        simpa using hw')
    rw [h1, e.orientation_isEmpty] at hiff
    exact ⟨fun h => (hiff.1 h.symm).symm, fun h => (hiff.2 h.symm).symm⟩
  · intro h
    refine ⟨inferInstance, inferInstance, isSmoothEmbedding_const_bot_Icc, fun y => ?_,
      fun y => ?_⟩
    · exact connectedComponentIn_boundary_Icc_bot.trans (by rintro _ rfl; exact ⟨0, rfl⟩)
    · obtain rfl : y = 0 := Subsingleton.elim _ _
      refine ⟨EuclideanSpace.single 0 1,
        ⟨(Basis.empty (EuclideanSpace ℝ (Fin 0)) : Basis (Fin 0) ℝ (EuclideanSpace ℝ (Fin 0))),
          stdLine, fun i => i.elim0, stdLine_apply _, ?_⟩, ?_⟩
      · have he : (Basis.empty (EuclideanSpace ℝ (Fin 0)) :
            Basis (Fin 0) ℝ (EuclideanSpace ℝ (Fin 0))).orientation = positiveOrientation :=
          Basis.orientation_isEmpty _
        exact ⟨fun h' => he.trans (h.1 h'.symm).symm, fun h' => (h.2 (h'.symm.trans he)).symm⟩
      · exact (eventually_notMem_range_iff (-EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).2 (by simp)

/-- The left end point of `[0, 1]`, as a `0`-manifold with orientation `σ`, is an out-boundary for
the orientations `o` of the tangent lines exactly when: `-e₁`, which points outward there, is
positive for `o` iff the point is positively oriented. -/
theorem isOutBoundary_bot_iff
    (o : ∀ x : Icc (0 : ℝ) 1, Orientation ℝ (TangentSpace (𝓡∂ 1) x) (Fin (0 + 1)))
    (σ : ∀ y : EuclideanSpace ℝ (Fin 0), Orientation ℝ (TangentSpace (𝓡 0) y) (Fin 0)) :
    IsOutBoundary (𝓡∂ 1) (𝓡 0) o σ (fun _ : EuclideanSpace ℝ (Fin 0) => (⊥ : Icc (0 : ℝ) 1)) ↔
      (o ⊥ = -stdLine.orientation ↔ σ 0 = positiveOrientation) := by
  constructor
  · rintro ⟨-, -, -, -, h⟩
    obtain ⟨w, ⟨e, c, -, hc, hiff⟩, hw⟩ := h 0
    let w' : EuclideanSpace ℝ (Fin 1) := w
    let c' : Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1)) := c
    have hcw : c' 0 = w' := hc
    have hw' : w' 0 < 0 := (eventually_notMem_range_iff w').1 hw
    have h1 : c.orientation = -stdLine.orientation :=
      (orientation_eq_neg_stdLine_iff c').2 (by rwa [hcw])
    rw [h1, e.orientation_isEmpty] at hiff
    exact ⟨fun h => (hiff.1 h.symm).symm, fun h => (hiff.2 h.symm).symm⟩
  · intro h
    refine ⟨inferInstance, inferInstance, isSmoothEmbedding_const_bot_Icc, fun y => ?_,
      fun y => ?_⟩
    · exact connectedComponentIn_boundary_Icc_bot.trans (by rintro _ rfl; exact ⟨0, rfl⟩)
    · obtain rfl : y = 0 := Subsingleton.elim _ _
      refine ⟨-EuclideanSpace.single 0 1,
        ⟨(Basis.empty (EuclideanSpace ℝ (Fin 0)) : Basis (Fin 0) ℝ (EuclideanSpace ℝ (Fin 0))),
          negLine, fun i => i.elim0, negLine_apply _, ?_⟩, ?_⟩
      · have he : (Basis.empty (EuclideanSpace ℝ (Fin 0)) :
            Basis (Fin 0) ℝ (EuclideanSpace ℝ (Fin 0))).orientation = positiveOrientation :=
          Basis.orientation_isEmpty _
        have hn : negLine.orientation = -stdLine.orientation := orientation_negLine
        exact ⟨fun h' => he.trans (h.1 (hn.symm.trans h').symm).symm,
          fun h' => hn.trans (h.2 (h'.symm.trans he)).symm⟩
      · exact (eventually_notMem_range_iff (-EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).2 (by simp)

/-- Example: where `e₁` is positive at the left end point of `[0, 1]`, as for the usual
orientation, the end point with its positive orientation is an in-boundary: its positive normal
`e₁` points into the interval. -/
theorem isInBoundary_bot
    (o : ∀ x : Icc (0 : ℝ) 1, Orientation ℝ (TangentSpace (𝓡∂ 1) x) (Fin (0 + 1)))
    (ho : o ⊥ = stdLine.orientation) :
    IsInBoundary (𝓡∂ 1) (𝓡 0) o (fun _ => positiveOrientation)
      (fun _ : EuclideanSpace ℝ (Fin 0) => (⊥ : Icc (0 : ℝ) 1)) :=
  (isInBoundary_bot_iff o _).2 ⟨fun _ => rfl, fun _ => ho⟩

/-- Non-instance: that end point, positively oriented, is not an out-boundary. -/
theorem not_isOutBoundary_bot :
    ¬ IsOutBoundary (𝓡∂ 1) (𝓡 0) (fun _ : Icc (0 : ℝ) 1 => stdLine.orientation)
      (fun _ => positiveOrientation)
      (fun _ : EuclideanSpace ℝ (Fin 0) => (⊥ : Icc (0 : ℝ) 1)) := fun h =>
  Module.Ray.ne_neg_self _ (((isOutBoundary_bot_iff _ _).1 h).2 rfl)

/-- Example: with the negative orientation the same end point is an out-boundary: its positive
normal is then `-e₁`, which points out of the interval. -/
theorem isOutBoundary_bot_neg
    (o : ∀ x : Icc (0 : ℝ) 1, Orientation ℝ (TangentSpace (𝓡∂ 1) x) (Fin (0 + 1)))
    (ho : o ⊥ = stdLine.orientation) :
    IsOutBoundary (𝓡∂ 1) (𝓡 0) o (fun _ => -positiveOrientation)
      (fun _ : EuclideanSpace ℝ (Fin 0) => (⊥ : Icc (0 : ℝ) 1)) :=
  (isOutBoundary_bot_iff o _).2
    ⟨fun h => absurd (ho.symm.trans h) (Module.Ray.ne_neg_self _),
      fun h => absurd h.symm (Module.Ray.ne_neg_self _)⟩

/-- Non-instance: the negatively oriented end point is not an in-boundary. -/
theorem not_isInBoundary_bot_neg :
    ¬ IsInBoundary (𝓡∂ 1) (𝓡 0) (fun _ : Icc (0 : ℝ) 1 => stdLine.orientation)
      (fun _ => -positiveOrientation)
      (fun _ : EuclideanSpace ℝ (Fin 0) => (⊥ : Icc (0 : ℝ) 1)) := fun h =>
  Module.Ray.ne_neg_self _ (((isInBoundary_bot_iff _ _).1 h).1 rfl).symm

/-- What the map `edge` of the next tests is: `t ↦ (0, t)`, the edge of the half-plane
`H² = {x₁ ≥ 0}`. -/
theorem edge_val (t : EuclideanSpace ℝ (Fin 1)) : (edge t).1 = !₂[0, t 0] := by
  refine PiLp.ext fun i => ?_
  fin_cases i
  · exact edgeLinear_apply_zero t
  · exact edgeLinear_apply_one t

/-- The edge `t ↦ (0, t)` of the half-plane `H² = {x₁ ≥ 0}`, with the plane oriented by `(e₁, e₂)`
and the edge by `e₁` (upwards): a vector `w` is a positive normal to the edge exactly when its
first coordinate is negative, that is, when `(e₂, w)` is a positive basis of the plane. The normal
comes last. -/
theorem isPositiveNormal_edge_iff (y : EuclideanSpace ℝ (Fin 1)) (w : EuclideanSpace ℝ (Fin 2)) :
    IsPositiveNormal (𝓡∂ 2) (𝓡 1) (fun _ : EuclideanHalfSpace 2 => stdPlane.orientation)
      (fun _ : EuclideanSpace ℝ (Fin 1) => stdLine.orientation) edge y w ↔ w 0 < 0 := by
  constructor
  · rintro ⟨e, c, hc, hcw, hiff⟩
    let e' : Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1)) := e
    let c' : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := c
    have h0 : c' 0 = edgeLinear (e' 0) := (hc 0).trans (DFunLike.congr_fun (mfderiv_edge y) _)
    have h1 : c' 1 = w := hcw
    have hdet := stdPlane_det_ne_zero c'
    have hc1 : c.orientation = stdPlane.orientation ↔ 0 < c' 0 0 * c' 1 1 - c' 1 0 * c' 0 1 :=
      orientation_eq_stdPlane_iff c'
    have he1 : e.orientation = stdLine.orientation ↔ 0 < e' 0 0 := orientation_eq_stdLine_iff e'
    rw [hc1, he1] at hiff
    rw [h0, h1, edgeLinear_apply_zero, edgeLinear_apply_one] at hiff hdet
    simp only [zero_mul, zero_sub, neg_pos, ne_eq, neg_eq_zero, mul_eq_zero, not_or] at hiff hdet
    by_contra hw
    have hw' : 0 < w 0 := lt_of_le_of_ne (not_lt.1 hw) (Ne.symm hdet.1)
    rcases lt_or_gt_of_ne hdet.2 with ha | ha
    · exact absurd (hiff.1 (mul_neg_of_pos_of_neg hw' ha)) (not_lt.2 ha.le)
    · exact absurd (hiff.2 ha) (not_lt.2 (mul_pos hw' ha).le)
  · intro hw
    have hv : (![edgeLinear (stdLine 0), w] : Fin 2 → EuclideanSpace ℝ (Fin 2)) 0 0 *
        (![edgeLinear (stdLine 0), w] : Fin 2 → EuclideanSpace ℝ (Fin 2)) 1 1 -
        (![edgeLinear (stdLine 0), w] : Fin 2 → EuclideanSpace ℝ (Fin 2)) 1 0 *
        (![edgeLinear (stdLine 0), w] : Fin 2 → EuclideanSpace ℝ (Fin 2)) 0 1 = -w 0 := by
      simp [edgeLinear_apply_zero, edgeLinear_apply_one, stdLine_apply]
    refine ⟨stdLine, planeBasis ![edgeLinear (stdLine 0), w] (by rw [hv]; linarith), fun i => ?_,
      ?_, ?_⟩
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      exact (planeBasis_apply _ _ 0).trans (DFunLike.congr_fun (mfderiv_edge y) _).symm
    · exact planeBasis_apply _ _ 1
    · refine ⟨fun _ => rfl, fun _ => ?_⟩
      refine (orientation_eq_stdPlane_iff _).2 ?_
      rw [planeBasis_apply, planeBasis_apply, hv]
      linarith

/-- Example: along the edge of the half-plane, oriented upwards, a positive normal points outward at
every point: with the half-plane on its left, the edge would be an out-boundary if it were
compact. -/
theorem positiveNormalPointsOutward_edge :
    PositiveNormalPointsOutward (𝓡∂ 2) (𝓡 1) (fun _ : EuclideanHalfSpace 2 => stdPlane.orientation)
      (fun _ : EuclideanSpace ℝ (Fin 1) => stdLine.orientation) edge := fun y =>
  ⟨-EuclideanSpace.single 0 1, (isPositiveNormal_edge_iff y _).2 (by simp),
    (pointsOutward_halfSpace_iff (edge y) _).2 ⟨edgeLinear_apply_zero y, by simp⟩⟩

/-- Non-instance: along that edge no positive normal points inward. -/
theorem not_positiveNormalPointsInward_edge :
    ¬ PositiveNormalPointsInward (𝓡∂ 2) (𝓡 1)
      (fun _ : EuclideanHalfSpace 2 => stdPlane.orientation)
      (fun _ : EuclideanSpace ℝ (Fin 1) => stdLine.orientation) edge := by
  intro h
  obtain ⟨w, hw, hout⟩ := h 0
  let w' : EuclideanSpace ℝ (Fin 2) := w
  have h1 : w' 0 < 0 := (isPositiveNormal_edge_iff 0 w').1 hw
  have h2 : (-w') 0 < 0 := ((pointsOutward_halfSpace_iff (edge 0) (-w')).1 hout).2
  rw [PiLp.neg_apply, neg_lt_zero] at h2
  exact lt_asymm h1 h2

/-- Non-instance: the edge of the half-plane is not compact, so it is not an out-boundary, although
its positive normals point outward. -/
theorem not_isOutBoundary_edge :
    ¬ IsOutBoundary (𝓡∂ 2) (𝓡 1) (fun _ : EuclideanHalfSpace 2 => stdPlane.orientation)
      (fun _ : EuclideanSpace ℝ (Fin 1) => stdLine.orientation) edge := fun h =>
  haveI := h.1
  not_compactSpace_iff.2 inferInstance this

/-- The edge of the half-plane, oriented upwards, against both notions: it is neither an in-boundary
nor an out-boundary of the half-plane, being non-compact; of the two pointwise clauses it has the
out-boundary's and fails the in-boundary's, since its positive normals, which come last after the
tangent `e₂`, have negative first coordinate: they point outward, none inward. -/
theorem edge_boundary_clauses :
    (¬ IsInBoundary (𝓡∂ 2) (𝓡 1) (fun _ : EuclideanHalfSpace 2 => stdPlane.orientation)
        (fun _ : EuclideanSpace ℝ (Fin 1) => stdLine.orientation) edge ∧
      ¬ PositiveNormalPointsInward (𝓡∂ 2) (𝓡 1)
        (fun _ : EuclideanHalfSpace 2 => stdPlane.orientation)
        (fun _ : EuclideanSpace ℝ (Fin 1) => stdLine.orientation) edge) ∧
    (¬ IsOutBoundary (𝓡∂ 2) (𝓡 1) (fun _ : EuclideanHalfSpace 2 => stdPlane.orientation)
        (fun _ : EuclideanSpace ℝ (Fin 1) => stdLine.orientation) edge ∧
      PositiveNormalPointsOutward (𝓡∂ 2) (𝓡 1)
        (fun _ : EuclideanHalfSpace 2 => stdPlane.orientation)
        (fun _ : EuclideanSpace ℝ (Fin 1) => stdLine.orientation) edge) :=
  ⟨⟨fun h => not_positiveNormalPointsInward_edge h.2.2.2.2, not_positiveNormalPointsInward_edge⟩,
    not_isOutBoundary_edge, positiveNormalPointsOutward_edge⟩

section Swap

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H') {M Y : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [TopologicalSpace Y] [ChartedSpace H' Y] {n : ℕ}

/-- Negating the last vector of a basis reverses its orientation. -/
theorem orientation_negLast {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : Basis (Fin (n + 1)) ℝ V) : (NormalSide.negLast c).orientation = -c.orientation := by
  rw [NormalSide.negLast, Basis.orientation_unitsSMul,
    Finset.prod_update_of_mem (Finset.mem_univ _)]
  simp

/-- For the reversed orientation of `M` the positive normals are the opposite vectors. -/
theorem isPositiveNormal_neg (o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (n + 1)))
    (σ : ∀ y : Y, Orientation ℝ (TangentSpace J y) (Fin n)) (ι : Y → M) (y : Y)
    (w : TangentSpace I (ι y)) (h : IsPositiveNormal I J o σ ι y w) :
    IsPositiveNormal I J (fun x => -o x) σ ι y (-w) := by
  obtain ⟨e, c, hc, hw, ho⟩ := h
  refine ⟨e, NormalSide.negLast c, fun i => ?_, ?_, ?_⟩
  · rw [NormalSide.negLast_castSucc, hc]
  · rw [NormalSide.negLast_last, hw]
  · show (NormalSide.negLast c).orientation = -o (ι y) ↔ _
    rw [orientation_negLast]
    exact ⟨fun h => ho.1 (neg_injective h), fun h => congrArg Neg.neg (ho.2 h)⟩

/-- Reversing the orientation of `M` turns an out-boundary into an in-boundary: the positive
normals change sign, so they point inward where they pointed outward. -/
theorem isInBoundary_neg_of_isOutBoundary
    (o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (n + 1)))
    (σ : ∀ y : Y, Orientation ℝ (TangentSpace J y) (Fin n)) (ι : Y → M)
    (h : IsOutBoundary I J o σ ι) : IsInBoundary I J (fun x => -o x) σ ι := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, h4, fun y => ?_⟩
  obtain ⟨w, hw, hout⟩ := h5 y
  exact ⟨-w, isPositiveNormal_neg I J o σ ι y w hw, by rwa [neg_neg]⟩

/-- Reversing the orientation of `M` turns an in-boundary into an out-boundary. -/
theorem isOutBoundary_neg_of_isInBoundary
    (o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (n + 1)))
    (σ : ∀ y : Y, Orientation ℝ (TangentSpace J y) (Fin n)) (ι : Y → M)
    (h : IsInBoundary I J o σ ι) : IsOutBoundary I J (fun x => -o x) σ ι := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, h4, fun y => ?_⟩
  obtain ⟨w, hw, hout⟩ := h5 y
  exact ⟨-w, isPositiveNormal_neg I J o σ ι y w hw, hout⟩

end Swap

section Cobordism

open ClosedOrientedManifold

universe u

variable {n : ℕ} {Y₀ Y₁ : ClosedOrientedManifold.{u} n}

/-- The outgoing end of an oriented cobordism is an out-boundary, in every dimension. -/
theorem isOutBoundary_inclOut (W : Cobordism Y₀ Y₁) :
    IsOutBoundary ((𝓡 n).prod (𝓡∂ 1)) (𝓡 n) W.orientation.toFun Y₁.orientation.toFun W.inclOut :=
  NormalSide.isOutBoundary_inclOut W

/-- The incoming end of an oriented cobordism is an in-boundary, in every dimension: it is the
outgoing end of the cobordism with the reversed orientation. -/
theorem isInBoundary_inclIn (W : Cobordism Y₀ Y₁) :
    IsInBoundary ((𝓡 n).prod (𝓡∂ 1)) (𝓡 n) W.orientation.toFun Y₀.orientation.toFun W.inclIn := by
  have h := isInBoundary_neg_of_isOutBoundary ((𝓡 n).prod (𝓡∂ 1)) (𝓡 n) _ _ _
    (NormalSide.isOutBoundary_inclOut W.dual)
  have ho : (fun x => -W.dual.orientation.toFun x) = W.orientation.toFun :=
    funext fun x => neg_neg (W.orientation.toFun x)
  rw [ho] at h
  exact h

/-- On a nonempty `Y` no map is both an in-boundary and an out-boundary: at a point, the positive
normals cannot point outward and inward. -/
theorem not_isInBoundary_and_isOutBoundary {M Y : Type*} [TopologicalSpace M]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) M]
    [IsManifold ((𝓡 n).prod (𝓡∂ 1)) ∞ M] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] [IsManifold (𝓡 n) ∞ Y] [Nonempty Y]
    (o : ∀ x : M, Orientation ℝ (TangentSpace ((𝓡 n).prod (𝓡∂ 1)) x) (Fin (n + 1)))
    (σ : ∀ y : Y, Orientation ℝ (TangentSpace (𝓡 n) y) (Fin n)) (ι : Y → M) :
    ¬ (IsInBoundary ((𝓡 n).prod (𝓡∂ 1)) (𝓡 n) o σ ι ∧
      IsOutBoundary ((𝓡 n).prod (𝓡∂ 1)) (𝓡 n) o σ ι) := by
  rintro ⟨hin, hout⟩
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  obtain ⟨w', hw', hi⟩ := hin.2.2.2.2 y
  obtain ⟨w, hw, ho⟩ := hout.2.2.2.2 y
  exact NormalSide.notOutAndIn o σ ι y w w' hw hw' ho hi

/-- Example in positive dimension: the circle `ℝ / ℤ` at height `1` of the cylinder
`(ℝ / ℤ) × [0, 1]` is an out-boundary of the cylinder. -/
theorem isOutBoundary_circle_top :
    IsOutBoundary ((𝓡 1).prod (𝓡∂ 1)) (𝓡 1) (FlatTorus.cylinder 1).orientation.toFun
      (FlatTorus.closedOriented 1).orientation.toFun
      (fun y : FlatTorus 1 => ((y, ⊤) : FlatTorus 1 × Icc (0 : ℝ) 1)) :=
  isOutBoundary_inclOut (FlatTorus.cylinder 1)

/-- Example in positive dimension: the circle `ℝ / ℤ` at height `0` of the cylinder
`(ℝ / ℤ) × [0, 1]` is an in-boundary of the cylinder. -/
theorem isInBoundary_circle_bot :
    IsInBoundary ((𝓡 1).prod (𝓡∂ 1)) (𝓡 1) (FlatTorus.cylinder 1).orientation.toFun
      (FlatTorus.closedOriented 1).orientation.toFun
      (fun y : FlatTorus 1 => ((y, ⊥) : FlatTorus 1 × Icc (0 : ℝ) 1)) :=
  isInBoundary_inclIn (FlatTorus.cylinder 1)

/-- Non-instance in positive dimension: the circle at height `0` of the cylinder is not an
out-boundary of the cylinder. -/
theorem not_isOutBoundary_circle_bot :
    ¬ IsOutBoundary ((𝓡 1).prod (𝓡∂ 1)) (𝓡 1) (FlatTorus.cylinder 1).orientation.toFun
      (FlatTorus.closedOriented 1).orientation.toFun
      (fun y : FlatTorus 1 => ((y, ⊥) : FlatTorus 1 × Icc (0 : ℝ) 1)) := fun h =>
  haveI : Nonempty (FlatTorus.closedOriented 1).carrier := ⟨fun _ : Fin 1 => (0 : UnitAddCircle)⟩
  not_isInBoundary_and_isOutBoundary _ _ _ ⟨isInBoundary_circle_bot, h⟩

/-- Non-instance in positive dimension: the circle at height `1` of the cylinder is not an
in-boundary of the cylinder. -/
theorem not_isInBoundary_circle_top :
    ¬ IsInBoundary ((𝓡 1).prod (𝓡∂ 1)) (𝓡 1) (FlatTorus.cylinder 1).orientation.toFun
      (FlatTorus.closedOriented 1).orientation.toFun
      (fun y : FlatTorus 1 => ((y, ⊤) : FlatTorus 1 × Icc (0 : ℝ) 1)) := fun h =>
  haveI : Nonempty (FlatTorus.closedOriented 1).carrier := ⟨fun _ : Fin 1 => (0 : UnitAddCircle)⟩
  not_isInBoundary_and_isOutBoundary _ _ _ ⟨h, isOutBoundary_circle_top⟩

end Cobordism

end BoundaryDirectionTests

namespace SurfaceGenusTests

open Set Topology Canon.Skein

/-- The polygon model of the closed surface of genus `g`, as a bordered surface without holes. -/
def closedModel (g : ℕ) : BorderedSurface where
  genus := g
  holes := 0
  hole i := i.elim0
  isEmbedding_hole i := i.elim0
  pairwise_disjoint_hole i := i.elim0

/-- The carrier of `closedModel g` is the whole polygon model `ClosedSurface g`. -/
def closedModelHomeomorph (g : ℕ) : (closedModel g).Carrier ≃ₜ Canon.Skein.ClosedSurface g where
  toFun x := x.1
  invFun x := ⟨x, fun i => i.elim0⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

/-- Invariance of domain for closed surfaces: a continuous injection of a nonempty compact
manifold into a connected Hausdorff manifold of the same dimension is onto. -/
theorem surjective_of_continuous_injective {E F M N : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N]
    [ChartedSpace F N] [CompactSpace M] [Nonempty M] [T2Space N] [ConnectedSpace N]
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F) {f : M → N} (hc : Continuous f)
    (hi : Function.Injective f) : Function.Surjective f := by
  have hopen : IsOpen (range f) := (InvarianceOfDomain.isOpenMap_of_charted hEF hc hi).isOpen_range
  have hclosed : IsClosed (range f) := (isCompact_range hc).isClosed
  exact range_eq_univ.1 (IsClopen.eq_univ ⟨hclosed, hopen⟩ (range_nonempty f))

/-- The torus `S¹ × S¹` is not homeomorphic to the sphere `ℂ ∪ {∞}`, which is simply connected. -/
theorem isEmpty_homeomorph_torus_sphere : IsEmpty (Circle × Circle ≃ₜ OnePoint ℂ) := by
  refine ⟨fun e => ?_⟩
  have e' : OnePoint ℂ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    onePointEquivSphereOfFinrankEq (by simp [Complex.finrank_real_complex])
  exact (Circle.isEmpty_homeomorph_prod_sphere Circle).false (e.trans e')

/-- The models of the torus charts and of the sphere charts are both real planes. -/
theorem finrank_torusModel :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) =
      Module.finrank ℝ ℂ := by
  simp [Complex.finrank_real_complex]

/-- The polygon model of genus `1` is the torus `S¹ × S¹`. -/
noncomputable def torusModelHomeomorph : Canon.Skein.ClosedSurface 1 ≃ₜ Circle × Circle :=
  (ClosedSurfaceSanity.skeinHomeomorph 1).trans ClosedSurfaceSanity.torusHomeomorph

/-- Having genus `g` is a property of the homeomorphism type. -/
theorem hasGenus_of_homeomorph {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']
    (e : S ≃ₜ S') {g : ℕ} (h : Surface.HasGenus S g) : Surface.HasGenus S' g := by
  obtain ⟨B, hB, ⟨f⟩⟩ := h
  exact ⟨B, hB, ⟨e.symm.trans f⟩⟩

/-- Homeomorphic spaces have the same genus. -/
theorem genus_eq_of_homeomorph {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']
    (e : S ≃ₜ S') : Surface.genus S = Surface.genus S' :=
  congrArg sInf (Set.ext fun _ => ⟨hasGenus_of_homeomorph e, hasGenus_of_homeomorph e.symm⟩)

/-- Example: the sphere `ℂ ∪ {∞}` is a surface of genus `0`. -/
theorem hasGenus_sphere : Surface.HasGenus (OnePoint ℂ) 0 :=
  Canon.Models.RiemannSphereOnePoint.hasGenus_sphere

/-- Example with boundary: the closed unit disc is a surface of genus `0`, the sphere minus one
open disc. -/
theorem hasGenus_closedDisc : Surface.HasGenus {z : ℂ | ‖z‖ ≤ 1} 0 :=
  OpenClosedDisc.hasGenus_disk

/-- Example with three boundary circles: the pair of pants, the closed unit disc minus two open
discs of radius `1 / 4`, is a surface of genus `0`; the genus does not count the boundary
circles. -/
theorem hasGenus_pants :
    Surface.HasGenus {z : ℂ | ‖z‖ ≤ 1 ∧ 1 / 4 ≤ ‖z - 1 / 2‖ ∧ 1 / 4 ≤ ‖z + 1 / 2‖} 0 :=
  OpenClosedPants.hasGenus_pants

/-- Example: the torus `S¹ × S¹` is a surface of genus `1`. -/
theorem hasGenus_torus : Surface.HasGenus (Circle × Circle) 1 :=
  ⟨closedModel 1, rfl, ⟨torusModelHomeomorph.symm.trans (closedModelHomeomorph 1).symm⟩⟩

/-- Non-instance: the torus is not a surface of genus `0`. A homeomorphism onto a sphere with
holes would be a continuous injection of the torus into the sphere, hence onto by invariance of
domain; but the torus is not a sphere. -/
theorem not_hasGenus_torus_zero : ¬ Surface.HasGenus (Circle × Circle) 0 := by
  rintro ⟨B, hB, ⟨e⟩⟩
  obtain ⟨genus, holes, hole, h1, h2⟩ := B
  dsimp only at hB
  subst hB
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) (Circle × Circle) :=
    prodChartedSpace (EuclideanSpace ℝ (Fin 1)) Circle (EuclideanSpace ℝ (Fin 1)) Circle
  let _ : ChartedSpace ℂ (OnePoint ℂ) := Canon.Models.RiemannSphereOnePoint.chartedSpace
  let f : Circle × Circle → OnePoint ℂ := fun x =>
    Canon.Models.RiemannSphereOnePoint.surfaceZeroHomeomorph (e x).1
  have hc : Continuous f := Canon.Models.RiemannSphereOnePoint.surfaceZeroHomeomorph.continuous.comp
    (continuous_subtype_val.comp e.continuous)
  have hi : Function.Injective f :=
    Canon.Models.RiemannSphereOnePoint.surfaceZeroHomeomorph.injective.comp
      (Subtype.val_injective.comp e.injective)
  have hs : Function.Surjective f := surjective_of_continuous_injective finrank_torusModel hc hi
  exact isEmpty_homeomorph_torus_sphere.false
    (hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hi, hs⟩))

/-- Non-instance: the sphere is not a surface of genus `1`. A homeomorphism onto a torus with
holes would be a continuous injection of the sphere into the torus, hence onto by invariance of
domain; but the sphere is not a torus. -/
theorem not_hasGenus_sphere_one : ¬ Surface.HasGenus (OnePoint ℂ) 1 := by
  rintro ⟨B, hB, ⟨e⟩⟩
  obtain ⟨genus, holes, hole, h1, h2⟩ := B
  dsimp only at hB
  subst hB
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) (Circle × Circle) :=
    prodChartedSpace (EuclideanSpace ℝ (Fin 1)) Circle (EuclideanSpace ℝ (Fin 1)) Circle
  let _ : ChartedSpace ℂ (OnePoint ℂ) := Canon.Models.RiemannSphereOnePoint.chartedSpace
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  let f : OnePoint ℂ → Circle × Circle := fun x => torusModelHomeomorph (e x).1
  have hc : Continuous f := torusModelHomeomorph.continuous.comp
    (continuous_subtype_val.comp e.continuous)
  have hi : Function.Injective f := torusModelHomeomorph.injective.comp
    (Subtype.val_injective.comp e.injective)
  have hs : Function.Surjective f :=
    surjective_of_continuous_injective finrank_torusModel.symm hc hi
  exact isEmpty_homeomorph_torus_sphere.false
    (hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hi, hs⟩)).symm

/-- The polygon model of genus `1` is not a surface of genus `0`. -/
theorem not_hasGenus_closedModel_one_zero : ¬ Surface.HasGenus (closedModel 1).Carrier 0 :=
  fun h => not_hasGenus_torus_zero
    (hasGenus_of_homeomorph ((closedModelHomeomorph 1).trans torusModelHomeomorph) h)

/-- The polygon model of genus `0` is not a surface of genus `1`. -/
theorem not_hasGenus_closedModel_zero_one : ¬ Surface.HasGenus (closedModel 0).Carrier 1 :=
  fun h => not_hasGenus_sphere_one
    (hasGenus_of_homeomorph ((closedModelHomeomorph 0).trans
      Canon.Models.RiemannSphereOnePoint.surfaceZeroHomeomorph) h)

/-- A surface with a genus is a Hausdorff space. -/
theorem t2Space_of_hasGenus {S : Type*} [TopologicalSpace S] {g : ℕ}
    (h : Surface.HasGenus S g) : T2Space S := by
  obtain ⟨B, -, ⟨e⟩⟩ := h
  have : T2Space B.Carrier := inferInstanceAs (T2Space (Subtype _))
  exact e.symm.t2Space

/-- The genus of the sphere is `0`. -/
theorem genus_sphere : Surface.genus (OnePoint ℂ) = 0 :=
  Nat.sInf_eq_zero.2 (Or.inl hasGenus_sphere)

/-- The genus of the closed disc is `0`. -/
theorem genus_closedDisc : Surface.genus {z : ℂ | ‖z‖ ≤ 1} = 0 :=
  Nat.sInf_eq_zero.2 (Or.inl hasGenus_closedDisc)

/-- The genus of the pair of pants is `0`. -/
theorem genus_pants :
    Surface.genus {z : ℂ | ‖z‖ ≤ 1 ∧ 1 / 4 ≤ ‖z - 1 / 2‖ ∧ 1 / 4 ≤ ‖z + 1 / 2‖} = 0 :=
  Nat.sInf_eq_zero.2 (Or.inl hasGenus_pants)

/-- The genus of the torus is `1`. -/
theorem genus_torus : Surface.genus (Circle × Circle) = 1 := by
  refine le_antisymm (Nat.sInf_le hasGenus_torus) ?_
  by_contra h
  have h0 : Surface.genus (Circle × Circle) = 0 := by omega
  rcases Nat.sInf_eq_zero.1 h0 with h | h
  · exact not_hasGenus_torus_zero h
  · exact (Set.eq_empty_iff_forall_notMem.1 h 1) hasGenus_torus

/-- The genus is the least `g` for which the surface has genus `g`. -/
theorem genus_le_of_hasGenus {S : Type*} [TopologicalSpace S] {g : ℕ}
    (h : Surface.HasGenus S g) : Surface.genus S ≤ g :=
  Nat.sInf_le h

/-- A space that has a genus has the genus `Surface.genus`. -/
theorem hasGenus_genus_of_hasGenus {S : Type*} [TopologicalSpace S] {g : ℕ}
    (h : Surface.HasGenus S g) : Surface.HasGenus S (Surface.genus S) :=
  Nat.sInf_mem (s := {g | Surface.HasGenus S g}) ⟨g, h⟩

/-- Every bordered polygon model has a point: a point of the closed model if there is no hole, a
boundary point of the first hole otherwise. -/
theorem nonempty_carrier (B : BorderedSurface) : Nonempty B.Carrier := by
  obtain ⟨genus, holes, hole, h1, h2⟩ := B
  rcases Nat.eq_zero_or_pos holes with rfl | hpos
  · exact ⟨⟨Quotient.mk _ ⟨0, by simp⟩, fun i => i.elim0⟩⟩
  · refine ⟨⟨hole ⟨0, hpos⟩ ⟨1, by simp⟩, fun i z hz h => ?_⟩⟩
    by_cases hi : i = ⟨0, hpos⟩
    · subst hi
      rw [(h1 _).injective h] at hz
      simp at hz
    · exact Set.disjoint_left.1 (h2 hi) ⟨z, rfl⟩ ⟨_, h.symm⟩

/-- Non-instance: the empty space has no genus. -/
theorem not_hasGenus_of_isEmpty (S : Type*) [TopologicalSpace S] [IsEmpty S] (g : ℕ) :
    ¬ Surface.HasGenus S g := by
  rintro ⟨B, -, ⟨e⟩⟩
  obtain ⟨x⟩ := nonempty_carrier B
  exact isEmptyElim (e.symm x)

/-- Where no `g` is a genus, `Surface.genus` takes the value `0`, which is then no genus: so for
the empty space. -/
theorem genus_of_isEmpty (S : Type*) [TopologicalSpace S] [IsEmpty S] : Surface.genus S = 0 :=
  Nat.sInf_eq_zero.2 (Or.inr (Set.eq_empty_of_forall_notMem fun g =>
    not_hasGenus_of_isEmpty S g))

end SurfaceGenusTests

namespace Surface.GenusAgreementSanity

/-- Property.  Any surface of type `(g, k, 0)` is also of genus `g` in the sense of the polygon
models with holes, so `Surface.genus` can be no larger than the genus. -/
theorem hasGenus_of_isOfType {M : Type*} [TopologicalSpace M] {g k : ℕ}
    (h : Surface.IsOfType M g k 0) : Surface.HasGenus M g := by
  obtain ⟨B, hB, -, e⟩ := Surface.BorderedModel.exists_borderedSurface h
  exact ⟨B, hB, e⟩

/-- The choice in the definition is empty: a space is a surface of at most one genus, whatever
the number and the position of the holes. -/
theorem hasGenus_unique {M : Type*} [TopologicalSpace M] {g g' : ℕ}
    (h : Surface.HasGenus M g) (h' : Surface.HasGenus M g') : g = g' :=
  FurtherTheory.SurfaceGenus.hasGenus_unique h h'

/-- A surface without boundary that has the genus `g` is the closed orientable surface of genus
`g`: a surface that is not orientable has no genus. -/
theorem isOfType_of_hasGenus {M : Type*} [TopologicalSpace M] {g : ℕ}
    (h : Surface.HasGenus M g) (hM : ∀ x : M, Surface.IsPlanarAt x) : Surface.IsOfType M g 0 0 :=
  FurtherTheory.SurfaceGenus.isOfType_of_hasGenus h hM

/-- Non-instance: the projective plane, the quotient of the sphere by the antipodal map, is a
compact connected surface that is not orientable, and it has no genus. -/
theorem not_hasGenus_projectivePlane {Y : Type*} [TopologicalSpace Y]
    {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Y} (hq : Topology.IsQuotientMap q)
    (hfib : ∀ x y, q x = q y ↔ y = x ∨ y = -x) (g : ℕ) : ¬ Surface.HasGenus Y g := fun h =>
  Surface.not_isOfType_of_antipodal hq hfib g 0 0 (isOfType_of_hasGenus h
    (Surface.isPlanarAt_of_antipodal hq hfib Surface.isPlanarAt_sphere))

/-- For a surface of some genus, the genus is the one `g` that the surface has: the least is the
only one. -/
theorem hasGenus_iff_eq_genus {M : Type*} [TopologicalSpace M] {g : ℕ}
    (h : Surface.HasGenus M g) (k : ℕ) : Surface.HasGenus M k ↔ k = Surface.genus M :=
  ⟨fun hk => (FurtherTheory.SurfaceGenus.genus_eq hk).symm, fun hk =>
    hk ▸ SurfaceGenusTests.hasGenus_genus_of_hasGenus h⟩

/-- A surface with a genus is compact. -/
theorem compactSpace_of_hasGenus {M : Type*} [TopologicalSpace M] {g : ℕ}
    (h : Surface.HasGenus M g) : CompactSpace M := by
  obtain ⟨B, -, ⟨e⟩⟩ := h
  have := FurtherTheory.SurfaceGenus.compactSpace_carrier B
  exact e.symm.compactSpace

/-- The `4 g`-gon with its edges glued has genus `g`, for every `g`. -/
theorem genus_closedSurface (g : ℕ) : Surface.genus (Canon.Skein.ClosedSurface g) = g :=
  StableMappingClass.Moduli.PolygonModel.genus_eq_of_isOfType
    (StableMappingClass.Moduli.PolygonModel.isOfType_closedSurface g)

/-- Removing open discs with disjoint closures does not change the genus: a surface of genus `g`
with `k` boundary circles has genus `g`. -/
theorem genus_eq_of_isOfType {M : Type*} [TopologicalSpace M] {g k : ℕ}
    (h : Surface.IsOfType M g k 0) : Surface.genus M = g :=
  FurtherTheory.SurfaceGenus.genus_eq (hasGenus_of_isOfType h)

/-- The number of boundary circles of a surface of type `(g, k, 0)` is `k`: the boundary, the set
of points without a planar neighbourhood, has `k` components. -/
theorem card_boundaryCircles {M : Type*} [TopologicalSpace M] {g k : ℕ}
    (h : Surface.IsOfType M g k 0) :
    Nat.card (ConnectedComponents {x : M // ¬ Surface.IsPlanarAt x}) = k := by
  obtain ⟨D, P, hD, hdisj, hDP, -, ⟨e⟩⟩ := h
  exact Surface.card_connectedComponents_not_isPlanarAt_of_homeomorph (M := Surface.standard g)
    D (P : Set (Surface.standard g)) (fun x => Surface.StandardModel.exists_chart g x)
    (fun j => (hD j).continuous) (fun j => (hD j).injective) hdisj P.finite_toSet hDP e

/-- The second form of the definition in the source: `χ(M) + k = 2 - 2 g`, with `k` the number of
boundary circles. -/
theorem eulerCharacteristic_add_boundaryCircles {M : Type} [TopologicalSpace M] {g k : ℕ}
    (h : Surface.IsOfType M g k 0) :
    AlgebraicTopology.eulerCharacteristic M +
      (Nat.card (ConnectedComponents {x : M // ¬ Surface.IsPlanarAt x}) : ℤ) =
        2 - 2 * (Surface.genus M : ℤ) := by
  rw [h.eulerCharacteristic_eq_of_compact.2, card_boundaryCircles h, genus_eq_of_isOfType h]
  ring

/-- The source's example: a surface of genus `4` with four boundary circles.  It exists, its genus
is `4` and no other, and its Euler characteristic is `-10`. -/
theorem exists_genus_four_four_circles :
    ∃ M : Set (Surface.standard 4),
      Surface.genus M = 4 ∧ (∀ g, Surface.HasGenus M g ↔ g = 4) ∧
      Nat.card (ConnectedComponents {x : M // ¬ Surface.IsPlanarAt x}) = 4 ∧
      AlgebraicTopology.eulerCharacteristic M = -10 := by
  obtain ⟨x⟩ : Nonempty (Surface.standard 4) :=
    (Surface.StandardModel.isPathConnected_carrier 4).nonempty.to_subtype
  obtain ⟨D, P, hD, hdisj, hDP, hP⟩ := Surface.exists_discs_points
    (X := Surface.standard 4) (x := x) (Surface.StandardModel.exists_chart 4 x) 4 0
  refine ⟨((⋃ j, D j '' Metric.ball 0 1) ∪ (P : Set (Surface.standard 4)))ᶜ, ?_⟩
  have h : Surface.IsOfType
      ↥((⋃ j, D j '' Metric.ball 0 1) ∪ (P : Set (Surface.standard 4)))ᶜ 4 4 0 :=
    ⟨D, P, hD, hdisj, hDP, hP, ⟨Homeomorph.refl _⟩⟩
  refine ⟨genus_eq_of_isOfType h, fun g => ?_, card_boundaryCircles h, ?_⟩
  · rw [hasGenus_iff_eq_genus (hasGenus_of_isOfType h), genus_eq_of_isOfType h]
  · rw [h.eulerCharacteristic_eq_of_compact.2]
    norm_num

/-- The genus is the same as `Surface.borderedGenus` on every compact surface of type `(g, k, 0)`,
with or without boundary circles. -/
theorem genus_eq_borderedGenus_of_isOfType {M : Type*} [TopologicalSpace M] {g k : ℕ}
    (h : Surface.IsOfType M g k 0) : Surface.genus M = Surface.borderedGenus M := by
  rw [genus_eq_of_isOfType h, Surface.borderedGenus]
  have hset : {g' | ∃ k, Surface.IsOfType M g' k 0} = {g} :=
    Set.ext fun g' => ⟨fun ⟨_, hk⟩ => hk.genus_unique h, fun hg => ⟨k, hg ▸ h⟩⟩
  rw [hset, csInf_singleton]

/-- The genus agrees with the genus of a surface of type `(g, 0, 0)`, read as the least such `g`,
on closed surfaces. -/
theorem genus_eq_borderedGenus {M : Type*} [TopologicalSpace M] {g : ℕ}
    (h : Surface.IsOfType M g 0 0) : Surface.genus M = Surface.borderedGenus M :=
  genus_eq_borderedGenus_of_isOfType h

end Surface.GenusAgreementSanity

namespace ClosedOrientedManifold.DisjointUnionTests

open Set Function Manifold CategoryTheory SmoothCob SmoothCob.SumObject
open scoped Manifold ContDiff unitInterval

universe u

variable {n : ℕ} {Y Y' Z Z' : ClosedOrientedManifold.{u} n} {i : Y → Z} {i' : Y' → Z}

/-- Example: the sum of two closed oriented manifolds, with the orientations of its two parts, is
their disjoint union along the two inclusions. -/
theorem isDisjointUnion_inl_inr (Y Y' : ClosedOrientedManifold.{u} n) :
    IsDisjointUnion (Y := Y) (Y' := Y') (Z := sum Y Y') Sum.inl Sum.inr :=
  isDisjointUnion_sum Y Y'

/-- Every disjoint union is that one: `Z` is the disjoint union of `Y` and `Y'` along `i` and `i'`
exactly when `i` and `i'` together are an orientation-preserving diffeomorphism of the sum onto
`Z`. -/
theorem isDisjointUnion_iff_orientedDiffeomorph :
    IsDisjointUnion i i' ↔ ∃ φ : OrientedDiffeomorph (sum Y Y') Z,
      ⇑φ.toDiffeomorph = Sum.elim i i' :=
  isDisjointUnion_iff.trans ⟨fun ⟨φ, h⟩ => ⟨⟨φ.toDiffeo, φ.isPreservedBy⟩, h⟩,
    fun ⟨φ, h⟩ => ⟨⟨φ.toDiffeomorph, φ.isPreservedBy, φ.isPreservedBy.symm_diffeomorph⟩, h⟩⟩

/-- The empty manifold is a unit: `Z` is the disjoint union of `Y` and an empty manifold exactly
when `i` is an orientation-preserving diffeomorphism of `Y` onto `Z`. -/
theorem isDisjointUnion_empty_iff [IsEmpty Y'] :
    IsDisjointUnion i i' ↔ ∃ φ : OrientedDiffeomorph Y Z, ⇑φ.toDiffeomorph = i :=
  isDisjointUnion_iff_of_isEmpty.trans ⟨fun ⟨φ, h⟩ => ⟨⟨φ.toDiffeo, φ.isPreservedBy⟩, h⟩,
    fun ⟨φ, h⟩ => ⟨⟨φ.toDiffeomorph, φ.isPreservedBy, φ.isPreservedBy.symm_diffeomorph⟩, h⟩⟩

/-- Example: the sphere `S⁰` is the disjoint union of a positive and a negative point. -/
theorem isDisjointUnion_zeroSphere :
    IsDisjointUnion (Y := signedOrientedPoint true) (Y' := signedOrientedPoint false)
      (Z := zeroSphere) Sum.inl Sum.inr := by
  have hp : ∀ b : Module.Basis (Fin 0) ℝ (EuclideanSpace ℝ (Fin 0)),
      b.orientation = positiveOrientation := Module.Basis.orientation_isEmpty
  refine ⟨.sumInl, .sumInr, fun _ b b' _ => iff_of_true (hp b) (hp b'), fun _ b b' _ => ?_,
    isCompl_range_inl_range_inr⟩
  exact iff_of_false (fun h => Module.Ray.ne_neg_self _ ((hp b).symm.trans h))
    fun h => Module.Ray.ne_neg_self _ ((hp b').symm.trans h)

/-- Non-instance: it is not the disjoint union of two positive points. -/
theorem not_isDisjointUnion_zeroSphere :
    ¬ IsDisjointUnion (Y := signedOrientedPoint true) (Y' := signedOrientedPoint true)
      (Z := zeroSphere) Sum.inl Sum.inr := fun h =>
  have : Nonempty (signedOrientedPoint true) := ⟨(0 : EuclideanSpace ℝ (Fin 0))⟩
  h.symm.not_isPreservedBy_neg isDisjointUnion_zeroSphere.2.2.2.1

/-- Non-instance: a connected manifold is not the disjoint union of two nonempty ones. -/
theorem not_isDisjointUnion_of_connected [PreconnectedSpace Z] [Nonempty Y] [Nonempty Y'] :
    ¬ IsDisjointUnion i i' :=
  not_isDisjointUnion_of_preconnectedSpace

namespace Cobordism

open ClosedOrientedManifold.Cobordism MonoidalCategory

variable {Y₀ Y₁ Y₀' Y₁' Z₀ Z₁ : ClosedOrientedManifold.{u} n} {V : Cobordism Z₀ Z₁}
  {W : Cobordism Y₀ Y₁} {W' : Cobordism Y₀' Y₁'} {a : Y₀ → Z₀} {a' : Y₀' → Z₀} {b : Y₁ → Z₁}
  {b' : Y₁' → Z₁}

/-- The disjoint union of cobordisms is the tensor product of the bordism category: `V` is the
disjoint union of `W` and `W'`, along the inclusions into the sums of their ends, exactly when its
class is the tensor product of their classes. -/
theorem isDisjointUnion_iff_tensor {X₀ X₁ X₀' X₁' : SmoothCob.{u} n}
    {W : Cobordism X₀.toManifold X₁.toManifold} {W' : Cobordism X₀'.toManifold X₁'.toManifold}
    {V : Cobordism (X₀ ⊗ X₀').toManifold (X₁ ⊗ X₁').toManifold} :
    V.IsDisjointUnion W W' Sum.inl Sum.inr Sum.inl Sum.inr ↔
      @Eq (X₀ ⊗ X₀' ⟶ X₁ ⊗ X₁') ((W.toClass : X₀ ⟶ X₁) ⊗ₘ (W'.toClass : X₀' ⟶ X₁')) V.toClass :=
  isDisjointUnion_iff_tensorHom

/-- The ends of a disjoint union are the disjoint unions of the ends. -/
theorem isDisjointUnion_ends (h : V.IsDisjointUnion W W' a a' b b') :
    ClosedOrientedManifold.IsDisjointUnion a a' ∧ ClosedOrientedManifold.IsDisjointUnion b b' :=
  h.ends

/-- A disjoint union of two cobordisms is unique up to an orientation-preserving diffeomorphism
that fixes the ends. -/
theorem isDisjointUnion_unique {V' : Cobordism Z₀ Z₁} (h : V.IsDisjointUnion W W' a a' b b')
    (h' : V'.IsDisjointUnion W W' a a' b b') : V.Diffeomorphic V' :=
  h.diffeomorphic h'

/-- Example: the cylinder of `f ⊔ f'` is the disjoint union of the cylinders of `f` and `f'`. -/
theorem isDisjointUnion_cylinders {V : Cobordism (sum Y₀ Y₀') (sum Y₁ Y₁')} {f : Y₀ → Y₁}
    {f' : Y₀' → Y₁'} (hf : Surjective f) (hf' : Surjective f')
    (hV : V.IsMappingCylinderFun (Sum.map f f')) (hW : W.IsMappingCylinderFun f)
    (hW' : W'.IsMappingCylinderFun f') :
    V.IsDisjointUnion W W' Sum.inl Sum.inr Sum.inl Sum.inr :=
  isDisjointUnion_of_isMappingCylinderFun hf hf' hV hW hW'

/-- Non-instance: a connected cobordism is not the disjoint union of two nonempty ones. -/
theorem not_isDisjointUnion_of_connected [PreconnectedSpace V.W] [Nonempty W.W] [Nonempty W'.W] :
    ¬ V.IsDisjointUnion W W' a a' b b' :=
  ClosedOrientedManifold.Cobordism.not_isDisjointUnion_of_preconnectedSpace

end Cobordism

end ClosedOrientedManifold.DisjointUnionTests
