import Canon.Geometry.Manifold.Chain.Intersection.Submanifold
import Canon.Models.TorusMeridianLongitude
import Canon.Lemmas.ComplementaryLemmas.Manifold.IntervalEndpoint

open scoped Manifold ContDiff

namespace SubmanifoldIntersectionTests

open Manifold

/-- The zero-dimensional quadrant has one point.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §10.7.
See more: Cohen, Bundles, Manifolds, and Homotopy, Definition 8.2; Nicolaescu, Lectures on the
Geometry of Manifolds, Definition 7.3.11; Cohen, Bundles, Homotopy, and Manifolds.
Catalogue: ht-def-intersection-number. -/
instance subsingleton_quadrant : Subsingleton (EuclideanQuadrant 0) :=
  ⟨fun _ _ ↦ Subtype.ext (PiLp.ext fun i ↦ i.elim0)⟩

/-- `Fin (0 + 0)`, the index type of top forms in dimension `0 + 0`, is empty.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §10.7.
See more: Cohen, Bundles, Manifolds, and Homotopy, Definition 8.2; Nicolaescu, Lectures on the
Geometry of Manifolds, Definition 7.3.11; Cohen, Bundles, Homotopy, and Manifolds.
Catalogue: ht-def-intersection-number. -/
instance isEmpty_fin_zero_add_zero : IsEmpty (Fin (0 + 0)) := Fin.isEmpty'

/-- The zero-dimensional quadrant is compact (it is finite).

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §10.7.
See more: Cohen, Bundles, Manifolds, and Homotopy, Definition 8.2; Nicolaescu, Lectures on the
Geometry of Manifolds, Definition 7.3.11; Cohen, Bundles, Homotopy, and Manifolds.
Catalogue: ht-def-intersection-number. -/
instance compactSpace_quadrant : CompactSpace (EuclideanQuadrant 0) := Finite.compactSpace

/-- The standard orientation of `ℝ⁰`, the orientation of its (empty) standard basis.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §10.7.
See more: Cohen, Bundles, Manifolds, and Homotopy, Definition 8.2; Nicolaescu, Lectures on the
Geometry of Manifolds, Definition 7.3.11; Cohen, Bundles, Homotopy, and Manifolds.
Catalogue: ht-def-intersection-number. -/
noncomputable def std0 : Orientation ℝ (EuclideanSpace ℝ (Fin 0)) (Fin 0) :=
  (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis.orientation

/-- The point of the point `M = ℝ⁰`, as a compact oriented `0`-manifold mapped into `M`, with the
orientation `o` at its point.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §10.7.
See more: Cohen, Bundles, Manifolds, and Homotopy, Definition 8.2; Nicolaescu, Lectures on the
Geometry of Manifolds, Definition 7.3.11; Cohen, Bundles, Homotopy, and Manifolds.
Catalogue: ht-def-intersection-number. -/
noncomputable def pointMap (o : Orientation ℝ (EuclideanSpace ℝ (Fin 0)) (Fin 0)) :
    OrientedCornerMap.{0} 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 0)) 0 where
  carrier := EuclideanQuadrant 0
  orientation := fun _ ↦ o
  orientation_coordChange := fun _ ↦
    Filter.Eventually.of_forall fun _ e _ ↦ Orientation.map_of_isEmpty (x := o) (f := e)
  toFun := fun _ ↦ 0
  contMDiff_toFun := contMDiff_const

/-- The volume form of the point `M = ℝ⁰` with the constant value `c ≠ 0` (of degree
`0 + 0 = dim M`); its class orients `M`, positively for `c > 0`.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §10.7.
See more: Cohen, Bundles, Manifolds, and Homotopy, Definition 8.2; Nicolaescu, Lectures on the
Geometry of Manifolds, Definition 7.3.11; Cohen, Bundles, Homotopy, and Manifolds.
Catalogue: ht-def-intersection-number. -/
noncomputable def pointVolume (c : ℝ) (hc : c ≠ 0) :
    VolumeForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 0)) (0 + 0) where
  toFun := fun _ ↦ AlternatingMap.constOfIsEmpty ℝ _ (Fin (0 + 0)) c
  finrank_eq := by simp
  ne_zero := fun _ h ↦ hc
    (congrArg (fun f ↦ f (fun i : Fin (0 + 0) ↦ (i.elim0 : EuclideanSpace ℝ (Fin 0)))) h)
  contMDiffOn_coord := fun _ _ ↦ contMDiffOn_const

open Classical in
/-- The count in dimension `0`: for the point `M` oriented by `c` and the points `A`, `B` oriented
by `oA`, `oB`, the intersection number is the single sign `ε_A ε_B sign c`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §10.7.
See more: Cohen, Bundles, Manifolds, and Homotopy, Definition 8.2; Nicolaescu, Lectures on the
Geometry of Manifolds, Definition 7.3.11; Cohen, Bundles, Homotopy, and Manifolds.
Catalogue: ht-def-intersection-number. -/
theorem point_intersectionNumber (c : ℝ) (hc : c ≠ 0)
    (oA oB : Orientation ℝ (EuclideanSpace ℝ (Fin 0)) (Fin 0)) :
    submanifoldIntersectionNumber (Quotient.mk _ (pointVolume c hc)) (pointMap oA) (pointMap oB) =
      (if oA = std0 then 1 else -1) * (if oB = std0 then 1 else -1) *
        ((SignType.sign c : SignType) : ℤ) := by
  unfold submanifoldIntersectionNumber OrientedCornerMap.intersectionNumber
  rw [finsum_eq_single _
    (((0 : EuclideanQuadrant 0), (0 : EuclideanQuadrant 0)) :
      (pointMap oA).carrier × (pointMap oB).carrier)
    (fun pq h ↦ absurd (Prod.ext (Subsingleton.elim (α := EuclideanQuadrant 0) _ _)
      (Subsingleton.elim (α := EuclideanQuadrant 0) _ _)) h)]
  rw [finsum_eq_if, intersectionSign_orientationAt_mk]
  simp [pointMap, pointVolume, std0]
  rfl

/-- Matching orientations of `A`, `B` and `M` give `A · B = 1`: the point and all of `M`
(here `a = b = m = 0`) with matching orientation.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §10.7.
See more: Cohen, Bundles, Manifolds, and Homotopy, Definition 8.2; Nicolaescu, Lectures on the
Geometry of Manifolds, Definition 7.3.11; Cohen, Bundles, Homotopy, and Manifolds.
Catalogue: ht-def-intersection-number. -/
theorem point_intersectionNumber_std :
    submanifoldIntersectionNumber (Quotient.mk _ (pointVolume 1 one_ne_zero)) (pointMap std0)
      (pointMap std0) = 1 := by
  rw [point_intersectionNumber]
  simp

/-- Reversing the orientation of `B` alone reverses the sign: `A · B = -1`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §10.7.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Definition 7.3.11; Cohen, Bundles,
Homotopy, and Manifolds, Definition 8.2; Friedl, Algebraic topology I-VI.
Catalogue: ht-def-intersection-number. -/
theorem point_intersectionNumber_neg_right :
    submanifoldIntersectionNumber (Quotient.mk _ (pointVolume 1 one_ne_zero)) (pointMap std0)
      (pointMap (-std0)) = -1 := by
  rw [point_intersectionNumber]
  simp [(Module.Ray.ne_neg_self std0).symm]

/-- Reversing the orientation of `A` alone reverses the sign: `A · B = -1`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §10.7.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Definition 7.3.11; Cohen, Bundles,
Homotopy, and Manifolds, Definition 8.2; Friedl, Algebraic topology I-VI.
Catalogue: ht-def-intersection-number. -/
theorem point_intersectionNumber_neg_left :
    submanifoldIntersectionNumber (Quotient.mk _ (pointVolume 1 one_ne_zero)) (pointMap (-std0))
      (pointMap std0) = -1 := by
  rw [point_intersectionNumber]
  simp [(Module.Ray.ne_neg_self std0).symm]

/-- Reversing the orientation of `M` alone reverses the sign: `A · B = -1`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §10.7.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Definition 7.3.11; Cohen, Bundles,
Homotopy, and Manifolds, Definition 8.2; Friedl, Algebraic topology I-VI.
Catalogue: ht-def-intersection-number. -/
theorem point_intersectionNumber_neg_ambient :
    submanifoldIntersectionNumber (Quotient.mk _ (pointVolume (-1) (by norm_num)))
      (pointMap std0) (pointMap std0) = -1 := by
  rw [point_intersectionNumber]
  simp

/-- Reversing all three orientations also reverses the sign (`(-1)³ = -1`): the count is not a
product of two of the orientations only.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §10.7.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Definition 7.3.11; Cohen, Bundles,
Homotopy, and Manifolds, Definition 8.2; Friedl, Algebraic topology I-VI.
Catalogue: ht-def-intersection-number. -/
theorem point_intersectionNumber_neg_all :
    submanifoldIntersectionNumber (Quotient.mk _ (pointVolume (-1) (by norm_num)))
      (pointMap (-std0)) (pointMap (-std0)) = -1 := by
  rw [point_intersectionNumber]
  simp [(Module.Ray.ne_neg_self std0).symm]

/-- The point of the point is a smooth embedding: an immersion, with charts the identity and the
complement `ℝ⁰`, and a topological embedding.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §10.7.
See more: Druţu, Kapovich, Geometric Group Theory; Ranicki, Algebraic and Geometric Surgery; Michor,
Topics in Differential Geometry.
Catalogue: ht-def-intersection-number. -/
theorem pointMap_isSmoothEmbedding (o : Orientation ℝ (EuclideanSpace ℝ (Fin 0)) (Fin 0)) :
    IsSmoothEmbedding (modelWithCornersEuclideanQuadrant 0) 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) ∞
      (pointMap o).toFun := by
  have : Subsingleton (pointMap o).carrier := subsingleton_quadrant
  refine ⟨⟨EuclideanSpace ℝ (Fin 0), inferInstance, inferInstance, fun x ↦ ?_⟩,
    Topology.IsEmbedding.of_subsingleton _⟩
  exact IsImmersionAtOfComplement.mk_of_charts
    (ContinuousLinearEquiv.ofFinrankEq (by simp))
    (chartAt (EuclideanQuadrant 0) x) (chartAt (EuclideanSpace ℝ (Fin 0)) ((pointMap o).toFun x))
    (mem_chart_source _ _) (mem_chart_source _ _)
    (IsManifold.chart_mem_maximalAtlas _) (IsManifold.chart_mem_maximalAtlas _)
    (fun _ _ ↦ by rw [chartAt_self_eq]; exact Set.mem_univ _) (fun _ _ ↦ Subsingleton.elim _ _)

/-- The zero-dimensional quadrant, as a manifold with corners, has empty boundary.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §10.7.
See more: Druţu, Kapovich, Geometric Group Theory; Ranicki, Algebraic and Geometric Surgery; Michor,
Topics in Differential Geometry.
Catalogue: ht-def-intersection-number. -/
theorem boundary_quadrant_zero :
    (modelWithCornersEuclideanQuadrant 0).boundary (EuclideanQuadrant 0) = ∅ := by
  ext x
  simp only [ModelWithCorners.boundary, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rw [← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  show extChartAt _ x x ∈ interior (Set.range _)
  rw [show Set.range (modelWithCornersEuclideanQuadrant 0) = Set.univ from
    Set.eq_univ_of_forall fun _ ↦ ⟨0, Subsingleton.elim _ _⟩, interior_univ]
  trivial

/-- The points `A`, `B` of the point `M` stand in the regime of Definition 10.31, whatever their
orientations: `M` is compact, `A` and `B` are connected, `A` is properly embedded, `B` is a
closed submanifold in the interior of `M`, and `A`, `B` are transverse (`a + b = m = 0`).
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §10.7.
See more: Robbin, Salamon, Introduction to Differential Topology; Nicolaescu, Lectures on the Geometry
of Manifolds, Definition 7.3.11.
Catalogue: ht-def-intersection-number. -/
theorem point_regime (oA oB : Orientation ℝ (EuclideanSpace ℝ (Fin 0)) (Fin 0)) :
    IsSubmanifoldIntersectionRegime (pointMap oA) (pointMap oB) := by
  refine ⟨Finite.compactSpace, inferInstance, ?_, ?_, ⟨pointMap_isSmoothEmbedding oA, ?_⟩,
    ⟨pointMap_isSmoothEmbedding oB, boundary_quadrant_zero, ?_⟩, ?_⟩
  · show ConnectedSpace (EuclideanQuadrant 0)
    infer_instance
  · show ConnectedSpace (EuclideanQuadrant 0)
    infer_instance
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty, Set.preimage_empty]
    exact boundary_quadrant_zero.symm
  · rw [ModelWithCorners.interior_eq_univ]
    exact Set.subset_univ _
  · intro x _ p _
    refine ⟨mdifferentiableAt_const, mdifferentiableAt_const, ?_⟩
    exact eq_top_iff.2 fun v _ ↦ by rw [Subsingleton.elim v 0]; exact zero_mem _

/-- In the standard regime, with matching orientations, `A · B = 1` (a point
and all of `M`, here `a = b = m = 0`).
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §10.7.
See more: Cohen, Bundles, Manifolds, and Homotopy, Definition 8.2; Nicolaescu, Lectures on the
Geometry of Manifolds, Definition 7.3.11; Cohen, Bundles, Homotopy, and Manifolds.
Catalogue: ht-def-intersection-number. -/
theorem point_regime_and_intersectionNumber :
    IsSubmanifoldIntersectionRegime (pointMap std0) (pointMap std0) ∧
      submanifoldIntersectionNumber (Quotient.mk _ (pointVolume 1 one_ne_zero)) (pointMap std0)
        (pointMap std0) = 1 :=
  ⟨point_regime _ _, point_intersectionNumber_std⟩

/-- Two points mapped onto the one point of `M = ℝ⁰`: a compact oriented `0`-manifold with a smooth
map to `M` that is not an embedding (and not connected).

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §10.7.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Definition 7.3.11; Cohen, Bundles,
Homotopy, and Manifolds, Definition 8.2; Friedl, Algebraic topology I-VI.
Catalogue: ht-def-intersection-number. -/
noncomputable def twoPoints :
    OrientedCornerMap.{0} 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 0)) 0 where
  carrier := EuclideanQuadrant 0 ⊕ EuclideanQuadrant 0
  orientation := fun _ ↦ std0
  orientation_coordChange := fun _ ↦
    Filter.Eventually.of_forall fun _ e _ ↦ Orientation.map_of_isEmpty (x := std0) (f := e)
  toFun := fun _ ↦ 0
  contMDiff_toFun := contMDiff_const

/-- Non-example: two points folded onto one are not a properly embedded submanifold (the map is
not injective), so the pair is outside the regime of Definition 10.31; the bare count would
take both points.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §10.7.
See more: Druţu, Kapovich, Geometric Group Theory; Ranicki, Algebraic and Geometric Surgery; Michor,
Topics in Differential Geometry.
Catalogue: ht-def-intersection-number. -/
theorem not_regime_twoPoints :
    ¬ twoPoints.IsProperlyEmbedded ∧
      ¬ IsSubmanifoldIntersectionRegime twoPoints (pointMap std0) := by
  have h : ¬ twoPoints.IsProperlyEmbedded := fun h ↦
    Sum.inl_ne_inr (h.isSmoothEmbedding.isEmbedding.injective
      (a₁ := (Sum.inl 0 : twoPoints.carrier)) (a₂ := (Sum.inr 0 : twoPoints.carrier)) rfl)
  exact ⟨h, fun hr ↦ h hr.2.2.2.2.1⟩

end SubmanifoldIntersectionTests

namespace SubmanifoldIntersectionTorusTests

attribute [local instance] LagrangianTorusModel.fact_period_pos
  LagrangianTorusModel.translationCharts LagrangianTorusModel.isManifold_translationCharts

open Manifold LagrangianTorusModel TorusMeridianLongitude

open Classical in
/-- The count for the meridian oriented by `oA` and the longitude oriented by `oB`, on `T²`
oriented by the class of a volume form `vol`: the single point `(0, 0)` contributes
`ε_A ε_B sign vol(e₁, e₂)`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §10.7.
See more: Cohen, Bundles, Manifolds, and Homotopy, Definition 8.2; Nicolaescu, Lectures on the
Geometry of Manifolds, Definition 7.3.11; Cohen, Bundles, Homotopy, and Manifolds.
Catalogue: ht-def-intersection-number. -/
theorem mer_lon_intersectionNumber_vol (vol : VolumeForm (𝓡 2) Y2 (1 + 1))
    (oA oB : Orientation ℝ (EuclideanSpace ℝ (Fin 1)) (Fin 1)) :
    submanifoldIntersectionNumber (Quotient.mk _ vol) (merMap oA) (lonMap oB) =
      (if oA = std1 then 1 else -1) * (if oB = std1 then 1 else -1) *
        ((SignType.sign (vol.toFun (mer base)
          (Fin.append (fun _ : Fin 1 ↦ pt 1 0) (fun _ : Fin 1 ↦ pt 0 1))) : SignType) : ℤ) := by
  unfold submanifoldIntersectionNumber OrientedCornerMap.intersectionNumber
  rw [finsum_eq_single _ ((base, base) : (merMap oA).carrier × (lonMap oB).carrier)
    (fun pq hpq ↦ ?_)]
  · rw [finsum_eq_if, if_pos (show (merMap oA).toFun base = (lonMap oB).toFun base from rfl),
      intersectionSign_orientationAt_mk]
    have h : (Fin.append
        (fun i ↦ (mfderiv (modelWithCornersEuclideanQuadrant 1) (𝓡 2) mer base
          (EuclideanSpace.basisFun (Fin 1) ℝ i) : EuclideanSpace ℝ (Fin 2)))
        (fun j ↦ (mfderiv (modelWithCornersEuclideanQuadrant 1) (𝓡 2) lon base
          (EuclideanSpace.basisFun (Fin 1) ℝ j) : EuclideanSpace ℝ (Fin 2)))) =
        Fin.append (fun _ : Fin 1 ↦ pt 1 0) (fun _ : Fin 1 ↦ pt 0 1) := by
      rw [mfderiv_mer, mfderiv_lon]
      congr 1
      · funext i
        rw [Subsingleton.elim i 0]
        exact (dMer_apply _).trans (by simp)
      · funext j
        rw [Subsingleton.elim j 0]
        exact (dLon_apply _).trans (by simp)
    change (if oA = std1 then 1 else -1) * (if oB = std1 then 1 else -1) *
      ((SignType.sign (vol.toFun (mer base) (Fin.append
        (fun i ↦ (mfderiv (modelWithCornersEuclideanQuadrant 1) (𝓡 2) mer base
          (EuclideanSpace.basisFun (Fin 1) ℝ i) : EuclideanSpace ℝ (Fin 2)))
        (fun j ↦ (mfderiv (modelWithCornersEuclideanQuadrant 1) (𝓡 2) lon base
          (EuclideanSpace.basisFun (Fin 1) ℝ j) : EuclideanSpace ℝ (Fin 2))))) :
            SignType) : ℤ) = _
    rw [h]
    rfl
  · rw [finsum_eq_if, if_neg]
    intro hc
    obtain ⟨h1, h2⟩ := (mer_eq_lon_iff pq.1 pq.2).1 hc
    exact hpq (Prod.ext h1 h2)

open Classical in
/-- The count for the meridian oriented by `oA` and the longitude oriented by `oB`, on `T²`
oriented by `dx ∧ dy`: `ε_A ε_B sign det(e₁, e₂) = ε_A ε_B`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §10.7.
See more: Cohen, Bundles, Manifolds, and Homotopy, Definition 8.2; Nicolaescu, Lectures on the
Geometry of Manifolds, Definition 7.3.11; Cohen, Bundles, Homotopy, and Manifolds.
Catalogue: ht-def-intersection-number. -/
theorem mer_lon_intersectionNumber (oA oB : Orientation ℝ (EuclideanSpace ℝ (Fin 1)) (Fin 1)) :
    submanifoldIntersectionNumber torusOrientation (merMap oA) (lonMap oB) =
      (if oA = std1 then 1 else -1) * (if oB = std1 then 1 else -1) := by
  rw [torusOrientation, mer_lon_intersectionNumber_vol]
  erw [volY2_mer_lon]
  rw [sign_one]
  simp

/-- The orientation of `M` does work at the torus: with `T²` oriented by `-dx ∧ dy`, the
meridian and the longitude (standard orientations) meet with number `-1`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §10.7.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Definition 7.3.11; Cohen, Bundles,
Homotopy, and Manifolds, Definition 8.2; Friedl, Algebraic topology I-VI.
Catalogue: ht-def-intersection-number. -/
theorem meridian_intersectionNumber_longitude_reversedTorus :
    submanifoldIntersectionNumber torusOrientationNeg meridian longitude = -1 := by
  rw [torusOrientationNeg, meridian, longitude, mer_lon_intersectionNumber_vol]
  erw [volY2neg_mer_lon]
  rw [Left.sign_neg, sign_one]
  simp

/-- The meridian and the longitude stand in the regime of Definition 10.31: `T²` is compact,
the circles are connected, the meridian is properly embedded (`∂S¹ = ∅`), the longitude is a
closed submanifold in the interior of `T²`, and the two are transverse: `(1, 0)` and `(0, 1)`
span `ℝ²`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §10.7.
See more: Robbin, Salamon, Introduction to Differential Topology; Nicolaescu, Lectures on the Geometry
of Manifolds, Definition 7.3.11.
Catalogue: ht-def-intersection-number. -/
theorem meridian_longitude_regime : IsSubmanifoldIntersectionRegime meridian longitude := by
  refine ⟨inferInstance, inferInstance, ?_, ?_, ⟨isSmoothEmbedding_mer, ?_⟩,
    ⟨isSmoothEmbedding_lon, boundary_S, ?_⟩, isTransverse_mer_lon⟩
  · show ConnectedSpace S
    infer_instance
  · show ConnectedSpace S
    infer_instance
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty, Set.preimage_empty]
    exact boundary_S.symm
  · rw [ModelWithCorners.interior_eq_univ]
    exact Set.subset_univ _

/-- *Meridian · longitude = 1*: with the orientations of `T²`, of the meridian and of the
longitude all standard, the algebraic intersection number is `1`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §10.7.
See more: Cohen, Bundles, Manifolds, and Homotopy, Definition 8.2; Nicolaescu, Lectures on the
Geometry of Manifolds, Definition 7.3.11; Cohen, Bundles, Homotopy, and Manifolds.
Catalogue: ht-def-intersection-number. -/
theorem meridian_intersectionNumber_longitude :
    submanifoldIntersectionNumber torusOrientation meridian longitude = 1 := by
  rw [meridian, longitude, mer_lon_intersectionNumber]
  simp

open Classical in
/-- The count for the longitude oriented by `oB` and the meridian oriented by `oA`, in this
order, on `T²` oriented by `dx ∧ dy`: the point `(0, 0)` contributes
`ε_B ε_A sign det(e₂, e₁) = -ε_B ε_A`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §10.7.
See more: Cohen, Bundles, Manifolds, and Homotopy, Definition 8.2; Nicolaescu, Lectures on the
Geometry of Manifolds, Definition 7.3.11; Cohen, Bundles, Homotopy, and Manifolds.
Catalogue: ht-def-intersection-number. -/
theorem lon_mer_intersectionNumber (oB oA : Orientation ℝ (EuclideanSpace ℝ (Fin 1)) (Fin 1)) :
    submanifoldIntersectionNumber torusOrientation (lonMap oB) (merMap oA) =
      -((if oB = std1 then 1 else -1) * (if oA = std1 then 1 else -1)) := by
  unfold submanifoldIntersectionNumber OrientedCornerMap.intersectionNumber
  rw [finsum_eq_single _ ((base, base) : (lonMap oB).carrier × (merMap oA).carrier)
    (fun pq hpq ↦ ?_)]
  · rw [finsum_eq_if, if_pos (show (lonMap oB).toFun base = (merMap oA).toFun base from rfl),
      torusOrientation, intersectionSign_orientationAt_mk]
    have h : (Fin.append
        (fun i ↦ (mfderiv (modelWithCornersEuclideanQuadrant 1) (𝓡 2) lon base
          (EuclideanSpace.basisFun (Fin 1) ℝ i) : EuclideanSpace ℝ (Fin 2)))
        (fun j ↦ (mfderiv (modelWithCornersEuclideanQuadrant 1) (𝓡 2) mer base
          (EuclideanSpace.basisFun (Fin 1) ℝ j) : EuclideanSpace ℝ (Fin 2)))) =
        Fin.append (fun _ : Fin 1 ↦ pt 0 1) (fun _ : Fin 1 ↦ pt 1 0) := by
      rw [mfderiv_mer, mfderiv_lon]
      congr 1
      · funext i
        rw [Subsingleton.elim i 0]
        exact (dLon_apply _).trans (by simp)
      · funext j
        rw [Subsingleton.elim j 0]
        exact (dMer_apply _).trans (by simp)
    change (if oB = std1 then 1 else -1) * (if oA = std1 then 1 else -1) *
      ((SignType.sign (volY2.toFun (lon base) (Fin.append
        (fun i ↦ (mfderiv (modelWithCornersEuclideanQuadrant 1) (𝓡 2) lon base
          (EuclideanSpace.basisFun (Fin 1) ℝ i) : EuclideanSpace ℝ (Fin 2)))
        (fun j ↦ (mfderiv (modelWithCornersEuclideanQuadrant 1) (𝓡 2) mer base
          (EuclideanSpace.basisFun (Fin 1) ℝ j) : EuclideanSpace ℝ (Fin 2))))) :
            SignType) : ℤ) = _
    rw [h]
    erw [volY2_lon_mer]
    rw [Left.sign_neg, sign_one]
    simp
  · rw [finsum_eq_if, if_neg]
    intro hc
    obtain ⟨h1, h2⟩ := (lon_eq_mer_iff pq.1 pq.2).1 hc
    exact hpq (Prod.ext h1 h2)

/-- *Longitude · meridian = -1*, computed at the one point `(0, 0)`: the change of basis from
`{b_B, b_A} = {(0, 1), (1, 0)}` to the standard basis of `T²` has determinant `-1`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §10.7.
See more: Cohen, Bundles, Manifolds, and Homotopy, Definition 8.2; Nicolaescu, Lectures on the
Geometry of Manifolds, Definition 7.3.11; Cohen, Bundles, Homotopy, and Manifolds.
Catalogue: ht-def-intersection-number. -/
theorem longitude_intersectionNumber_meridian :
    submanifoldIntersectionNumber torusOrientation longitude meridian = -1 := by
  rw [meridian, longitude, lon_mer_intersectionNumber]
  simp

/-- The graded symmetry `A · B = (-1)^{ab} B · A` at the example (`a = b = 1`, the form
`dx ∧ dy` read in degree `1 + 1` both ways), against the two values computed directly.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §10.7.
See more: Cohen, Bundles, Manifolds, and Homotopy, Definition 8.2; Nicolaescu, Lectures on the
Geometry of Manifolds, Definition 7.3.11; Cohen, Bundles, Homotopy, and Manifolds.
Catalogue: ht-def-intersection-number. -/
theorem meridian_longitude_graded_symmetry :
    submanifoldIntersectionNumber torusOrientation meridian longitude =
        (-1) ^ (1 * 1) * submanifoldIntersectionNumber torusOrientation longitude meridian ∧
      submanifoldIntersectionNumber torusOrientation meridian longitude = 1 ∧
        submanifoldIntersectionNumber torusOrientation longitude meridian = -1 :=
  ⟨submanifoldIntersectionNumber_comm volY2 volY2 (fun _ _ ↦ rfl) meridian longitude,
    meridian_intersectionNumber_longitude, longitude_intersectionNumber_meridian⟩

/-- The longitude and the meridian, in this order, also stand in the regime of Definition 10.31.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §10.7.
See more: Robbin, Salamon, Introduction to Differential Topology; Nicolaescu, Lectures on the Geometry
of Manifolds, Definition 7.3.11.
Catalogue: ht-def-intersection-number. -/
theorem longitude_meridian_regime : IsSubmanifoldIntersectionRegime longitude meridian := by
  refine ⟨inferInstance, inferInstance, ?_, ?_, ⟨isSmoothEmbedding_lon, ?_⟩,
    ⟨isSmoothEmbedding_mer, boundary_S, ?_⟩, isTransverse_lon_mer⟩
  · show ConnectedSpace S
    infer_instance
  · show ConnectedSpace S
    infer_instance
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty, Set.preimage_empty]
    exact boundary_S.symm
  · rw [ModelWithCorners.interior_eq_univ]
    exact Set.subset_univ _

/-- In the standard regime, both ways: `A · B = 1` and `B · A = -1` for the meridian `A` and the
longitude `B` of the torus.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §10.7.
See more: Cohen, Bundles, Manifolds, and Homotopy, Definition 8.2; Nicolaescu, Lectures on the
Geometry of Manifolds, Definition 7.3.11; Cohen, Bundles, Homotopy, and Manifolds.
Catalogue: ht-def-intersection-number. -/
theorem meridian_longitude_regime_and_values :
    IsSubmanifoldIntersectionRegime meridian longitude ∧
      IsSubmanifoldIntersectionRegime longitude meridian ∧
        submanifoldIntersectionNumber torusOrientation meridian longitude = 1 ∧
          submanifoldIntersectionNumber torusOrientation longitude meridian = -1 :=
  ⟨meridian_longitude_regime, longitude_meridian_regime, meridian_intersectionNumber_longitude,
    longitude_intersectionNumber_meridian⟩

/-- The count at the example is not the junk value `0` of `∑ᶠ`: `meridian · longitude ≠ 0`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §10.7.
See more: Cohen, Bundles, Manifolds, and Homotopy, Definition 8.2; Nicolaescu, Lectures on the
Geometry of Manifolds, Definition 7.3.11; Cohen, Bundles, Homotopy, and Manifolds.
Catalogue: ht-def-intersection-number. -/
theorem meridian_intersectionNumber_longitude_ne_zero :
    submanifoldIntersectionNumber torusOrientation meridian longitude ≠ 0 := by
  rw [meridian_intersectionNumber_longitude]
  norm_num

/-- The order of `{b_A, b_B}` does work at the example: `meridian · longitude` and
`longitude · meridian` differ (in dimension `0` the two orders always agree).
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §10.7.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Definition 7.3.11; Cohen, Bundles,
Homotopy, and Manifolds, Definition 8.2; Friedl, Algebraic topology I-VI.
Catalogue: ht-def-intersection-number. -/
theorem meridian_longitude_ne_swap :
    submanifoldIntersectionNumber torusOrientation meridian longitude ≠
      submanifoldIntersectionNumber torusOrientation longitude meridian := by
  rw [meridian_intersectionNumber_longitude, longitude_intersectionNumber_meridian]
  norm_num

/-- The orientation of the curve does work at the example: the meridian with the reversed
orientation meets the longitude with number `-1`, not `1`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §10.7.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Definition 7.3.11; Cohen, Bundles,
Homotopy, and Manifolds, Definition 8.2; Friedl, Algebraic topology I-VI.
Catalogue: ht-def-intersection-number. -/
theorem reversedMeridian_intersectionNumber_longitude :
    submanifoldIntersectionNumber torusOrientation (merMap (-std1)) longitude = -1 := by
  rw [longitude, mer_lon_intersectionNumber]
  simp [(Module.Ray.ne_neg_self std1).symm]

/-- Near miss: the meridian against itself is properly embedded and closed in the interior, yet
fails the regime, by transversality; compactness and connectedness are not stated here.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §10.7.
See more: Robbin, Salamon, Introduction to Differential Topology; Nicolaescu, Lectures on the Geometry
of Manifolds, Definition 7.3.11.
Catalogue: ht-def-intersection-number. -/
theorem meridian_meridian_not_regime :
    meridian.IsProperlyEmbedded ∧ meridian.IsClosedInInterior ∧
      ¬ IsSubmanifoldIntersectionRegime meridian meridian := by
  refine ⟨⟨isSmoothEmbedding_mer, ?_⟩, ⟨isSmoothEmbedding_mer, boundary_S, ?_⟩,
    fun hr ↦ not_isTransverse_mer_mer hr.2.2.2.2.2.2⟩
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty, Set.preimage_empty]
    exact boundary_S.symm
  · rw [ModelWithCorners.interior_eq_univ]
    exact Set.subset_univ _

end SubmanifoldIntersectionTorusTests

namespace ComplementaryLemmas.SubmanifoldIntersectionTests

open Manifold

/-- Non-example: a closed submanifold inside the boundary. The left end of `[0, 1]` is smoothly
embedded, and its boundary, which is empty, lies in the boundary of `[0, 1]`. It is not properly
embedded, since it meets the boundary of `[0, 1]` outside its own boundary. -/
theorem intervalEndpoint_not_isProperlyEmbedded :
    (IsSmoothEmbedding (modelWithCornersEuclideanQuadrant 0) (𝓡∂ 1) ∞ intervalEndpoint.toFun ∧
      intervalEndpoint.toFun ''
          (modelWithCornersEuclideanQuadrant 0).boundary intervalEndpoint.carrier ⊆
        (𝓡∂ 1).boundary (Set.Icc (0 : ℝ) 1)) ∧
      ¬ intervalEndpoint.IsProperlyEmbedded := by
  have hb : (modelWithCornersEuclideanQuadrant 0).boundary intervalEndpoint.carrier = ∅ :=
    boundary_euclideanQuadrant_zero
  refine ⟨⟨isSmoothEmbedding_intervalEndpoint, ?_⟩, fun h ↦ ?_⟩
  · rw [hb, Set.image_empty]
    exact Set.empty_subset _
  have h0 : (0 : EuclideanQuadrant 0) ∈
      intervalEndpoint.toFun ⁻¹' (𝓡∂ 1).boundary (Set.Icc (0 : ℝ) 1) := by
    rw [boundary_Icc]
    exact Set.mem_insert _ _
  rw [h.preimage_boundary, hb] at h0
  exact h0

end ComplementaryLemmas.SubmanifoldIntersectionTests
