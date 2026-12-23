import Canon.Lemmas.ComplementaryLemmas.Linking.Segment

/-!
# Parallelograms as pieces of chains

A parallelogram in a normed space, with its orientation, is a piece of a geometric chain. Its
boundary consists of its four sides.

## Main definitions

* `ComplementaryLemmas.Linking.parallelogram p u v`: the parallelogram with the corner `p` and the sides
  `u` and `v`.
* `ComplementaryLemmas.Linking.sides p u v`: the chain of its four sides.

## Main results

* `ComplementaryLemmas.Linking.isPieceBoundary_parallelogram`: the sides are a boundary of it.
-/

open Set Function Manifold Filter unitInterval
open scoped ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.Linking

open ChainBoundary Bordism.Corners ColoredSquareModel

attribute [local instance] iccCharted isManifold_Icc squareCharted squareIsManifold

section Orientation

/-- The representative of the orientation of the line is positive on positive vectors. -/
theorem exists_someVector_lineOrientation : ∃ r : ℝ, 0 < r ∧ ∀ v : Fin 1 → EuclideanSpace ℝ (Fin 1),
    Module.Ray.someVector lineOrientation v = r * v 0 0 := by
  obtain ⟨r, hr, h⟩ := exists_someVector_eq _
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.det_ne_zero
  refine ⟨r, hr, fun v ↦ (h v).trans ?_⟩
  rw [Module.Basis.det_apply, Matrix.det_fin_one, Module.Basis.toMatrix_apply]
  simp

/-- The orientation of the square in which the first direction comes before the second. It is read
in the charts at the four corners, two of which are reflected. -/
def squareOrientation (q : I × I) : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) :=
  if side q.1 = side q.2 then (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation
  else -(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation

/-- The positive pairs of vectors for the orientation of the square. -/
theorem squareOrientation_pos_iff (q : I × I) (w : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    0 < Module.Ray.someVector (squareOrientation q) w ↔
      0 < sg (side q.1) * sg (side q.2) * (w 0 0 * w 1 1 - w 1 0 * w 0 1) := by
  have h : (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det w = w 0 0 * w 1 1 - w 1 0 * w 0 1 := by
    rw [Module.Basis.det_apply, Matrix.det_fin_two]
    simp [Module.Basis.toMatrix_apply]
  unfold squareOrientation
  split_ifs with hq
  · rw [Module.Basis.orientation, someVector_pos_iff, h, hq]
    cases side q.2 <;> simp [sg]
  · rw [Module.Basis.orientation, neg_rayOfNeZero, someVector_pos_iff, AlternatingMap.neg_apply, h]
    cases h1 : side q.1 <;> cases h2 : side q.2 <;> simp [sg, h1, h2] at hq ⊢

/-- The orientation of the square is locally constant when read in charts. -/
theorem squareOrientation_coordChange (p : I × I) : ∀ᶠ y in 𝓝 p,
    ∀ e : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
    ⇑e = tangentCoordChange (modelWithCornersEuclideanQuadrant 2) y p y →
      Orientation.map (Fin 2) e (squareOrientation y) = squareOrientation p := by
  refine .of_forall fun y e he ↦ ?_
  have hy : extChartAt Q2 y y ∈ range Q2 := mem_range_self _
  have hy' : Q2.symm (extChartAt Q2 y y) ∈ (chartS (side y.1) (side y.2)).target :=
    (Q2.left_inv _ : _ = chartS (side y.1) (side y.2) y).symm ▸
      (chartS _ _).map_source (mem_chart_source _ y)
  have hc := transS_eventuallyEq (side y.1) (side y.2) (side p.1) (side p.2) hy hy'
  have hD : ⇑e = DS (side y.1) (side p.1) (side y.2) (side p.2) := he.trans <| by
    rw [tangentCoordChange_def]
    exact congrArg _ (((hasFDerivAt_transS _ _ _ _ _).hasFDerivWithinAt.congr_of_eventuallyEq hc
      (hc.eq_of_nhdsWithin hy)).fderivWithin (Q2.uniqueDiffOn _ hy))
  have hdet : LinearMap.det (e : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      sgn (side y.1) (side p.1) * sgn (side y.2) (side p.2) := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, hD, DS_apply]
  have hpos (o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)) :=
    Orientation.map_eq_iff_det_pos o e (by simp)
  have hneg (o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)) :=
    Orientation.map_eq_neg_iff_det_neg o e (by simp)
  rw [hdet] at hpos hneg
  unfold squareOrientation
  revert hpos hneg
  have hn := neg_neg (G := Module.Ray ℝ (EuclideanSpace ℝ (Fin 2) [⋀^Fin 2]→ₗ[ℝ] ℝ))
  cases side y.1 <;> cases side y.2 <;> cases side p.1 <;> cases side p.2 <;>
    simp +contextual [sgn, hn]

end Orientation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (p u v : V)

/-- The affine map of the square to the parallelogram with the corner `p` and the sides `u`, `v`. -/
def planeMap (q : I × I) : V := p + (q.1 : ℝ) • u + (q.2 : ℝ) • v

/-- The derivative of the parametrisation of a parallelogram, in the charts at the corners. -/
def planeDeriv (q : I × I) : EuclideanSpace ℝ (Fin 2) →L[ℝ] V :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (sg (side q.1) • u) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (sg (side q.2) • v)

/-- The parametrisation of a parallelogram is continuous. -/
theorem continuous_planeMap : Continuous (planeMap p u v) := by
  unfold planeMap
  fun_prop

/-- The parametrisation of a parallelogram is affine in the charts of the square. -/
theorem writtenInExtChartAt_planeMap (q : I × I) :
    writtenInExtChartAt (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, V) q (planeMap p u v) =ᶠ[
      𝓝[range (modelWithCornersEuclideanQuadrant 2)]
        (extChartAt (modelWithCornersEuclideanQuadrant 2) q q)] fun w ↦
      planeDeriv u v q w + (p + jj (side q.1) 0 • u + jj (side q.2) 0 • v) := by
  filter_upwards [extChartAt_target_mem_nhdsWithin q] with w hw
  set z := (extChartAt (modelWithCornersEuclideanQuadrant 2) q).symm w
  have h : pt (jj (side q.1) z.1) (jj (side q.2) z.2) = w :=
    (extChartAt (modelWithCornersEuclideanQuadrant 2) q).right_inv hw
  have h0 : (z.1 : ℝ) = jj (side q.1) (w 0) := by rw [← h, pt_zero, jj_jj]
  have h1 : (z.2 : ℝ) = jj (side q.2) (w 1) := by rw [← h, pt_one, jj_jj]
  change p + (z.1 : ℝ) • u + (z.2 : ℝ) • v = w 0 • sg (side q.1) • u + w 1 • sg (side q.2) • v + _
  rw [h0, h1, jj_eq _ (w 0), jj_eq _ (w 1)]
  module

/-- The derivative of the parametrisation of a parallelogram. -/
theorem hasMFDerivAt_planeMap (q : I × I) :
    HasMFDerivAt (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, V) (planeMap p u v) q
      (planeDeriv (V := V) u v q) :=
  hasMFDerivAt_of_affine (continuous_planeMap p u v).continuousAt _ _
    (writtenInExtChartAt_planeMap p u v q)

/-- The parametrisation of a parallelogram is smooth. -/
theorem contMDiff_planeMap :
    ContMDiff (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, V) ∞ (planeMap p u v) := fun q ↦
  contMDiffAt_of_affine (continuous_planeMap p u v).continuousAt _ _
    (writtenInExtChartAt_planeMap p u v q)

/-- The parallelogram with the corner `p` and the sides `u` and `v`, in this order, as a piece of a
geometric chain. -/
def parallelogram : OrientedCornerMap 𝓘(ℝ, V) V 2 where
  carrier := I × I
  orientation := squareOrientation
  orientation_coordChange := squareOrientation_coordChange
  toFun := planeMap p u v
  contMDiff_toFun := contMDiff_planeMap p u v

section Boundary

/-- The sides of the square: those with a constant first coordinate for `i = 0`, with a constant
second coordinate for `i = 1`. -/
def edge (i : Fin 2) (d : Bool) (w : Icc (0 : ℝ) 1) : I × I :=
  if i = 0 then (segEnd d, w) else (w, segEnd d)

/-- A side of the square is continuous. -/
theorem continuous_edge (i : Fin 2) (d : Bool) : Continuous (edge i d) := by
  unfold edge
  split_ifs
  exacts [Continuous.prodMk_right _, Continuous.prodMk_left _]

/-- A side of the square is affine in the charts. -/
theorem writtenInExtChartAt_edge' (i : Fin 2) (d : Bool) (x : Icc (0 : ℝ) 1) :
    ∃ c, writtenInExtChartAt (modelWithCornersEuclideanQuadrant 1)
      (modelWithCornersEuclideanQuadrant 2) x (edge i d) =ᶠ[
        𝓝[range (modelWithCornersEuclideanQuadrant 1)]
          (extChartAt (modelWithCornersEuclideanQuadrant 1) x x)]
      fun u ↦ axisMap (1 - i) (sg (side x) * iccSign x) u + c := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · exact writtenInExtChartAt_edge d x
  refine ⟨pt (sg (side x) * iccCoord x 0 + jj (side x) 0) 0, ?_⟩
  filter_upwards [iccCoord_extChartAt_symm x] with u hu
  change pt (jj (side x) ((extChartAt (modelWithCornersEuclideanQuadrant 1) x).symm u : ℝ))
    (jj (side (segEnd d)) (segEnd d)) = _
  rw [jj_side_segEnd, hu, jj_eq, iccCoord_eq]
  ext i
  fin_cases i <;> simp [axisMap]
  ring

/-- The derivative of a side of the square. -/
theorem hasMFDerivAt_edge (i : Fin 2) (d : Bool) (x : Icc (0 : ℝ) 1) :
    HasMFDerivAt (modelWithCornersEuclideanQuadrant 1) (modelWithCornersEuclideanQuadrant 2)
      (edge i d) x (axisMap (1 - i) (sg (side x) * iccSign x)) := by
  obtain ⟨c, hc⟩ := writtenInExtChartAt_edge' i d x
  exact hasMFDerivAt_of_affine (continuous_edge i d).continuousAt _ c hc

/-- A side of the square is smooth. -/
theorem contMDiff_edge (i : Fin 2) (d : Bool) :
    ContMDiff (modelWithCornersEuclideanQuadrant 1) (modelWithCornersEuclideanQuadrant 2) ∞
      (edge i d) := fun x ↦ by
  obtain ⟨c, hc⟩ := writtenInExtChartAt_edge' i d x
  exact contMDiffAt_of_affine (continuous_edge i d).continuousAt _ c hc

/-- The sign of a side in the boundary of the square. -/
def edgeSign (i : Fin 2) (d : Bool) : ℤˣ := if (i = 0 ↔ d = true) then 1 else -1

/-- A side of the square has its sign: outward vector first. -/
theorem edge_orientation (i : Fin 2) (d : Bool) {x : Icc (0 : ℝ) 1} (h0 : x ≠ 0) (h1 : x ≠ 1)
    {k : Fin 2} (hk : (chartAt (EuclideanQuadrant 2) (edge i d x) (edge i d x)).1 k = 0)
    (a : Fin 1 → EuclideanSpace ℝ (Fin 1)) :
    0 < Module.Ray.someVector (squareOrientation (edge i d x))
        (Matrix.vecCons (-EuclideanSpace.single k 1)
          fun j ↦ axisMap (1 - i) (sg (side x) * iccSign x) (a j)) ↔
      0 < ((edgeSign i d : ℤ) : ℝ) * Module.Ray.someVector (segmentOrientation x) a := by
  have hx1 : (x : ℝ) < 1 := lt_of_le_of_ne x.2.2 fun h ↦ h1 (Subtype.ext h)
  have hx : jj (side x) x ≠ 0 := fun h ↦ ((jj_side_eq_zero_iff x).1 h).elim h0 h1
  obtain ⟨r, hr, ha⟩ := exists_someVector_lineOrientation
  have hs : iccSign x = 1 := if_pos hx1
  rw [segmentOrientation, if_pos hx1, ha, squareOrientation_pos_iff, hs]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    · simp only [edge, if_true, sg_side_segEnd]
      cases d <;> cases side x <;> simp [axisMap, sg, edgeSign, mul_neg_iff, hr, hr.not_gt]
    · exact absurd hk hx
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    · exact absurd hk hx
    · simp only [edge, one_ne_zero, if_false, sg_side_segEnd]
      cases d <;> cases side x <;> simp [axisMap, sg, edgeSign, mul_neg_iff, hr, hr.not_gt]

/-- The sides of a parallelogram are segments. -/
theorem planeMap_edge (i : Fin 2) (d : Bool) (x : Icc (0 : ℝ) 1) : planeMap p u v (edge i d x) =
    segmentMap (planeMap p u v (edge i d 0)) (planeMap p u v (edge i d 1)) x := by
  unfold planeMap segmentMap edge
  split_ifs
  · simp
  · simp
    module

/-- An interior point of the segment is none of its ends. -/
theorem ne_of_mem_interior {x : Icc (0 : ℝ) 1}
    (hx : x ∈ (modelWithCornersEuclideanQuadrant 1).interior (Icc (0 : ℝ) 1)) : x ≠ 0 ∧ x ≠ 1 := by
  have h : x ∉ (modelWithCornersEuclideanQuadrant 1).boundary (Icc (0 : ℝ) 1) := fun h ↦
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x).1 hx h
  rw [boundary_Icc_zero_one] at h
  exact ⟨fun h0 ↦ h (Or.inl (congrArg Subtype.val h0)),
    fun h1 ↦ h (Or.inr (congrArg Subtype.val h1))⟩

/-- The boundary of the square is the union of its sides. -/
theorem iUnion_range_edge : ⋃ q : Fin 2 × Bool, range (edge q.1 q.2) =
    (modelWithCornersEuclideanQuadrant 2).boundary (I × I) := by
  rw [boundary_square]
  ext ⟨a, b⟩
  simp only [mem_iUnion, mem_range, Prod.exists, Fin.exists_fin_two, Bool.exists_bool, edge,
    if_true, one_ne_zero, if_false, Prod.mk.injEq, segEnd, cond_true, cond_false, exists_eq_right,
    exists_eq_left]
  exact or_congr (or_congr eq_comm eq_comm) (or_congr eq_comm eq_comm)

/-- Different sides of the square have no common interior point. -/
theorem edge_inj {i i' : Fin 2} {d d' : Bool} {x x' : Icc (0 : ℝ) 1} (hx : x ≠ 0 ∧ x ≠ 1)
    (h : edge i d x = edge i' d' x') : i = i' ∧ d = d' ∧ x = x' := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  all_goals
    obtain rfl | rfl : i' = 0 ∨ i' = 1 := by fin_cases i' <;> simp
    all_goals cases d <;> cases d' <;> simp_all [edge, segEnd, Prod.ext_iff]

/-- The chain of the four sides of a parallelogram. -/
def sides : GeometricChain 𝓘(ℝ, V) V 1 :=
  .single (segment p (p + u)) 1 + .single (segment (p + u) (p + u + v)) 1 -
    .single (segment (p + v) (p + u + v)) 1 - .single (segment p (p + v)) 1

variable {p u v} in
/-- The pieces of the chain of sides are the sides. -/
theorem eq_of_mem_support_sides {τ : OrientedCornerMap 𝓘(ℝ, V) V 1}
    (h : τ ∈ (sides p u v).support) : τ = segment p (p + u) ∨ τ = segment (p + u) (p + u + v) ∨
      τ = segment (p + v) (p + u + v) ∨ τ = segment p (p + v) := by
  classical
  by_contra! h'
  rw [Finsupp.mem_support_iff] at h
  simp [sides, h'.1.symm, h'.2.1.symm, h'.2.2.1.symm, h'.2.2.2.symm] at h

/-- The four sides are a boundary of the parallelogram. -/
theorem isPieceBoundary_parallelogram : IsPieceBoundary (parallelogram p u v) (sides p u v) := by
  let e : Fin 4 → Fin 2 × Bool := ![(1, false), (0, true), (1, true), (0, false)]
  have he : Surjective e := by decide
  have he' : Injective e := by decide
  refine ⟨4, fun j ↦ segment (planeMap p u v (edge (e j).1 (e j).2 0))
    (planeMap p u v (edge (e j).1 (e j).2 1)), fun j ↦ edgeSign (e j).1 (e j).2,
    fun j ↦ edge (e j).1 (e j).2, ?_, fun j ↦ ⟨contMDiff_edge _ _, ?_⟩, ?_, ?_,
    fun j x hx k hk a ↦ ?_⟩
  · simp [Fin.sum_univ_four, sides, e, edge, planeMap, segEnd, edgeSign, sub_eq_add_neg]
  · exact funext (planeMap_edge p u v _ _)
  · exact (he.iUnion_comp fun q ↦ range (edge q.1 q.2)).trans iUnion_range_edge
  · rintro ⟨j, x⟩ hx ⟨j', x'⟩ - h
    obtain ⟨h1, h2, h3⟩ := edge_inj (ne_of_mem_interior hx) h
    obtain rfl := he' (Prod.ext h1 h2)
    exact Sigma.ext rfl (heq_of_eq h3)
  · have hx' := ne_of_mem_interior hx
    exact (iff_of_eq (congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      0 < Module.Ray.someVector (squareOrientation (edge (e j).1 (e j).2 x))
        (Matrix.vecCons (-EuclideanSpace.single k 1) fun i ↦ L (a i)))
      (hasMFDerivAt_edge (e j).1 (e j).2 x).mfderiv)).trans
        (edge_orientation _ _ hx'.1 hx'.2 hk a)

end Boundary

end ComplementaryLemmas.Linking
