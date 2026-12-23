import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Claims

namespace Manifold.BoundaryChartChange

open Manifold.BoundaryStatement

variable (n : ℕ) [NeZero n]

/-- `insertZero n` as a continuous linear map `ℝ^{n-1} →L ℝ^n`. -/
noncomputable def insertZeroL :
    EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := insertZero n
      map_add' := fun a b => by
        ext i
        simp only [insertZero, PiLp.add_apply, PiLp.toLp_apply]
        split_ifs <;> simp
      map_smul' := fun c a => by
        ext i
        simp only [insertZero, PiLp.smul_apply, PiLp.toLp_apply]
        split_ifs <;> simp }

/-- `dropZero n` as a continuous linear map `ℝ^n →L ℝ^{n-1}`. -/
noncomputable def dropZeroL :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := dropZero n
      map_add' := fun a b => by ext j; simp [dropZero]
      map_smul' := fun c a => by ext j; simp [dropZero] }

omit [NeZero n] in
/-- The linear map `insertZeroL n` is the function `insertZero n`. -/
@[simp] theorem coe_insertZeroL : ⇑(insertZeroL n) = insertZero n := rfl

omit [NeZero n] in
/-- The linear map `dropZeroL n` is the function `dropZero n`. -/
@[simp] theorem coe_dropZeroL : ⇑(dropZeroL n) = dropZero n := rfl

variable {n}

/-- `insertZero` puts `0` in the first coordinate. -/
@[simp] theorem insertZero_apply_zero (z : EuclideanSpace ℝ (Fin (n - 1))) :
    insertZero n z 0 = 0 := by
  simp [insertZero]

/-- `dropZero` undoes `insertZero`. -/
@[simp] theorem dropZero_insertZero (z : EuclideanSpace ℝ (Fin (n - 1))) :
    dropZero n (insertZero n z) = z := by
  ext j
  simp [dropZero, insertZero]

/-- On the hyperplane `{v₁ = 0}`, `insertZero` undoes `dropZero`. -/
theorem insertZero_dropZero_of_apply_zero {w : EuclideanSpace ℝ (Fin n)} (hw : w 0 = 0) :
    insertZero n (dropZero n w) = w := by
  ext i
  by_cases h : (i : ℕ) = 0
  · have hi : i = 0 := Fin.ext (by simpa using h)
    subst hi
    simp [insertZero, hw]
  · have hi : (⟨(i : ℕ) - 1 + 1, by omega⟩ : Fin n) = i := Fin.ext (by simp only; omega)
    simp only [insertZero, dropZero, h, dite_false, PiLp.toLp_apply, hi]

end Manifold.BoundaryChartChange

namespace Manifold.BoundaryChartChange

open scoped Manifold ContDiff

open Manifold Manifold.BoundaryStatement Set

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

/-- In a chart of `M`, a point is an interior point of `M` exactly when the first coordinate of
its image is positive. -/
theorem mem_interior_iff_chart_pos {x y : M}
    (hy : y ∈ (chartAt (EuclideanHalfSpace n) x).source) :
    y ∈ (𝓡∂ n).interior M ↔ 0 < (chartAt (EuclideanHalfSpace n) x y).1 0 := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set e := chartAt (EuclideanHalfSpace n) x with he
  change (𝓡∂ n).IsInteriorPoint y ↔ _
  rw [ModelWithCorners.isInteriorPoint_iff_of_mem_atlas hn (chart_mem_atlas _ x) hy]
  constructor
  · intro h
    have h' := interior_mono (e.extend_target_subset_range (I := 𝓡∂ n)) h
    rw [interior_range_modelWithCornersEuclideanHalfSpace] at h'
    exact h'
  · intro h
    exact e.mem_interior_extend_target (I := 𝓡∂ n) (e.map_source hy)
      (by rw [interior_range_modelWithCornersEuclideanHalfSpace]; exact h)

/-- In a chart of `M`, a point is a boundary point of `M` exactly when the first coordinate of
its image is `0`. -/
theorem mem_boundary_iff_chart_eq_zero {x y : M}
    (hy : y ∈ (chartAt (EuclideanHalfSpace n) x).source) :
    y ∈ (𝓡∂ n).boundary M ↔ (chartAt (EuclideanHalfSpace n) x y).1 0 = 0 := by
  rw [← ModelWithCorners.compl_interior, mem_compl_iff, mem_interior_iff_chart_pos hy, not_lt]
  have h0 : 0 ≤ (chartAt (EuclideanHalfSpace n) x y).1 0 := (chartAt (EuclideanHalfSpace n) x y).2
  exact ⟨fun h => le_antisymm h h0, fun h => h.le⟩

variable (M) in
/-- P1: in every chart of `M`, a point is on the boundary exactly when its image has first
coordinate `0`. -/
theorem boundaryInChart : BoundaryInChartStatement (n := n) M :=
  fun _ _ hy => mem_boundary_iff_chart_eq_zero hy

end Manifold.BoundaryChartChange

namespace Manifold.BoundaryChartChange

open scoped Manifold ContDiff

open Manifold Manifold.BoundaryStatement Set

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

/-- The extended chart of `M` at `x`, applied to a boundary point in its source, has first
coordinate `0`. -/
theorem extChartAt_apply_zero_of_mem_boundary {x y : M}
    (hy : y ∈ (chartAt (EuclideanHalfSpace n) x).source) (hb : y ∈ (𝓡∂ n).boundary M) :
    extChartAt (𝓡∂ n) x y 0 = 0 :=
  (mem_boundary_iff_chart_eq_zero hy).1 hb

/-- At a boundary point, the derivative of a chart change of `M` sends every vector with first
coordinate `≥ 0` to a vector with first coordinate `≥ 0`. -/
theorem tangentCoordChange_apply_zero_nonneg {x x' y : M}
    (hx : y ∈ (chartAt (EuclideanHalfSpace n) x).source)
    (hx' : y ∈ (chartAt (EuclideanHalfSpace n) x').source) (hb : y ∈ (𝓡∂ n).boundary M)
    {v : EuclideanSpace ℝ (Fin n)} (hv : 0 ≤ v 0) :
    0 ≤ tangentCoordChange (𝓡∂ n) x x' y v 0 := by
  set φ := extChartAt (𝓡∂ n) x' ∘ (extChartAt (𝓡∂ n) x).symm with hφ
  set z := extChartAt (𝓡∂ n) x y with hz
  have hd : HasFDerivWithinAt φ (tangentCoordChange (𝓡∂ n) x x' y) (range (𝓡∂ n)) z :=
    hasFDerivWithinAt_tangentCoordChange
      ⟨by rwa [extChartAt_source], by rwa [extChartAt_source]⟩
  set p : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin n)
  have hg : HasFDerivWithinAt (fun w => φ w 0) (p.comp (tangentCoordChange (𝓡∂ n) x x' y))
      (range (𝓡∂ n)) z :=
    p.hasFDerivAt.comp_hasFDerivWithinAt z hd
  have hz0 : z 0 = 0 := extChartAt_apply_zero_of_mem_boundary hx hb
  have hφz : φ z 0 = 0 := by
    have : φ z = extChartAt (𝓡∂ n) x' y := by
      simp only [hφ, hz, Function.comp_apply]
      rw [PartialEquiv.left_inv _ (by rwa [extChartAt_source])]
    rw [this]
    exact extChartAt_apply_zero_of_mem_boundary hx' hb
  have hmin : IsLocalMinOn (fun w => φ w 0) (range (𝓡∂ n)) z := by
    refine Filter.Eventually.of_forall fun w => ?_
    change φ z 0 ≤ φ w 0
    rw [hφz]
    exact ((chartAt (EuclideanHalfSpace n) x') ((extChartAt (𝓡∂ n) x).symm w)).2
  have hzr : z ∈ range (𝓡∂ n) := by
    rw [hz, extChartAt_coe]; exact mem_range_self _
  have hzv : z + v ∈ range (𝓡∂ n) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    change 0 ≤ z 0 + v 0
    rw [hz0, zero_add]; exact hv
  have hcone : v ∈ posTangentConeAt (range (𝓡∂ n)) z :=
    mem_posTangentConeAt_of_segment_subset ((𝓡∂ n).convex_range.segment_subset hzr hzv)
  exact hmin.hasFDerivWithinAt_nonneg hg hcone

/-- At a boundary point, the derivative of a chart change of `M` keeps the hyperplane
`{v₁ = 0}`. -/
theorem tangentCoordChange_apply_zero_eq_zero {x x' y : M}
    (hx : y ∈ (chartAt (EuclideanHalfSpace n) x).source)
    (hx' : y ∈ (chartAt (EuclideanHalfSpace n) x').source) (hb : y ∈ (𝓡∂ n).boundary M)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v 0 = 0) :
    tangentCoordChange (𝓡∂ n) x x' y v 0 = 0 := by
  have h1 := tangentCoordChange_apply_zero_nonneg hx hx' hb hv.ge
  have h2 := tangentCoordChange_apply_zero_nonneg hx hx' hb (v := -v)
    (by rw [PiLp.neg_apply, hv, neg_zero])
  rw [map_neg, PiLp.neg_apply] at h2
  linarith

/-- At a boundary point, the derivative of a chart change of `M` sends `e₁` to a vector with
positive first coordinate. -/
theorem tangentCoordChange_single_zero_pos {x x' y : M}
    (hx : y ∈ (chartAt (EuclideanHalfSpace n) x).source)
    (hx' : y ∈ (chartAt (EuclideanHalfSpace n) x').source) (hb : y ∈ (𝓡∂ n).boundary M) :
    0 < tangentCoordChange (𝓡∂ n) x x' y (EuclideanSpace.single 0 1) 0 := by
  set T := tangentCoordChange (𝓡∂ n) x x' y with hT
  set e₁ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1 with he₁
  refine lt_of_le_of_ne (tangentCoordChange_apply_zero_nonneg hx hx' hb (by simp [he₁]))
    fun h => ?_
  set u := tangentCoordChange (𝓡∂ n) x' x y e₁ with hu
  have hTu : T u = e₁ := by
    rw [hT, hu, tangentCoordChange_comp (w := x') ⟨⟨by rwa [extChartAt_source],
      by rwa [extChartAt_source]⟩, by rwa [extChartAt_source]⟩,
      tangentCoordChange_self (by rwa [extChartAt_source])]
  have hsplit : u = u 0 • e₁ + (u - u 0 • e₁) := by abel
  have hrest : T (u - u 0 • e₁) 0 = 0 :=
    tangentCoordChange_apply_zero_eq_zero hx hx' hb (by simp [he₁])
  have hTu0 : T u 0 = 0 := by
    rw [hsplit, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, ← h, hrest]
    simp
  rw [hTu] at hTu0
  simp [he₁] at hTu0

variable (M) in
/-- P5: at boundary points the chart changes of `M` keep the hyperplane `{v₁ = 0}` and send `e₁`
to a vector with positive first coordinate. -/
theorem chartChange : ChartChangeStatement (n := n) M :=
  fun _ _ _ hx hx' hb =>
    ⟨fun _ hv => tangentCoordChange_apply_zero_eq_zero hx hx' hb hv,
      tangentCoordChange_single_zero_pos hx hx' hb⟩

end Manifold.BoundaryChartChange

namespace Manifold.BoundaryChartChange

open scoped Manifold ContDiff

open Manifold Manifold.BoundaryStatement Set

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

/-- The chart change of `M` from the chart at `x` to the chart at `x'`, read in extended
charts. -/
noncomputable def transition (x x' : M) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  extChartAt (𝓡∂ n) x' ∘ (extChartAt (𝓡∂ n) x).symm

/-- The chart change of `∂M` in the restricted charts at `x` and `x'`: put a zero in front, apply
M's chart change, forget the first coordinate. -/
noncomputable def boundaryTransition (x x' : M) :
    EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)) :=
  fun z => dropZero n (transition x x' (insertZero n z))

/-- A point of the target of the extended chart at `x` with first coordinate `0` comes from a
boundary point of `M`. -/
theorem symm_mem_boundary {x : M} {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ (extChartAt (𝓡∂ n) x).target) (hw0 : w 0 = 0) :
    (extChartAt (𝓡∂ n) x).symm w ∈ (𝓡∂ n).boundary M := by
  have hs : (extChartAt (𝓡∂ n) x).symm w ∈ (chartAt (EuclideanHalfSpace n) x).source := by
    rw [← extChartAt_source (𝓡∂ n)]; exact (extChartAt (𝓡∂ n) x).map_target hw
  refine (mem_boundary_iff_chart_eq_zero hs).2 ?_
  change extChartAt (𝓡∂ n) x ((extChartAt (𝓡∂ n) x).symm w) 0 = 0
  rw [(extChartAt (𝓡∂ n) x).right_inv hw]; exact hw0

/-- M's chart change keeps the hyperplane `{v₁ = 0}` at the level of points: a point with first
coordinate `0` in the target of the chart at `x`, whose preimage lies in the chart at `x'`, goes
to a point with first coordinate `0`. -/
theorem transition_apply_zero {x x' : M} {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ (extChartAt (𝓡∂ n) x).target) (hw0 : w 0 = 0)
    (hw' : (extChartAt (𝓡∂ n) x).symm w ∈ (chartAt (EuclideanHalfSpace n) x').source) :
    transition x x' w 0 = 0 :=
  extChartAt_apply_zero_of_mem_boundary hw' (symm_mem_boundary hw hw0)

/-- The chart change of `∂M` is the restriction of M's: on the hyperplane, M's chart change is
`insertZero` of the boundary chart change. -/
theorem insertZero_boundaryTransition {x x' : M} {z : EuclideanSpace ℝ (Fin (n - 1))}
    (hz : insertZero n z ∈ (extChartAt (𝓡∂ n) x).target)
    (hz' : (extChartAt (𝓡∂ n) x).symm (insertZero n z) ∈
      (chartAt (EuclideanHalfSpace n) x').source) :
    insertZero n (boundaryTransition x x' z) = transition x x' (insertZero n z) :=
  insertZero_dropZero_of_apply_zero (transition_apply_zero hz (insertZero_apply_zero z) hz')

/-- At a boundary point, `insertZero` carries the restricted derivative
`dropZero ∘ T ∘ insertZero` onto `T ∘ insertZero`, where `T` is M's `tangentCoordChange`. -/
theorem insertZero_dropZero_tangentCoordChange {x x' y : M}
    (hx : y ∈ (chartAt (EuclideanHalfSpace n) x).source)
    (hx' : y ∈ (chartAt (EuclideanHalfSpace n) x').source) (hb : y ∈ (𝓡∂ n).boundary M)
    (v : EuclideanSpace ℝ (Fin (n - 1))) :
    insertZero n (dropZero n (tangentCoordChange (𝓡∂ n) x x' y (insertZero n v))) =
      tangentCoordChange (𝓡∂ n) x x' y (insertZero n v) :=
  insertZero_dropZero_of_apply_zero
    (tangentCoordChange_apply_zero_eq_zero hx hx' hb (insertZero_apply_zero v))

/-- The derivative of the boundary chart change at a boundary point `y` is the restriction of
M's `tangentCoordChange`: `dropZero ∘ T ∘ insertZero`. It is a derivative on all of
`ℝ^{n-1}`, not only within a subset. -/
theorem hasFDerivAt_boundaryTransition {x x' y : M}
    (hx : y ∈ (chartAt (EuclideanHalfSpace n) x).source)
    (hx' : y ∈ (chartAt (EuclideanHalfSpace n) x').source)
    {z₀ : EuclideanSpace ℝ (Fin (n - 1))} (hz₀ : insertZero n z₀ = extChartAt (𝓡∂ n) x y) :
    HasFDerivAt (boundaryTransition x x')
      ((dropZeroL n).comp ((tangentCoordChange (𝓡∂ n) x x' y).comp (insertZeroL n))) z₀ := by
  have hd : HasFDerivWithinAt (transition x x') (tangentCoordChange (𝓡∂ n) x x' y)
      (range (𝓡∂ n)) (insertZero n z₀) := by
    rw [hz₀]
    exact hasFDerivWithinAt_tangentCoordChange
      ⟨by rwa [extChartAt_source], by rwa [extChartAt_source]⟩
  have hi : HasFDerivWithinAt (insertZero n) (insertZeroL n) univ z₀ :=
    (insertZeroL n).hasFDerivAt.hasFDerivWithinAt
  have hmaps : MapsTo (insertZero n) univ (range (𝓡∂ n)) := fun z _ => by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact (insertZero_apply_zero z).ge
  have hc := (dropZeroL n).hasFDerivAt.comp_hasFDerivWithinAt z₀ (hd.comp z₀ hi hmaps)
  rw [hasFDerivWithinAt_univ] at hc
  exact hc

/-- At a boundary point, the derivative of the boundary chart change, followed by `insertZero`,
is M's `tangentCoordChange` on the hyperplane: the derivative of `∂M`'s chart change is the
restriction of M's. -/
theorem fderiv_boundaryTransition {x x' y : M}
    (hx : y ∈ (chartAt (EuclideanHalfSpace n) x).source)
    (hx' : y ∈ (chartAt (EuclideanHalfSpace n) x').source) (hb : y ∈ (𝓡∂ n).boundary M)
    {z₀ : EuclideanSpace ℝ (Fin (n - 1))} (hz₀ : insertZero n z₀ = extChartAt (𝓡∂ n) x y)
    (v : EuclideanSpace ℝ (Fin (n - 1))) :
    insertZero n (fderiv ℝ (boundaryTransition x x') z₀ v) =
      tangentCoordChange (𝓡∂ n) x x' y (insertZero n v) := by
  rw [(hasFDerivAt_boundaryTransition hx hx' hz₀).fderiv]
  exact insertZero_dropZero_tangentCoordChange hx hx' hb v

/-- The core lemma at `n = m + 1`, the form in which P7 uses it: in dimension `m + 1`, the
derivative of the boundary chart change, followed by `z ↦ (0, z)`, is M's `tangentCoordChange`
on the hyperplane. -/
theorem fderiv_boundaryTransition_succ {m : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) N] [IsManifold (𝓡∂ (m + 1)) ∞ N] {x x' y : N}
    (hx : y ∈ (chartAt (EuclideanHalfSpace (m + 1)) x).source)
    (hx' : y ∈ (chartAt (EuclideanHalfSpace (m + 1)) x').source)
    (hb : y ∈ (𝓡∂ (m + 1)).boundary N) {z₀ : EuclideanSpace ℝ (Fin m)}
    (hz₀ : insertZero (m + 1) z₀ = extChartAt (𝓡∂ (m + 1)) x y) (v : EuclideanSpace ℝ (Fin m)) :
    insertZero (m + 1) (fderiv ℝ (boundaryTransition (n := m + 1) x x') z₀ v) =
      tangentCoordChange (𝓡∂ (m + 1)) x x' y (insertZero (m + 1) v) :=
  fderiv_boundaryTransition hx hx' hb hz₀ v

end Manifold.BoundaryChartChange
