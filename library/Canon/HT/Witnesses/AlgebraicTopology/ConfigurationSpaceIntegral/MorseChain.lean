import Canon.AlgebraicTopology.ConfigurationSpaceIntegral.MorseChain
import Mathlib.Analysis.Calculus.MeanValue

open Set Filter Manifold
open scoped Topology ContDiff

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.ConfigurationSpaceIntegral.MorseChain

/-- The closed unit interval, as a type carrying its quadrant atlas (a synonym of `Icc 0 1`). -/
def UnitInterval : Type := Icc (0 : ℝ) 1

instance : TopologicalSpace UnitInterval := inferInstanceAs (TopologicalSpace (Icc (0 : ℝ) 1))

instance : CompactSpace UnitInterval := inferInstanceAs (CompactSpace (Icc (0 : ℝ) 1))

instance : T2Space UnitInterval := inferInstanceAs (T2Space (Icc (0 : ℝ) 1))

/-- The coordinate of a point of the unit interval. -/
def UnitInterval.val (z : UnitInterval) : ℝ := Subtype.val (p := fun x ↦ x ∈ Icc (0 : ℝ) 1) z

theorem UnitInterval.mem (z : UnitInterval) : z.val ∈ Icc (0 : ℝ) 1 :=
  Subtype.prop (p := fun x ↦ x ∈ Icc (0 : ℝ) 1) z

theorem UnitInterval.continuous_val : Continuous UnitInterval.val := continuous_subtype_val

/-- The point of the unit interval with coordinate `t`. -/
def UnitInterval.mk (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : UnitInterval := ⟨t, ht⟩

@[simp] theorem UnitInterval.val_mk (t : ℝ) (ht) : (UnitInterval.mk t ht).val = t := rfl

theorem UnitInterval.ext {z w : UnitInterval} (h : z.val = w.val) : z = w := Subtype.ext h

/-- The coordinate of the quadrant `[0, ∞) ⊆ ℝ¹`. -/
theorem continuous_coord : Continuous fun v : EuclideanQuadrant 1 ↦ v.val 0 :=
  (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val

/-- The left chart `[0, 1) → [0, 1)`, `z ↦ z`. -/
def leftChart : OpenPartialHomeomorph UnitInterval (EuclideanQuadrant 1) where
  source := {z | z.val < 1}
  target := {v | v.val 0 < 1}
  toFun z := ⟨WithLp.toLp 2 fun _ ↦ z.val, fun _ ↦ z.mem.1⟩
  invFun v := .mk (min (v.val 0) 1) ⟨le_min (v.2 0) zero_le_one, min_le_right _ _⟩
  map_source' z hz := hz
  map_target' v hv := by
    show min (v.val 0) 1 < 1
    exact min_lt_iff.2 (Or.inl hv)
  left_inv' z hz := UnitInterval.ext (by simp [min_eq_left z.mem.2])
  right_inv' v hv := by
    apply Subtype.ext
    ext i
    rw [Subsingleton.elim i 0]
    simp [min_eq_left (le_of_lt (show v.val 0 < 1 from hv))]
  open_source := isOpen_lt UnitInterval.continuous_val continuous_const
  open_target := isOpen_lt continuous_coord continuous_const
  continuousOn_toFun := by
    refine Continuous.continuousOn (Continuous.subtype_mk ?_ _)
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ UnitInterval.continuous_val)
  continuousOn_invFun := by
    refine Continuous.continuousOn (Continuous.subtype_mk ?_ _)
    exact continuous_coord.min continuous_const

/-- The right chart `(0, 1] → [0, 1)`, `z ↦ 1 - z`. -/
def rightChart : OpenPartialHomeomorph UnitInterval (EuclideanQuadrant 1) where
  source := {z | 0 < z.val}
  target := {v | v.val 0 < 1}
  toFun z := ⟨WithLp.toLp 2 fun _ ↦ 1 - z.val, fun _ ↦ sub_nonneg.2 z.mem.2⟩
  invFun v := .mk (max (1 - v.val 0) 0) ⟨le_max_right _ _, max_le (by linarith [v.2 0]) zero_le_one⟩
  map_source' z hz := by
    show 1 - z.val < 1
    linarith [show 0 < z.val from hz]
  map_target' v hv := by
    show 0 < max (1 - v.val 0) 0
    exact lt_max_iff.2 (Or.inl (by linarith [show v.val 0 < 1 from hv]))
  left_inv' z hz := UnitInterval.ext (by simp [max_eq_left z.mem.1])
  right_inv' v hv := by
    apply Subtype.ext
    ext i
    rw [Subsingleton.elim i 0]
    simp [max_eq_left (by linarith [show v.val 0 < 1 from hv] : (0 : ℝ) ≤ 1 - v.val 0)]
  open_source := isOpen_lt continuous_const UnitInterval.continuous_val
  open_target := isOpen_lt continuous_coord continuous_const
  continuousOn_toFun := by
    refine Continuous.continuousOn (Continuous.subtype_mk ?_ _)
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun _ ↦ continuous_const.sub UnitInterval.continuous_val)
  continuousOn_invFun := by
    refine Continuous.continuousOn (Continuous.subtype_mk ?_ _)
    exact (continuous_const.sub continuous_coord).max continuous_const

/-- The quadrant atlas of the unit interval: the left chart on `[0, 1)`, the right one at `1`. -/
instance : ChartedSpace (EuclideanQuadrant 1) UnitInterval where
  atlas := {leftChart, rightChart}
  chartAt z := if z.val < 1 then leftChart else rightChart
  mem_chart_source z := by
    by_cases h : z.val < 1
    · simp only [h, if_true]; exact h
    · simp only [h, if_false]
      show 0 < z.val
      linarith [not_lt.1 h]
  chart_mem_atlas z := by by_cases h : z.val < 1 <;> simp [h]

/-- The change of charts between the left and the right chart is `v ↦ 1 - v`. -/
theorem leftChart_symm_trans_rightChart {v : EuclideanQuadrant 1} (h₁ : v.val 0 < 1) :
    (modelWithCornersEuclideanQuadrant 1) (rightChart (leftChart.symm v)) =
      WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) - v.val := by
  ext i
  rw [Subsingleton.elim i 0]
  simp [modelWithCornersEuclideanQuadrant, leftChart, rightChart, min_eq_left h₁.le]

/-- The change of charts between the right and the left chart is `v ↦ 1 - v`. -/
theorem rightChart_symm_trans_leftChart {v : EuclideanQuadrant 1} (h₁ : v.val 0 < 1) :
    (modelWithCornersEuclideanQuadrant 1) (leftChart (rightChart.symm v)) =
      WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) - v.val := by
  ext i
  rw [Subsingleton.elim i 0]
  simp [modelWithCornersEuclideanQuadrant, leftChart, rightChart,
    max_eq_left (by linarith : (0 : ℝ) ≤ 1 - v.val 0)]

/-- The quadrant atlas of the unit interval is smooth. -/
instance : IsManifold (modelWithCornersEuclideanQuadrant 1) ∞ UnitInterval := by
  have M : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) - w :=
    contDiff_const.sub contDiff_id
  apply isManifold_of_contDiffOn
  intro e e' he he'
  simp only [atlas] at he he'
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · exact (mem_groupoid_of_pregroupoid.mpr (symm_trans_mem_contDiffGroupoid _)).1
  · apply M.contDiffOn.congr
    rintro _ ⟨⟨hz₁, hz₂⟩, ⟨v, rfl⟩⟩
    simp only [mem_preimage, ModelWithCorners.left_inv] at hz₁ hz₂
    simp only [Function.comp_apply, ModelWithCorners.left_inv, OpenPartialHomeomorph.coe_trans]
    exact leftChart_symm_trans_rightChart hz₁
  · apply M.contDiffOn.congr
    rintro _ ⟨⟨hz₁, hz₂⟩, ⟨v, rfl⟩⟩
    simp only [mem_preimage, ModelWithCorners.left_inv] at hz₁ hz₂
    simp only [Function.comp_apply, ModelWithCorners.left_inv, OpenPartialHomeomorph.coe_trans]
    exact rightChart_symm_trans_leftChart hz₁
  · exact (mem_groupoid_of_pregroupoid.mpr (symm_trans_mem_contDiffGroupoid _)).1

theorem chartAt_of_lt {z : UnitInterval} (h : z.val < 1) :
    chartAt (EuclideanQuadrant 1) z = leftChart :=
  if_pos h

theorem chartAt_of_not_lt {z : UnitInterval} (h : ¬ z.val < 1) :
    chartAt (EuclideanQuadrant 1) z = rightChart :=
  if_neg h

/-- Between two points with the same preferred chart, the tangent change of coordinates is the
identity. -/
theorem tangentCoordChange_of_chartAt_eq {y p : UnitInterval}
    (h : chartAt (EuclideanQuadrant 1) y = chartAt (EuclideanQuadrant 1) p)
    (hy : y ∈ (chartAt (EuclideanQuadrant 1) p).source) (v : EuclideanSpace ℝ (Fin 1)) :
    tangentCoordChange (modelWithCornersEuclideanQuadrant 1) y p y v = v := by
  have : extChartAt (modelWithCornersEuclideanQuadrant 1) y =
      extChartAt (modelWithCornersEuclideanQuadrant 1) p := by
    simp only [extChartAt, h]
  rw [tangentCoordChange_def, this, ← tangentCoordChange_def]
  exact tangentCoordChange_self (by rwa [extChartAt_source])

/-- From the left chart at an interior point to the right chart, the tangent change of
coordinates is `-1`. -/
theorem tangentCoordChange_left_right {y p : UnitInterval} (hy : 0 < y.val) (hy1 : y.val < 1)
    (hp : ¬ p.val < 1) :
    tangentCoordChange (modelWithCornersEuclideanQuadrant 1) y p y =
      -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  set I := modelWithCornersEuclideanQuadrant 1
  set c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  set w₀ : EuclideanSpace ℝ (Fin 1) := I (leftChart y)
  have hw₀ : w₀ 0 = y.val := rfl
  set U : Set (EuclideanSpace ℝ (Fin 1)) := {w | 0 < w 0 ∧ w 0 < 1}
  have hU : U ∈ 𝓝 w₀ :=
    ((isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 1)).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (0 : Fin 1)).continuous continuous_const)).mem_nhds
      ⟨by show 0 < w₀ 0; rw [hw₀]; exact hy, by show w₀ 0 < 1; rw [hw₀]; exact hy1⟩
  have hq : ∀ w ∈ U, ∃ v : EuclideanQuadrant 1, I v = w ∧ v.val 0 < 1 := fun w hw ↦
    ⟨⟨w, fun i ↦ Subsingleton.elim i 0 ▸ hw.1.le⟩, rfl, hw.2⟩
  have hrange : range I ∈ 𝓝 w₀ := Filter.mem_of_superset hU fun w hw ↦ by
    obtain ⟨v, hv, -⟩ := hq w hw
    exact ⟨v, hv⟩
  have heq : (I ∘ rightChart) ∘ (leftChart.symm ∘ I.symm) =ᶠ[𝓝 w₀] fun w ↦ c - w := by
    filter_upwards [hU] with w hw
    obtain ⟨v, rfl, hv⟩ := hq w hw
    simp only [Function.comp_apply, ModelWithCorners.left_inv]
    exact leftChart_symm_trans_rightChart hv
  rw [tangentCoordChange_def]
  simp only [extChartAt, chartAt_of_lt hy1, chartAt_of_not_lt hp,
    OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm]
  change fderivWithin ℝ ((I ∘ rightChart) ∘ (leftChart.symm ∘ I.symm)) (range I) w₀ = _
  rw [fderivWithin_of_mem_nhds hrange, heq.fderiv_eq, fderiv_const_sub, fderiv_fun_id]

/-- The standard orientation of `ℝ¹`. -/
def stdOrientation : Orientation ℝ (EuclideanSpace ℝ (Fin 1)) (Fin 1) :=
  (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation

/-- The orientation of `[0, 1]` read in the preferred chart: standard in the left chart, opposite
in the right chart `z ↦ 1 - z`. -/
def orient (z : UnitInterval) : Orientation ℝ (EuclideanSpace ℝ (Fin 1)) (Fin 1) :=
  if z.val < 1 then stdOrientation else -stdOrientation

theorem orient_coordChange (p : UnitInterval) : ∀ᶠ y in 𝓝 p,
    ∀ e : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1),
      ⇑e = tangentCoordChange (modelWithCornersEuclideanQuadrant 1) y p y →
        Orientation.map (Fin 1) e (orient y) = orient p := by
  have hrefl : ∀ y : UnitInterval,
      chartAt (EuclideanQuadrant 1) y = chartAt (EuclideanQuadrant 1) p →
      y ∈ (chartAt (EuclideanQuadrant 1) p).source → orient y = orient p →
      ∀ e : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1),
        ⇑e = tangentCoordChange (modelWithCornersEuclideanQuadrant 1) y p y →
          Orientation.map (Fin 1) e (orient y) = orient p := by
    intro y hc hs ho e he
    have : e = LinearEquiv.refl ℝ _ := LinearEquiv.ext fun v ↦ by
      rw [he]; exact tangentCoordChange_of_chartAt_eq hc hs v
    subst this
    rw [Orientation.map_refl]
    exact ho
  by_cases hp : p.val < 1
  · filter_upwards [(isOpen_lt UnitInterval.continuous_val continuous_const).mem_nhds hp]
      with y (hy : y.val < 1)
    refine hrefl y (by rw [chartAt_of_lt hy, chartAt_of_lt hp]) (by rw [chartAt_of_lt hp]; exact hy)
      (by simp only [orient, hy, hp])
  · have hp' : (1 / 2 : ℝ) < p.val := by linarith [not_lt.1 hp]
    filter_upwards [(isOpen_lt continuous_const UnitInterval.continuous_val).mem_nhds hp']
      with y (hy : 1 / 2 < y.val)
    by_cases hy1 : y.val < 1
    · intro e he
      have he' : (e : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) =
          -LinearMap.id := LinearMap.ext fun v ↦ by
        show e v = -v
        rw [he, tangentCoordChange_left_right (by linarith) hy1 hp]
        rfl
      simp only [orient, hy1, hp, if_true, if_false]
      rw [Orientation.map_eq_neg_iff_det_neg _ _ (by simp), he']
      rw [show (-LinearMap.id : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) =
        (-1 : ℝ) • LinearMap.id by simp, LinearMap.det_smul, LinearMap.det_id,
        finrank_euclideanSpace_fin]
      norm_num
    · refine hrefl y (by rw [chartAt_of_not_lt hy1, chartAt_of_not_lt hp])
        (by rw [chartAt_of_not_lt hp]; show 0 < y.val; linarith) (by simp only [orient, hy1, hp])

/-- The inclusion `[0, 1] → ℝ` is smooth for the quadrant atlas. -/
theorem contMDiff_val :
    ContMDiff (modelWithCornersEuclideanQuadrant 1) 𝓘(ℝ, ℝ) ∞ UnitInterval.val := by
  rw [contMDiff_iff]
  refine ⟨UnitInterval.continuous_val, fun x _ ↦ ?_⟩
  have hp : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  by_cases hx : x.val < 1
  · refine hp.contDiffOn.congr ?_
    rintro _ ⟨hw, -⟩
    rw [extChartAt_target] at hw
    obtain ⟨hw, ⟨v, rfl⟩⟩ := hw
    simp only [extChartAt, chartAt_of_lt hx, mem_preimage, ModelWithCorners.left_inv] at hw ⊢
    simp only [OpenPartialHomeomorph.extend_coe_symm, Function.comp_apply,
      ModelWithCorners.left_inv]
    simp [leftChart, min_eq_left (le_of_lt (show v.val 0 < 1 from hw))]
    rfl
  · refine ((contDiff_const (c := (1 : ℝ))).sub hp).contDiffOn.congr ?_
    rintro _ ⟨hw, -⟩
    rw [extChartAt_target] at hw
    obtain ⟨hw, ⟨v, rfl⟩⟩ := hw
    simp only [extChartAt, chartAt_of_not_lt hx, mem_preimage, ModelWithCorners.left_inv] at hw ⊢
    simp only [OpenPartialHomeomorph.extend_coe_symm, Function.comp_apply,
      ModelWithCorners.left_inv]
    simp [rightChart, max_eq_left (by linarith [show v.val 0 < 1 from hw] : (0 : ℝ) ≤ 1 - v.val 0)]
    rfl

/-- The oriented `1`-chain `σ : [0, 1] → ℝ`, the inclusion, with the standard orientation. -/
def unitIntervalMap : OrientedCornerMap.{0} 𝓘(ℝ, ℝ) ℝ 1 where
  carrier := UnitInterval
  orientation := orient
  orientation_coordChange := orient_coordChange
  toFun := UnitInterval.val
  contMDiff_toFun := contMDiff_val

/-- The open part `(0, 1)` of `[0, 1]`. -/
def openInterval : Set UnitInterval := {z | 0 < z.val ∧ z.val < 1}

theorem isOpen_openInterval : IsOpen openInterval :=
  (isOpen_lt continuous_const UnitInterval.continuous_val).inter
    (isOpen_lt UnitInterval.continuous_val continuous_const)

theorem dense_openInterval : Dense openInterval := by
  refine (Subtype.dense_iff (s := Icc (0 : ℝ) 1) (t := openInterval)).2 ?_
  have : Subtype.val '' (openInterval : Set (Icc (0 : ℝ) 1)) = Ioo 0 1 := by
    ext t
    exact ⟨fun ⟨z, hz, h⟩ ↦ h ▸ hz, fun ht ↦ ⟨⟨t, Ioo_subset_Icc_self ht⟩, ht, rfl⟩⟩
  rw [this, closure_Ioo zero_ne_one]

/-- `[0, 1]`, as an oriented `1`-chain of `ℝ` with `U = (0, 1)`, extends the inclusion
`ev : (0, 1) → ℝ` along `pos = id`: the compactification of the open interval to a closed chain.
-/
def unitIntervalChain :
    OrientedCornerMap.Extending 𝓘(ℝ, ℝ) (id : ℝ → ℝ) (S := Ioo (0 : ℝ) 1) Subtype.val 1 where
  toMap := unitIntervalMap
  openPart := openInterval
  isOpen_openPart := isOpen_openInterval
  dense_openPart := dense_openInterval
  equiv :=
    { toFun u := ⟨u.1.val, u.2⟩
      invFun s := ⟨.mk s.1 (Ioo_subset_Icc_self s.2), s.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  pos_toFun _ := rfl

/-- The point of the unit interval nearest to `x` (the clamp `ℝ → [0, 1]`). -/
def UnitInterval.clamp (x : ℝ) : UnitInterval := projIcc (0 : ℝ) 1 zero_le_one x

theorem UnitInterval.val_clamp {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : (UnitInterval.clamp x).val = x :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one hx)

theorem UnitInterval.continuous_clamp : Continuous UnitInterval.clamp :=
  continuous_projIcc (h := zero_le_one)

/-- The closed unit square `[0, 1]²`. -/
def Square : Type := Fin 2 → UnitInterval

instance : TopologicalSpace Square := inferInstanceAs (TopologicalSpace (Fin 2 → UnitInterval))

instance : CompactSpace Square := inferInstanceAs (CompactSpace (Fin 2 → UnitInterval))

instance : T2Space Square := inferInstanceAs (T2Space (Fin 2 → UnitInterval))

/-- The `i`-th coordinate of a point of the square. -/
def Square.coord (z : Square) (i : Fin 2) : ℝ := UnitInterval.val (z i)

theorem Square.coord_mem (z : Square) (i : Fin 2) : z.coord i ∈ Icc (0 : ℝ) 1 := (z i).mem

theorem Square.continuous_coord (i : Fin 2) : Continuous fun z : Square ↦ z.coord i :=
  UnitInterval.continuous_val.comp
    (continuous_apply i : Continuous fun f : Fin 2 → UnitInterval ↦ f i)

theorem Square.ext {z w : Square} (h : ∀ i, z.coord i = w.coord i) : z = w :=
  funext fun i ↦ UnitInterval.ext (h i)

/-- The reflection `x ↦ 1 - x` of `[0, 1]` (for `b = true`), or the identity (for `b = false`). -/
def refl (b : Bool) (x : ℝ) : ℝ := if b then 1 - x else x

theorem refl_refl (b : Bool) (x : ℝ) : refl b (refl b x) = x := by cases b <;> simp [refl]

theorem refl_mem (b : Bool) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : refl b x ∈ Icc (0 : ℝ) 1 := by
  cases b
  · exact hx
  · exact ⟨by simp [refl]; linarith [hx.2], by simp [refl]; linarith [hx.1]⟩

theorem continuous_refl (b : Bool) : Continuous (refl b) := by
  cases b
  · exact continuous_id
  · exact continuous_const.sub continuous_id

/-- A coordinate of the quadrant `[0, ∞)² ⊆ ℝ²`. -/
theorem continuous_quadrant_coord (i : Fin 2) : Continuous fun v : EuclideanQuadrant 2 ↦ v.val i :=
  (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val

/-- The chart of the square at a corner: the coordinate `i` is read as `z i` (`c i = false`, near
the edge `z i = 0`) or as `1 - z i` (`c i = true`, near the edge `z i = 1`). -/
def chart (c : Fin 2 → Bool) : OpenPartialHomeomorph Square (EuclideanQuadrant 2) where
  source := {z | ∀ i, refl (c i) (z.coord i) < 1}
  target := {v | ∀ i, v.val i < 1}
  toFun z := ⟨WithLp.toLp 2 fun i ↦ refl (c i) (z.coord i), fun i ↦ (refl_mem _ (z.coord_mem i)).1⟩
  invFun v := fun i ↦ UnitInterval.clamp (refl (c i) (v.val i))
  map_source' z hz := hz
  map_target' v hv i := by
    show refl (c i) (UnitInterval.val (UnitInterval.clamp _)) < 1
    rw [UnitInterval.val_clamp (refl_mem _ ⟨v.2 i, (hv i).le⟩), refl_refl]
    exact hv i
  left_inv' z _ := Square.ext fun i ↦ by
    show UnitInterval.val (UnitInterval.clamp _) = _
    rw [UnitInterval.val_clamp (refl_mem _ (refl_mem _ (z.coord_mem i))), refl_refl]
  right_inv' v hv := by
    apply Subtype.ext
    ext i
    show refl (c i) (UnitInterval.val (UnitInterval.clamp _)) = v.val i
    rw [UnitInterval.val_clamp (refl_mem _ ⟨v.2 i, (hv i).le⟩), refl_refl]
  open_source := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt ((continuous_refl _).comp (Square.continuous_coord i)) continuous_const
  open_target := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt (continuous_quadrant_coord i) continuous_const
  continuousOn_toFun := by
    refine Continuous.continuousOn (Continuous.subtype_mk ?_ _)
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i ↦ (continuous_refl _).comp (Square.continuous_coord i))
  continuousOn_invFun := by
    refine Continuous.continuousOn ?_
    exact continuous_pi fun i ↦ UnitInterval.continuous_clamp.comp ((continuous_refl _).comp
      (continuous_quadrant_coord i))

/-- The corner type of a point: `c i = true` iff the point is on the edge `z i = 1`. -/
def corner (z : Square) (i : Fin 2) : Bool := decide (z.coord i = 1)

/-- The quadrant atlas of the square: four corner charts. -/
instance : ChartedSpace (EuclideanQuadrant 2) Square where
  atlas := range chart
  chartAt z := chart (corner z)
  mem_chart_source z i := by
    by_cases h : z.coord i = 1
    · simp [corner, h, refl]
    · simp only [corner, h, decide_false, refl, Bool.false_eq_true, if_false]
      exact lt_of_le_of_ne (z.coord_mem i).2 h
  chart_mem_atlas z := mem_range_self _

/-- The sign matrix `diag(±1)` of the change of charts from `c` to `c'`. -/
def signMap (c c' : Fin 2 → Bool) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun w := WithLp.toLp 2 fun i ↦ if c i = c' i then w i else -w i
      map_add' w w' := by ext i; simp only [PiLp.add_apply]; split_ifs <;> ring
      map_smul' a w := by ext i; simp only [PiLp.smul_apply, smul_eq_mul]; split_ifs <;> simp }

@[simp] theorem signMap_apply (c c' : Fin 2 → Bool) (w : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    signMap c c' w i = if c i = c' i then w i else -w i := rfl

/-- The change of charts from `c` to `c'`, an affine map `w ↦ diag(±1) w + k`. -/
def transition (c c' : Fin 2 → Bool) (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  signMap c c' w + WithLp.toLp 2 fun i ↦ if c i = c' i then 0 else 1

theorem transition_apply (c c' : Fin 2 → Bool) {v : EuclideanQuadrant 2} (hv : ∀ i, v.val i < 1) :
    (modelWithCornersEuclideanQuadrant 2) (chart c' ((chart c).symm v)) =
      transition c c' ((modelWithCornersEuclideanQuadrant 2) v) := by
  ext i
  have h := UnitInterval.val_clamp (refl_mem (c i) ⟨v.2 i, (hv i).le⟩)
  change refl (c' i) (UnitInterval.val (UnitInterval.clamp _)) = _
  rw [h]
  simp only [transition, PiLp.add_apply, signMap_apply]
  have hI : (modelWithCornersEuclideanQuadrant 2 : EuclideanQuadrant 2 → _) v = v.val := rfl
  cases c i <;> cases c' i <;> simp [refl, hI]
  all_goals ring

theorem contDiff_transition (c c' : Fin 2 → Bool) : ContDiff ℝ ∞ (transition c c') :=
  (signMap c c').contDiff.add contDiff_const

theorem hasFDerivAt_transition (c c' : Fin 2 → Bool) (w : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (transition c c') (signMap c c') w :=
  (signMap c c').hasFDerivAt.add_const _

/-- The corner atlas of the square is smooth. -/
instance : IsManifold (modelWithCornersEuclideanQuadrant 2) ∞ Square := by
  apply isManifold_of_contDiffOn
  rintro e e' ⟨c, rfl⟩ ⟨c', rfl⟩
  apply (contDiff_transition c c').contDiffOn.congr
  rintro _ ⟨⟨hz₁, -⟩, ⟨v, rfl⟩⟩
  simp only [ModelWithCorners.left_inv] at hz₁
  simp only [Function.comp_apply, ModelWithCorners.left_inv, OpenPartialHomeomorph.coe_trans]
  exact transition_apply c c' hz₁

/-- The tangent change of coordinates of the square is the sign matrix of the two corners. -/
theorem tangentCoordChange_eq (y p : Square) :
    tangentCoordChange (modelWithCornersEuclideanQuadrant 2) y p y =
      signMap (corner y) (corner p) := by
  set I := modelWithCornersEuclideanQuadrant 2
  rw [tangentCoordChange_def]
  have heq : (extChartAt I p ∘ (extChartAt I y).symm) =ᶠ[𝓝[range I] (extChartAt I y y)]
      transition (corner y) (corner p) := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) y] with w hw
    rw [extChartAt_target] at hw
    obtain ⟨hw, ⟨v, rfl⟩⟩ := hw
    simp only [mem_preimage, ModelWithCorners.left_inv] at hw
    simp only [extChartAt, Function.comp_apply, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, ModelWithCorners.left_inv]
    exact transition_apply _ _ hw
  rw [heq.fderivWithin_eq_of_mem (mem_range_self _)]
  exact (hasFDerivAt_transition _ _ _).hasFDerivWithinAt.fderivWithin
    (I.uniqueDiffOn _ (mem_range_self _))

/-- The standard basis of `ℝ²`. -/
def stdBasis : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

/-- The sign `-1` on the coordinates read reflected. -/
def cornerSign (c : Fin 2 → Bool) (i : Fin 2) : ℝˣ := if c i then -1 else 1

/-- The orientation of the square read in the preferred chart at `z`: the standard orientation of
`[0, 1]²`, pulled through the reflections of that chart. -/
def squareOrient (z : Square) : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) :=
  (stdBasis.unitsSMul (cornerSign (corner z))).orientation

theorem squareOrient_coordChange (p : Square) : ∀ᶠ y in 𝓝 p,
    ∀ e : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      ⇑e = tangentCoordChange (modelWithCornersEuclideanQuadrant 2) y p y →
        Orientation.map (Fin 2) e (squareOrient y) = squareOrient p := by
  refine Eventually.of_forall fun y e he ↦ ?_
  rw [squareOrient, squareOrient, ← Module.Basis.orientation_map]
  congr 1
  refine Module.Basis.eq_of_apply_eq fun i ↦ ?_
  rw [Module.Basis.map_apply, Module.Basis.unitsSMul_apply, Module.Basis.unitsSMul_apply,
    Units.smul_def, Units.smul_def, LinearEquiv.map_smul, he, tangentCoordChange_eq]
  ext j
  simp only [stdBasis, EuclideanSpace.basisFun_toBasis, PiLp.smul_apply, signMap_apply,
    smul_eq_mul, cornerSign, PiLp.basisFun_apply]
  by_cases hij : i = j
  · subst hij
    cases corner y i <;> cases corner p i <;> simp
  · simp [Ne.symm hij]

/-- The oriented `2`-chain `id : [0, 1]² → [0, 1]²` (with the corner atlas and orientation). -/
def squareMap : OrientedCornerMap.{0} (modelWithCornersEuclideanQuadrant 2) Square 2 where
  carrier := Square
  orientation := squareOrient
  orientation_coordChange := squareOrient_coordChange
  toFun := id
  contMDiff_toFun := contMDiff_id

/-- The open square `(0, 1)²`. -/
def openSquare : Set Square := Set.pi univ fun _ ↦ openInterval

theorem isOpen_openSquare : IsOpen openSquare :=
  isOpen_set_pi finite_univ fun _ _ ↦ isOpen_openInterval

theorem dense_openSquare : Dense openSquare := dense_pi _ fun _ _ ↦ dense_openInterval

theorem mem_openSquare {z : Square} (hz : z ∈ openSquare) (i : Fin 2) :
    0 < z.coord i ∧ z.coord i < 1 :=
  hz i (mem_univ i)

open Bundle

/-- The trivial line bundle `E = pt × ℝ` over a point. -/
abbrev Line : Type := TotalSpace ℝ (Bundle.Trivial Unit ℝ)

/-- The point of `E` with fibre coordinate `x`. -/
def pt (x : ℝ) : Line := ⟨(), x⟩

theorem continuous_pt : Continuous pt :=
  (Bundle.Trivial.homeomorphProd Unit ℝ).symm.continuous.comp
    (continuous_const.prodMk continuous_id)

theorem continuous_fiber : Continuous fun z : Line ↦ (z.2 : ℝ) :=
  (Bundle.Trivial.homeomorphProd Unit ℝ).continuous.snd

theorem pt_snd (z : Line) : pt z.2 = z := by
  obtain ⟨⟨⟩, x⟩ := z
  rfl

/-- The constant vertical vector field `ξ ≡ 1` on `E`; its flow `Φ^T_{-ξ}` is `x ↦ x - T`. -/
def unitField : Line → ℝ := fun _ ↦ 1

/-- `M₂(ξ)` for `ξ ≡ 1`: the pairs `(x, y)` with `y < x`. -/
theorem mem_verticalFlowLineSpace_iff (z : Line × Line) :
    z ∈ verticalFlowLineSpace unitField ↔ (z.2.2 : ℝ) < z.1.2 := by
  obtain ⟨⟨⟨⟩, x⟩, ⟨⟨⟩, y⟩⟩ := z
  constructor
  · rintro ⟨-, γ, hγ, h0, T, hT, hz⟩
    have hd : ∀ t, HasDerivAt (fun t ↦ γ t + t) 0 t := fun t ↦ by
      have h1 : HasDerivAt γ (-1 : ℝ) t := by simpa [unitField] using hγ t
      exact (h1.add (hasDerivAt_id' t)).congr_deriv (by norm_num)
    have hc := is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt)
      (fun t ↦ (hd t).deriv) T 0
    have hy : y = γ T := congrArg (fun w : Line ↦ (w.2 : ℝ)) hz.symm
    have hx : x = γ 0 := h0.symm
    simp only [add_zero] at hc
    show y < x
    linarith
  · intro h
    refine ⟨rfl, fun t ↦ x - t, fun t ↦ ?_, sub_zero x, x - y, sub_pos.2 h, ?_⟩
    · simpa [unitField] using (hasDerivAt_id t).const_sub x
    · show (⟨(), x - (x - y)⟩ : Line) = ⟨(), y⟩
      rw [sub_sub_cancel]

theorem notMem_extendedDiagonal {z : Line × Line} (h : (z.2.2 : ℝ) < z.1.2) :
    (z.1.toOnePoint, z.2.toOnePoint) ∉ extendedDiagonal ℝ (Bundle.Trivial Unit ℝ) := by
  obtain ⟨⟨⟨⟩, x⟩, ⟨⟨⟩, y⟩⟩ := z
  rintro ⟨-, h1 | h1 | h1⟩
  · have : x = y := by simpa [TotalSpace.toOnePoint] using h1
    exact (ne_of_gt h) this
  · exact OnePoint.coe_ne_infty _ h1
  · exact OnePoint.coe_ne_infty _ h1

/-- `M₂(ξ) - Δ̂_E` for `ξ ≡ 1`, as `FlowLineChain` takes it. -/
abbrev FlowSpace : Type := {z : Line × Line // z ∈ verticalFlowLineSpace unitField ∧
  (z.1.toOnePoint, z.2.toOnePoint) ∉ extendedDiagonal ℝ (Bundle.Trivial Unit ℝ)}

theorem FlowSpace.lt (w : FlowSpace) : (w.1.2.2 : ℝ) < w.1.1.2 :=
  (mem_verticalFlowLineSpace_iff _).1 w.2.1

/-- The flow-line pair `(x, y)`, `y < x`. -/
def FlowSpace.mk (x y : ℝ) (h : y < x) : FlowSpace :=
  ⟨(pt x, pt y), (mem_verticalFlowLineSpace_iff (pt x, pt y)).2 h, notMem_extendedDiagonal h⟩

/-- The logit `(0, 1) → ℝ`, `s ↦ log (s / (1 - s))`. -/
def logit (s : ℝ) : ℝ := Real.log (s / (1 - s))

/-- The sigmoid `ℝ → (0, 1)`, inverse to `logit`. -/
def sigm (x : ℝ) : ℝ := 1 / (1 + Real.exp (-x))

/-- `(0, 1) → (0, ∞)`, `t ↦ t / (1 - t)`. -/
def gap (t : ℝ) : ℝ := t / (1 - t)

/-- `(0, ∞) → (0, 1)`, `d ↦ d / (1 + d)`, inverse to `gap`. -/
def ungap (d : ℝ) : ℝ := d / (1 + d)

theorem sigm_mem (x : ℝ) : sigm x ∈ Ioo (0 : ℝ) 1 := by
  have := Real.exp_pos (-x)
  exact ⟨by unfold sigm; positivity, by unfold sigm; rw [div_lt_one (by linarith)]; linarith⟩

theorem logit_sigm (x : ℝ) : logit (sigm x) = x := by
  have he := Real.exp_pos (-x)
  have : sigm x / (1 - sigm x) = Real.exp x := by
    unfold sigm
    rw [Real.exp_neg] at he ⊢
    have : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
    field_simp
    ring
  rw [logit, this, Real.log_exp]

theorem sigm_logit {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : sigm (logit s) = s := by
  have h1 : 0 < 1 - s := sub_pos.2 hs.2
  rw [sigm, logit, Real.exp_neg, Real.exp_log (div_pos hs.1 h1)]
  have : s ≠ 0 := hs.1.ne'
  have : 1 - s ≠ 0 := h1.ne'
  field_simp
  ring

theorem gap_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < gap t := div_pos ht.1 (sub_pos.2 ht.2)

theorem ungap_mem {d : ℝ} (hd : 0 < d) : ungap d ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos hd (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

theorem gap_ungap {d : ℝ} (hd : 0 < d) : gap (ungap d) = d := by
  have : 1 + d ≠ 0 := by linarith
  unfold gap ungap
  field_simp
  ring_nf

theorem ungap_gap {t : ℝ} (ht : t < 1) : ungap (gap t) = t := by
  have : 1 - t ≠ 0 := by linarith
  unfold gap ungap
  field_simp
  ring_nf

theorem continuous_logit {α : Type*} [TopologicalSpace α] {f : α → ℝ} (hf : Continuous f)
    (h : ∀ a, f a ∈ Ioo (0 : ℝ) 1) : Continuous fun a ↦ logit (f a) :=
  (hf.div (continuous_const.sub hf) fun a ↦ (sub_pos.2 (h a).2).ne').log fun a ↦
    (div_pos (h a).1 (sub_pos.2 (h a).2)).ne'

theorem continuous_gap {α : Type*} [TopologicalSpace α] {f : α → ℝ} (hf : Continuous f)
    (h : ∀ a, f a < 1) : Continuous fun a ↦ gap (f a) :=
  hf.div (continuous_const.sub hf) fun a ↦ (sub_pos.2 (h a)).ne'

theorem continuous_sigm {α : Type*} [TopologicalSpace α] {f : α → ℝ} (hf : Continuous f) :
    Continuous fun a ↦ sigm (f a) :=
  continuous_const.div (continuous_const.add (Real.continuous_exp.comp hf.neg)) fun _ ↦
    (add_pos one_pos (Real.exp_pos _)).ne'

theorem continuous_ungap {α : Type*} [TopologicalSpace α] {f : α → ℝ} (hf : Continuous f)
    (h : ∀ a, 0 < f a) : Continuous fun a ↦ ungap (f a) :=
  hf.div (continuous_const.add hf) fun a ↦ (add_pos one_pos (h a)).ne'

/-- The point `(s, t)` of the square (clamped to `[0, 1]`). -/
def Square.mk (s t : ℝ) : Square := ![UnitInterval.clamp s, UnitInterval.clamp t]

theorem Square.coord_mk_zero {s : ℝ} (t : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    (Square.mk s t).coord 0 = s :=
  UnitInterval.val_clamp hs

theorem Square.coord_mk_one (s : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (Square.mk s t).coord 1 = t :=
  UnitInterval.val_clamp ht

/-- `(0, 1)² → M₂(ξ) - Δ̂_E`, `(s, t) ↦ (x, x - t / (1 - t))` with `x = logit s`. -/
def toFlow (u : openSquare) : FlowSpace :=
  FlowSpace.mk (logit (u.1.coord 0)) (logit (u.1.coord 0) - gap (u.1.coord 1))
    (sub_lt_self _ (gap_pos (mem_openSquare u.2 1)))

/-- `M₂(ξ) - Δ̂_E → (0, 1)²`, `(x, y) ↦ (sigm x, ungap (x - y))`. -/
def ofFlow (w : FlowSpace) : openSquare :=
  ⟨Square.mk (sigm w.1.1.2) (ungap (w.1.1.2 - w.1.2.2)), fun i _ ↦ by
    fin_cases i
    · show 0 < (Square.mk _ _).coord 0 ∧ (Square.mk _ _).coord 0 < 1
      rw [Square.coord_mk_zero _ (Ioo_subset_Icc_self (sigm_mem _))]
      exact sigm_mem _
    · have h := ungap_mem (sub_pos.2 w.lt)
      show 0 < (Square.mk _ _).coord 1 ∧ (Square.mk _ _).coord 1 < 1
      rw [Square.coord_mk_one _ (Ioo_subset_Icc_self h)]
      exact h⟩

/-- `(0, 1)² ≃ M₂(ξ) - Δ̂_E`. -/
def flowEquiv : openSquare ≃ FlowSpace where
  toFun := toFlow
  invFun := ofFlow
  left_inv u := by
    have h0 := mem_openSquare u.2 0
    have h1 := mem_openSquare u.2 1
    apply Subtype.ext
    apply Square.ext
    intro i
    fin_cases i
    · show (Square.mk _ _).coord 0 = _
      rw [Square.coord_mk_zero _ (Ioo_subset_Icc_self (sigm_mem _))]
      exact sigm_logit h0
    · show (Square.mk _ _).coord 1 = _
      have : ungap (logit (u.1.coord 0) - (logit (u.1.coord 0) - gap (u.1.coord 1))) =
          u.1.coord 1 := by
        rw [sub_sub_cancel, ungap_gap h1.2]
      show (Square.mk _ (ungap (logit (u.1.coord 0) -
        (logit (u.1.coord 0) - gap (u.1.coord 1))))).coord 1 = _
      rw [this, Square.coord_mk_one _ (Ioo_subset_Icc_self h1)]
      rfl
  right_inv w := by
    have hs := Square.coord_mk_zero (ungap (w.1.1.2 - w.1.2.2))
      (Ioo_subset_Icc_self (sigm_mem w.1.1.2))
    have ht := Square.coord_mk_one (sigm w.1.1.2)
      (Ioo_subset_Icc_self (ungap_mem (sub_pos.2 w.lt)))
    apply Subtype.ext
    apply Prod.ext
    · show pt (logit ((Square.mk _ _).coord 0)) = _
      rw [hs, logit_sigm, pt_snd]
    · show pt (logit ((Square.mk _ _).coord 0) - gap ((Square.mk _ _).coord 1)) = _
      rw [hs, ht, logit_sigm, gap_ungap (sub_pos.2 w.lt), sub_sub_cancel, pt_snd]

theorem continuous_toFlow : Continuous toFlow := by
  have hc : ∀ i, Continuous fun u : openSquare ↦ u.1.coord i := fun i ↦
    (Square.continuous_coord i).comp continuous_subtype_val
  have hl := continuous_logit (hc 0) fun u ↦ mem_openSquare u.2 0
  refine Continuous.subtype_mk ((continuous_pt.comp hl).prodMk (continuous_pt.comp
    (hl.sub (continuous_gap (hc 1) fun u ↦ (mem_openSquare u.2 1).2)))) _

theorem continuous_ofFlow : Continuous ofFlow := by
  have hx : Continuous fun w : FlowSpace ↦ (w.1.1.2 : ℝ) :=
    continuous_fiber.comp (continuous_fst.comp continuous_subtype_val)
  have hy : Continuous fun w : FlowSpace ↦ (w.1.2.2 : ℝ) :=
    continuous_fiber.comp (continuous_snd.comp continuous_subtype_val)
  refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
  fin_cases i
  · exact UnitInterval.continuous_clamp.comp (continuous_sigm hx)
  · exact UnitInterval.continuous_clamp.comp
      (continuous_ungap (hx.sub hy) fun w ↦ sub_pos.2 w.lt)

/-- The blow-down `pos : [0, 1]² → E^∞ ×_B E^∞` (pointwise the extension of the inclusion of
`M₂(ξ) - Δ̂_E` to the closed square): `(s, t) ↦ (x, x - t / (1 - t))`, `x = logit s`, with `∞` for
the coordinates that run off to infinity (`s ∈ {0, 1}`, or `t = 1` in the second one); the edge
`t = 0` goes to the diagonal. -/
def flowPos (z : Square) :
    (TotalSpace (OnePoint ℝ) fun b ↦ OnePoint (Bundle.Trivial Unit ℝ b)) ×
      (TotalSpace (OnePoint ℝ) fun b ↦ OnePoint (Bundle.Trivial Unit ℝ b)) :=
  (⟨(), if 0 < z.coord 0 ∧ z.coord 0 < 1 then (logit (z.coord 0) : OnePoint ℝ) else OnePoint.infty⟩,
    ⟨(), if 0 < z.coord 0 ∧ z.coord 0 < 1 ∧ z.coord 1 < 1 then
      (logit (z.coord 0) - gap (z.coord 1) : OnePoint ℝ) else OnePoint.infty⟩)

/-- The chain `M(ξ)` for the constant field `ξ ≡ 1` on the trivial line bundle `ℝ → pt`
(fibre `F = ℝ`, `k = 0`, `n = dim E + 1 = 2`): `M₂(ξ) - Δ̂_E = {(x, y) | y < x}` is the open
half-plane, compactified to the closed square `[0, 1]²` with its corners, and `M(ξ)` is the
identity of the square into `EC₂(π)`'s stand-in `X = [0, 1]²` with the blow-down `flowPos`. The
open part `(0, 1)²` is homeomorphic to `M₂(ξ) - Δ̂_E` by `(s, t) ↦ (logit s, logit s - t/(1 - t))`.
-/
def constFieldFlowLineChain :
    FlowLineChain (modelWithCornersEuclideanQuadrant 2) unitField flowPos 2 where
  toMap := squareMap
  openPart := openSquare
  isOpen_openPart := isOpen_openSquare
  dense_openPart := dense_openSquare
  equiv := flowEquiv
  pos_toFun u := by
    have h0 := mem_openSquare u.2 0
    have h1 := mem_openSquare u.2 1
    show flowPos u.1 = _
    unfold flowPos
    rw [if_pos h0, if_pos ⟨h0.1, h0.2, h1.2⟩]
    rfl
  continuous_equiv := continuous_toFlow
  continuous_equiv_symm := continuous_ofFlow

end HT.Witnesses.AlgebraicTopology.ConfigurationSpaceIntegral.MorseChain
