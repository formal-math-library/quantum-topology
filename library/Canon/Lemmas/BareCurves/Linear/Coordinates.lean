/-
Half-plane coordinates on a Riemann surface with boundary.
-/
import Canon.Lemmas.BareCurves.Linear.Dbar
import Canon.Lemmas.BareCurves.Linear.Turn
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.Pontryagin.Cutoff

/-!
# Half-plane coordinates

The charts of a Riemann surface with boundary are read in the half-plane `0 ≤ s` of the plane with
the coordinate `s + i t`.  There the operator `w ↦ dw + i dw ∘ i` is `∂ₛ + i ∂ₜ`.

## Main definitions

* `BareCurves.coord`, `BareCurves.param`: the coordinates of the chart at a point, and the inverse.
* `BareCurves.inward`: the vector field `∂ₛ`.

## Main results

* `BareCurves.dbar_inward`: the operator in coordinates.
-/

open Filter Set SkeinCount Topology
open scoped Manifold ContDiff

noncomputable section

namespace BareCurves

/-- The closed half-plane `0 ≤ s`. -/
def halfPlane : Set (ℝ × ℝ) := {q | 0 ≤ q.1}

/-- The points inside are dense near a point of the half-plane. -/
theorem mem_closure_interior {q : ℝ × ℝ} (hq : q ∈ halfPlane) {U : Set (ℝ × ℝ)}
    (hU : U ∈ 𝓝 q) : q ∈ closure ({r | 0 < r.1} ∩ interior U) := by
  have h1 : closure {r : ℝ × ℝ | 0 < r.1} = halfPlane := by
    have h := (isOpenMap_fst (X := ℝ) (Y := ℝ)).preimage_closure_eq_closure_preimage
      continuous_fst (Ioi 0)
    rw [closure_Ioi] at h
    exact h.symm
  rw [inter_comm]
  exact isOpen_interior.inter_closure ⟨mem_interior_iff_mem_nhds.2 hU, by rwa [h1]⟩

/-- The coordinates `(s, t)` of a vector. -/
def planeCoord : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => (v 0, -v 1)
      invFun := fun q => !₂[q.1, -q.2]
      map_add' := fun v w => by simp [add_comm]
      map_smul' := fun c v => by simp
      left_inv := fun v => by ext i; fin_cases i <;> simp
      right_inv := fun q => by simp }

theorem planeCoord_symm_apply (q : ℝ × ℝ) : planeCoord.symm q = !₂[q.1, -q.2] := rfl

theorem planeCoord_symm_one : planeCoord.symm (1, 0) = EuclideanSpace.single 0 (1 : ℝ) := by
  ext k
  fin_cases k <;> simp [planeCoord_symm_apply]

theorem planeCoord_symm_I :
    planeCoord.symm (0, 1) = turn (EuclideanSpace.single 0 (1 : ℝ)) := by
  ext k
  fin_cases k <;> simp [planeCoord_symm_apply, turn]

theorem range_eq : range (𝓡∂ 2) = planeCoord ⁻¹' halfPlane := by
  rw [range_modelWithCornersEuclideanHalfSpace]
  rfl

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The coordinates of the point `p` in the chart at `x`. -/
def coord (x p : S) : ℝ × ℝ := planeCoord (extChartAt (𝓡∂ 2) x p)

/-- The point with the coordinates `q` in the chart at `x`. -/
def param (x : S) (q : ℝ × ℝ) : S := (extChartAt (𝓡∂ 2) x).symm (planeCoord.symm q)

/-- The coordinates of the points of the chart at `x`. -/
def region (x : S) : Set (ℝ × ℝ) := planeCoord.symm ⁻¹' (extChartAt (𝓡∂ 2) x).target

variable {x p : S} {q : ℝ × ℝ}

theorem param_coord (hp : p ∈ (extChartAt (𝓡∂ 2) x).source) : param x (coord x p) = p := by
  rw [param, coord, ContinuousLinearEquiv.symm_apply_apply, (extChartAt (𝓡∂ 2) x).left_inv hp]

theorem coord_param (hq : q ∈ region x) : coord x (param x q) = q := by
  rw [param, coord, (extChartAt (𝓡∂ 2) x).right_inv hq, ContinuousLinearEquiv.apply_symm_apply]

theorem param_mem (hq : q ∈ region x) : param x q ∈ (extChartAt (𝓡∂ 2) x).source :=
  (extChartAt (𝓡∂ 2) x).map_target hq

theorem coord_mem (hp : p ∈ (extChartAt (𝓡∂ 2) x).source) : coord x p ∈ region x := by
  rw [region, mem_preimage, coord, ContinuousLinearEquiv.symm_apply_apply]
  exact (extChartAt (𝓡∂ 2) x).map_source hp

theorem region_subset (x : S) : region x ⊆ halfPlane := fun q hq => by
  have h := extChartAt_target_subset_range x hq
  rwa [range_eq, mem_preimage, ContinuousLinearEquiv.apply_symm_apply] at h

theorem coord_mem_halfPlane (x p : S) : coord x p ∈ halfPlane :=
  (chartAt (EuclideanHalfSpace 2) x p).2

theorem tendsto_planeCoord_symm (q : ℝ × ℝ) :
    Tendsto planeCoord.symm (𝓝[halfPlane] q) (𝓝[range (𝓡∂ 2)] (planeCoord.symm q)) :=
  tendsto_nhdsWithin_iff.2 ⟨planeCoord.symm.continuous.continuousWithinAt.tendsto, by
    filter_upwards [self_mem_nhdsWithin] with r hr
    rwa [range_eq, mem_preimage, ContinuousLinearEquiv.apply_symm_apply]⟩

theorem region_mem_nhdsWithin (hq : q ∈ region x) : region x ∈ 𝓝[halfPlane] q :=
  tendsto_planeCoord_symm q (extChartAt_target_mem_nhdsWithin_of_mem hq)

theorem continuousOn_param (x : S) : ContinuousOn (param x) (region x) :=
  (continuousOn_extChartAt_symm x).comp planeCoord.symm.continuous.continuousOn fun _ h => h

theorem continuousOn_coord (x : S) : ContinuousOn (coord x) (extChartAt (𝓡∂ 2) x).source :=
  planeCoord.continuous.comp_continuousOn (continuousOn_extChartAt x)

theorem indicator_eq_zero {F : Type*} [Zero F] {w : S → F} {K : Set S} (hw0 : ∀ p ∉ K, w p = 0)
    {r : ℝ × ℝ} (hr : r ∉ coord x '' K) : (region x).indicator (w ∘ param x) r = 0 := by
  by_cases hr' : r ∈ region x
  · rw [indicator_of_mem hr']
    exact hw0 _ fun h' => hr ⟨_, h', coord_param hr'⟩
  · exact indicator_of_notMem hr' _

theorem isCompact_image_coord {K : Set S} (hK : IsCompact K)
    (hKx : K ⊆ (extChartAt (𝓡∂ 2) x).source) : IsCompact (coord x '' K) :=
  hK.image_of_continuousOn ((continuousOn_coord x).mono hKx)

variable [BorderedRiemannSurface S] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The vector field `∂ₛ` of the chart at `x`. -/
def inward (x p : S) : EuclideanSpace ℝ (Fin 2) :=
  tangentCoordChange (𝓡∂ 2) x p p (EuclideanSpace.single 0 (1 : ℝ))

theorem preimage_range : planeCoord.symm ⁻¹' range (𝓡∂ 2) = halfPlane := by
  rw [range_eq]
  exact Set.ext fun r => by simp

/-- The derivative of a map in coordinates. -/
theorem hasFDerivWithinAt_comp_param {w : S → F} (hq : q ∈ region x)
    (hw : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, F) w (param x q)) :
    HasFDerivWithinAt (w ∘ param x) ((curveDeriv (E := F) w (param x q)).comp
      ((tangentCoordChange (𝓡∂ 2) x (param x q) (param x q)).comp
        (planeCoord.symm : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)))) halfPlane q := by
  have h1 := mdifferentiableWithinAt_extChartAt_symm (I := 𝓡∂ 2) hq
  have hw' : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, F) w
    ((extChartAt (𝓡∂ 2) x).symm (planeCoord.symm q)) := hw
  have h2 := (hw'.comp_mdifferentiableWithinAt _ h1).hasMFDerivWithinAt
  rw [mfderiv_comp_mfderivWithin _ hw' h1 ((𝓡∂ 2).uniqueMDiffOn _
    (extChartAt_target_subset_range x hq))] at h2
  have h3 := Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡∂ 2) (x₀ := x)
    (x := param x q) (by rw [← extChartAt_source (𝓡∂ 2)]; exact param_mem hq)
  rw [param, (extChartAt (𝓡∂ 2) x).right_inv hq] at h3
  rw [h3] at h2
  have h4 := planeCoord.symm.comp_right_hasFDerivWithinAt_iff.2 h2.hasFDerivWithinAt
  rw [preimage_range] at h4
  exact h4

theorem uniqueDiffOn_halfPlane : UniqueDiffOn ℝ halfPlane := by
  rw [← preimage_range]
  exact planeCoord.symm.uniqueDiffOn_preimage_iff.2 (𝓡∂ 2).uniqueDiffOn

theorem fderivWithin_comp_param {w : S → F} (hq : q ∈ region x)
    (hw : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, F) w (param x q)) (r : ℝ × ℝ) :
    fderivWithin ℝ (w ∘ param x) halfPlane q r = curveDeriv (E := F) w (param x q)
      (tangentCoordChange (𝓡∂ 2) x (param x q) (param x q) (planeCoord.symm r)) := by
  rw [(hasFDerivWithinAt_comp_param hq hw).fderivWithin (uniqueDiffOn_halfPlane q
    (region_subset x hq))]
  rfl

/-- **The operator in coordinates.** -/
theorem dbar_inward {n : ℕ} {w : S → Fin n → ℂ} (hq : q ∈ region x)
    (hw : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) w (param x q)) :
    dbar w (param x q) (inward x (param x q)) = fderivWithin ℝ (w ∘ param x) halfPlane q (1, 0) +
      Complex.I • fderivWithin ℝ (w ∘ param x) halfPlane q (0, 1) := by
  rw [fderivWithin_comp_param hq hw, fderivWithin_comp_param hq hw, planeCoord_symm_one,
    planeCoord_symm_I, tangentCoordChange_turn (param_mem hq) (mem_extChartAt_source _)]
  rfl

/-- The vector field `∂ₛ` is smooth on the chart. -/
theorem contMDiffAt_inward (hp : p ∈ (extChartAt (𝓡∂ 2) x).source) :
    ContMDiffAt (𝓡∂ 2) (𝓡∂ 2).tangent ∞
      (fun r => (⟨r, inward x r⟩ : TangentBundle (𝓡∂ 2) S)) p := by
  refine (Bundle.contMDiffAt_section (IB := 𝓡∂ 2) (F := EuclideanSpace ℝ (Fin 2))
    (E := fun r : S => TangentSpace (𝓡∂ 2) r) (s := fun r => inward x r) p).2 ?_
  refine ((Manifold.contMDiffAt_tangentCoordChange hp (mem_extChartAt_source p)).clm_apply
    (contMDiffAt_const (c := EuclideanSpace.single 0 (1 : ℝ)))).congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓡∂ 2) p, extChartAt_source_mem_nhds' hp]
    with r h1 h2
  exact tangentCoordChange_comp ⟨⟨h2, mem_extChartAt_source r⟩, h1⟩

/-- A tangent vector is a combination of `∂ₛ` and `i ∂ₛ`. -/
theorem eq_inward (hp : p ∈ (extChartAt (𝓡∂ 2) x).source) (v : EuclideanSpace ℝ (Fin 2)) :
    v = tangentCoordChange (𝓡∂ 2) p x p v 0 • inward x p +
      (-tangentCoordChange (𝓡∂ 2) p x p v 1) • turn (inward x p) := by
  have h := tangentCoordChange_comp (I := 𝓡∂ 2) (w := p) (x := x) (y := p) (z := p) (v := v)
    ⟨⟨mem_extChartAt_source p, hp⟩, mem_extChartAt_source p⟩
  rw [tangentCoordChange_self (mem_extChartAt_source p)] at h
  set u := tangentCoordChange (𝓡∂ 2) p x p v
  rw [inward, ← tangentCoordChange_turn hp (mem_extChartAt_source p), ← map_smul, ← map_smul,
    ← map_add]
  refine h.symm.trans (congrArg _ ?_)
  ext k
  fin_cases k <;> simp [turn]

/-- An antilinear form is determined by its values on `∂ₛ`. -/
theorem eq_of_apply_inward {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V]
    [TopologicalSpace V] (hp : p ∈ (extChartAt (𝓡∂ 2) x).source)
    {f g : EuclideanSpace ℝ (Fin 2) →L[ℝ] V} (hf : ∀ v, f (turn v) = -Complex.I • f v)
    (hg : ∀ v, g (turn v) = -Complex.I • g v) (h : f (inward x p) = g (inward x p)) : f = g := by
  ext v
  rw [eq_inward hp v]
  simp only [map_add, map_smul, hf, hg, h]

/-- A smooth map is smooth in coordinates. -/
theorem contDiffOn_comp_param {w : S → F} (hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ, F) ∞ w) (x : S) :
    ContDiffOn ℝ ∞ (w ∘ param x) (region x) := by
  have h := (hw.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := 𝓡∂ 2) x)).contDiffOn
  exact h.comp planeCoord.symm.contDiff.contDiffOn fun q hq => hq

/-- A smooth function of the coordinates is smooth. -/
theorem contMDiffAt_comp_coord {U : ℝ × ℝ → F} (hU : ContDiffWithinAt ℝ ∞ U halfPlane (coord x p))
    (hp : p ∈ (extChartAt (𝓡∂ 2) x).source) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, F) ∞ (U ∘ coord x) p := by
  rw [extChartAt_source] at hp
  have h1 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ (coord x) p :=
    planeCoord.contDiff.contMDiff.contMDiffAt.comp p (contMDiffAt_extChartAt' hp)
  exact (hU.contMDiffWithinAt.comp p h1.contMDiffWithinAt fun r _ => coord_mem_halfPlane x r
    ).contMDiffAt univ_mem

theorem param_mem_boundary_iff (hq : q ∈ region x) :
    param x q ∈ (𝓡∂ 2).boundary S ↔ q.1 = 0 := by
  have hs := param_mem hq
  rw [extChartAt_source] at hs
  have hq' := region_subset x hq
  have h := (𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas _ x) hs
  have he : (chartAt (EuclideanHalfSpace 2) x).extend (𝓡∂ 2) (param x q) = planeCoord.symm q :=
    (extChartAt (𝓡∂ 2) x).right_inv hq
  rw [he] at h
  rw [← not_iff_not]
  refine Iff.trans ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).symm (h.trans ⟨fun hi => ?_,
    fun h0 => ?_⟩)
  · have hi' := interior_mono (extChartAt_target_subset_range (I := 𝓡∂ 2) x) hi
    rw [interior_range_modelWithCornersEuclideanHalfSpace] at hi'
    exact ne_of_gt (show 0 < q.1 from hi')
  · rw [mem_interior_iff_mem_nhds]
    have hn : halfPlane ∈ 𝓝 q := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
        (lt_of_le_of_ne hq' (Ne.symm h0))] with r hr using le_of_lt hr
    have hr := region_mem_nhdsWithin hq
    rw [nhdsWithin_eq_nhds.2 hn] at hr
    have := planeCoord.continuous.continuousAt (x := planeCoord.symm q)
    rw [ContinuousAt, ContinuousLinearEquiv.apply_symm_apply] at this
    filter_upwards [this hr] with v hv
    simpa [region] using hv

/-- A smooth map with support in a chart, in coordinates. -/
theorem contDiffOn_indicator {w : S → F} (hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ, F) ∞ w) {K : Set S}
    (hK : IsCompact K) (hKx : K ⊆ (extChartAt (𝓡∂ 2) x).source) (hw0 : ∀ p ∉ K, w p = 0) :
    ContDiffOn ℝ ∞ ((region x).indicator (w ∘ param x)) halfPlane := fun q hq => by
  by_cases h : q ∈ region x
  · refine ((contDiffOn_comp_param hw x q h).mono_of_mem_nhdsWithin
      (region_mem_nhdsWithin h)).congr_of_eventuallyEq ?_ (indicator_of_mem h _)
    filter_upwards [region_mem_nhdsWithin h] with r hr using indicator_of_mem hr _
  · have hq' : q ∉ coord x '' K := fun h' => by
      obtain ⟨p, hp, rfl⟩ := h'
      exact h (coord_mem (hKx hp))
    refine contDiffWithinAt_const (c := 0) |>.congr_of_eventuallyEq ?_ (indicator_eq_zero hw0 hq')
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((isCompact_image_coord hK hKx).isClosed.isOpen_compl.mem_nhds hq')] with r hr
    exact indicator_eq_zero hw0 hr

/-- A smooth map with support in a chart and away from the boundary, in coordinates. -/
theorem contDiff_indicator {w : S → F} (hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ, F) ∞ w) {K : Set S}
    (hK : IsCompact K) (hKx : K ⊆ (extChartAt (𝓡∂ 2) x).source) (hw0 : ∀ p ∉ K, w p = 0)
    (hKb : Disjoint K ((𝓡∂ 2).boundary S)) :
    ContDiff ℝ ∞ ((region x).indicator (w ∘ param x)) ∧
      tsupport ((region x).indicator (w ∘ param x)) ⊆ coord x '' K ∧
        coord x '' K ⊆ {q | 0 < q.1} := by
  have hc := (isCompact_image_coord hK hKx).isClosed
  have hpos : coord x '' K ⊆ {q | 0 < q.1} := by
    rintro _ ⟨p, hp, rfl⟩
    refine lt_of_le_of_ne (show 0 ≤ (coord x p).1 from coord_mem_halfPlane x p) fun h0 => ?_
    have h := (param_mem_boundary_iff (coord_mem (hKx hp))).2 h0.symm
    rw [param_coord (hKx hp)] at h
    exact disjoint_left.1 hKb hp h
  refine ⟨contDiff_iff_contDiffAt.2 fun q => ?_, closure_minimal (fun r hr => ?_) hc, hpos⟩
  · by_cases h : q ∈ coord x '' K
    · refine (contDiffOn_indicator hw hK hKx hw0 q
        (show 0 ≤ q.1 from le_of_lt (hpos h))).contDiffAt ?_
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds (hpos h)] with r hr
        using le_of_lt hr
    · refine contDiffAt_const (c := 0) |>.congr_of_eventuallyEq ?_
      filter_upwards [hc.isOpen_compl.mem_nhds h] with r hr using indicator_eq_zero hw0 hr
  · by_contra h
    exact hr (indicator_eq_zero hw0 h)

end BareCurves

end
