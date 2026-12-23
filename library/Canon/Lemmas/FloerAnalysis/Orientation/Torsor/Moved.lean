/-
A representative moved inside one flat chart.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeBasic
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.FlatCharts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Moving a representative in a chart

Where the map of a representative is changed inside one chart its frame is carried along by the
derivative of the chart.  In a chart in which the two subsets are linear this keeps the conditions
on the edges.

## Main definitions

* `FloerAnalysis.Orientation.chartMove χ z z'`: the tangent space at `z` carried to that at `z'`.
* `FloerAnalysis.Orientation.moved r χ v`: the representative with the map `v`.

## Main results

* `FloerAnalysis.Orientation.tangentVectors_eq_of_isFlatIn`: tangent spaces in a flat chart.
* `FloerAnalysis.Orientation.continuousOn_moved`: moved families are continuous.
* `FloerAnalysis.Orientation.isOver_moved`: moved representatives lie over classes.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The derivative of the inverse of a chart, on the model space. -/
def invDeriv (χ : OpenPartialHomeomorph X (Fin d → ℂ)) (w : Fin d → ℂ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) χ.symm w

/-- The derivative of a chart, on the model space. -/
def fwdDeriv (χ : OpenPartialHomeomorph X (Fin d → ℂ)) (z : X) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) χ z

/-- The derivative of the chart at `z` followed by that of its inverse at the image of `z'`. -/
def chartMove (χ : OpenPartialHomeomorph X (Fin d → ℂ)) (z z' : X) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (invDeriv χ (χ z')).comp (fwdDeriv χ z)

open Classical in
/-- The representative `r` with the map `v`, the frame carried along where the map is changed
inside the chart. -/
def moved (r : StripRep d X) (χ : OpenPartialHomeomorph X (Fin d → ℂ)) (v : ℝ × ℝ → X) :
    StripRep d X :=
  (v, fun q => if r.map q ∈ χ.source ∧ v q ∈ χ.source then
      (chartMove χ (r.map q) (v q)).comp (r.frame q) else r.frame q,
    fun q => if r.map q ∈ χ.source ∧ v q ∈ χ.source then
      (r.coframe q).comp (chartMove χ (v q) (r.map q)) else r.coframe q,
    r.potential)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {χ : OpenPartialHomeomorph X (Fin d → ℂ)}
  (hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) ∞ X)

include hχ

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A chart of the maximal atlas is differentiable both ways. -/
theorem mdifferentiable_chart : χ.MDifferentiable 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) :=
  ⟨(contMDiffOn_of_mem_maximalAtlas hχ).mdifferentiableOn (by simp),
    (contMDiffOn_symm_of_mem_maximalAtlas hχ).mdifferentiableOn (by simp)⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Moving to the same point changes nothing. -/
theorem chartMove_self {z : X} (hz : z ∈ χ.source) :
    chartMove χ z z = ContinuousLinearMap.id ℝ _ :=
  (mdifferentiable_chart hχ).symm_comp_deriv hz

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Moves compose. -/
theorem chartMove_comp (z : X) {z' : X} (z'' : X) (hz' : z' ∈ χ.source) :
    (chartMove χ z' z'').comp (chartMove χ z z') = chartMove χ z z'' := by
  have h := (mdifferentiable_chart hχ).comp_symm_deriv (χ.map_source hz')
  rw [χ.left_inv hz'] at h
  refine ContinuousLinearMap.ext fun v => ?_
  exact congrArg (invDeriv χ (χ z''))
    (ContinuousLinearMap.ext_iff.1 h _)

/-- Along a smooth field of tangent vectors in the chart the moves are smooth. -/
theorem contMDiffOn_chartMove {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {D : Set P}
    {g : P → TangentBundle 𝓘(ℝ, Fin d → ℂ) X} {v : P → X}
    (hg : ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, Fin d → ℂ).tangent ∞ g D)
    (hv : ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, Fin d → ℂ) ∞ v D) (hgs : ∀ a ∈ D, (g a).1 ∈ χ.source)
    (hvs : ∀ a ∈ D, v a ∈ χ.source) :
    ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a => (⟨v a, chartMove χ (g a).1 (v a) (g a).2⟩ :
        TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) D := by
  have h1 := ((contMDiffOn_of_mem_maximalAtlas hχ).contMDiffOn_tangentMapWithin (m := ∞) le_rfl
    χ.open_source.uniqueMDiffOn).comp hg fun a ha => hgs a ha
  have h2 := (contMDiff_snd_tangentBundle_modelSpace (Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)).comp_contMDiffOn
    h1
  have h3 := (contMDiffOn_of_mem_maximalAtlas hχ).comp hv fun a ha => hvs a ha
  have h4 : ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a => (⟨χ (v a), (tangentMapWithin 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) χ χ.source (g a)).2⟩ :
        TangentBundle 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ))) D := by
    have h32 := h3.prodMk h2
    rw [chartedSpaceSelf_prod] at h32
    exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, Fin d → ℂ))).comp_contMDiffOn
      h32
  refine (((contMDiffOn_symm_of_mem_maximalAtlas hχ).contMDiffOn_tangentMapWithin (m := ∞) le_rfl
    χ.open_target.uniqueMDiffOn).comp h4 fun a ha => χ.map_source (hvs a ha)).congr fun a ha => ?_
  refine Bundle.TotalSpace.ext (χ.left_inv (hvs a ha)).symm (heq_of_eq ?_)
  show chartMove χ (g a).1 (v a) (g a).2 =
    mfderivWithin 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) χ.symm χ.target (χ (v a))
      (mfderivWithin 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) χ χ.source (g a).1 (g a).2)
  rw [mfderivWithin_of_mem_nhds (χ.open_source.mem_nhds (hgs a ha)),
    mfderivWithin_of_mem_nhds (χ.open_target.mem_nhds (χ.map_source (hvs a ha)))]
  rfl

/-- Along a continuous field of tangent vectors in the chart the moves are continuous. -/
theorem continuousOn_chartMove {P : Type*} [TopologicalSpace P] {D : Set P}
    {g : P → TangentBundle 𝓘(ℝ, Fin d → ℂ) X} {v : P → X}
    (hg : ContinuousOn g D) (hv : ContinuousOn v D) (hgs : ∀ a ∈ D, (g a).1 ∈ χ.source)
    (hvs : ∀ a ∈ D, v a ∈ χ.source) :
    ContinuousOn (fun a => (⟨v a, chartMove χ (g a).1 (v a) (g a).2⟩ :
        TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) D := by
  have h1 := ((contMDiffOn_of_mem_maximalAtlas hχ).contMDiffOn_tangentMapWithin (m := ∞) le_rfl
    χ.open_source.uniqueMDiffOn).continuousOn.comp hg fun a ha => hgs a ha
  have h2 := (contMDiff_snd_tangentBundle_modelSpace (Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
    (n := ∞)).continuous.comp_continuousOn h1
  have h3 := (contMDiffOn_of_mem_maximalAtlas hχ).continuousOn.comp hv fun a ha => hvs a ha
  have h4 : ContinuousOn
      (fun a => (⟨χ (v a), (tangentMapWithin 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) χ χ.source (g a)).2⟩ :
        TangentBundle 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ))) D :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin d → ℂ)).symm.continuous.comp_continuousOn
      (h3.prodMk h2)
  refine (((contMDiffOn_symm_of_mem_maximalAtlas hχ).contMDiffOn_tangentMapWithin (m := ∞) le_rfl
    χ.open_target.uniqueMDiffOn).continuousOn.comp h4
      fun a ha => χ.map_source (hvs a ha)).congr fun a ha => ?_
  refine Bundle.TotalSpace.ext (χ.left_inv (hvs a ha)).symm (heq_of_eq ?_)
  show chartMove χ (g a).1 (v a) (g a).2 =
    mfderivWithin 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) χ.symm χ.target (χ (v a))
      (mfderivWithin 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) χ χ.source (g a).1 (g a).2)
  rw [mfderivWithin_of_mem_nhds (χ.open_source.mem_nhds (hgs a ha)),
    mfderivWithin_of_mem_nhds (χ.open_target.mem_nhds (χ.map_source (hvs a ha)))]
  rfl

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **Tangent spaces in a flat chart.** They are the linear subspace, carried by the inverse of the
chart. -/
theorem tangentVectors_eq_of_isFlatIn {T : Set X} {L : Submodule ℝ (Fin d → ℂ)}
    (hL : ∀ z ∈ χ.source, z ∈ T ↔ χ z ∈ L) {z : X} (hz : z ∈ χ.source) (hzT : z ∈ T) :
    tangentVectors T z = invDeriv χ (χ z) '' (L : Set (Fin d → ℂ)) := by
  have hzL : χ z ∈ L := (hL z hz).1 hzT
  apply Subset.antisymm
  · rintro w ⟨c, hc, hcT, hc0, rfl⟩
    have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) c 0 :=
      (hc.mdifferentiable (by simp)) 0
    set w₀ : Fin d → ℂ := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) c 0 (1 : ℝ)
    set u : Fin d → ℂ := (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) χ z :
      (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) w₀
    have hinv : invDeriv χ (χ z) u = w₀ :=
      ContinuousLinearMap.ext_iff.1 (chartMove_self hχ hz) w₀
    refine ⟨u, ?_, hinv⟩
    have hd : HasDerivAt (χ ∘ c) u 0 := by
      have h1 : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) χ (c 0) :=
        (mdifferentiable_chart hχ).mdifferentiableAt (hc0 ▸ hz)
      have h2 := h1.comp (0 : ℝ) hcd
      have h3 : DifferentiableAt ℝ (χ ∘ c) 0 := mdifferentiableAt_iff_differentiableAt.1 h2
      have h4 : deriv (χ ∘ c) 0 = u := by
        rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv, mfderiv_comp (0 : ℝ) h1 hcd]
        subst hc0
        rfl
      exact h4 ▸ h3.hasDerivAt
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), χ (c t) ∈ L := by
      filter_upwards [hc.continuous.continuousAt.preimage_mem_nhds
        (χ.open_source.mem_nhds (hc0 ▸ hz))] with t ht
      exact (hL _ ht).1 (hcT (mem_range_self t))
    by_contra hu
    obtain ⟨f, hfu, hfL⟩ := L.exists_le_ker_of_notMem hu
    set F : (Fin d → ℂ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap f
    have h5 : HasDerivAt (fun t => F (χ (c t))) (F u) 0 := F.hasFDerivAt.comp_hasDerivAt 0 hd
    have h6 : HasDerivAt (fun t => F (χ (c t))) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        (hev.mono fun t ht => hfL ht)
    exact hfu (h5.unique h6)
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 χ.open_target _ (χ.map_source hz)
    set ε : ℝ := r / (‖u‖ + 1) with hε
    have hε0 : 0 < ε := div_pos hr (by positivity)
    set ρ : ℝ → ℝ := fun t => ε * Real.sin (ε⁻¹ * t) with hρ
    have hρs : ContDiff ℝ ∞ ρ :=
      contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
    have hρd : HasDerivAt ρ 1 0 := by
      have h := (((hasDerivAt_id (0 : ℝ)).const_mul ε⁻¹).sin).const_mul ε
      simpa [hρ, hε0.ne'] using h
    have hmem : ∀ t, χ z + ρ t • u ∈ χ.target := fun t => hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      have h1 : ‖ρ t‖ ≤ ε := by
        simpa [hρ, abs_mul, abs_of_pos hε0] using
          mul_le_of_le_one_right hε0.le (Real.abs_sin_le_one (ε⁻¹ * t))
      calc ‖ρ t‖ * ‖u‖ ≤ ε * ‖u‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ < ε * (‖u‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hε0
        _ = r := by rw [hε]; field_simp)
    have hline : ContDiff ℝ ∞ fun t => χ z + ρ t • u :=
      contDiff_const.add (hρs.smul contDiff_const)
    have hcs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ fun t => χ.symm (χ z + ρ t • u) :=
      (contMDiffOn_symm_of_mem_maximalAtlas hχ).comp_contMDiff hline.contMDiff hmem
    refine ⟨_, hcs, ?_, by simp [hρ, χ.left_inv hz], ?_⟩
    · rintro _ ⟨t, rfl⟩
      refine (hL _ (χ.map_target (hmem t))).2 ?_
      rw [χ.right_inv (hmem t)]
      exact L.add_mem hzL (L.smul_mem _ hu)
    · have hd : HasDerivAt (fun t => χ z + ρ t • u) u 0 := by
        simpa using (hρd.smul_const u).const_add (χ z)
      have h0 : χ z + ρ 0 • u = χ z := by simp [hρ]
      have h1 : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) χ.symm
          (χ z + ρ 0 • u) := (mdifferentiable_chart hχ).mdifferentiableAt_symm (hmem 0)
      show (show Fin d → ℂ from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ)
        (χ.symm ∘ fun t => χ z + ρ t • u) 0 (1 : ℝ)) = _
      rw [mfderiv_comp (0 : ℝ) h1 hd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, h0]
      have hu : fderiv ℝ (fun t => χ z + ρ t • u) 0 1 = u := by
        rw [fderiv_apply_one_eq_deriv, hd.deriv]
      exact congrArg (invDeriv χ (χ z)) hu

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A move carries the tangent space of a flat subset to its tangent space. -/
theorem image_chartMove_tangentVectors {T : Set X} (hT : IsFlatIn T χ) {z z' : X}
    (hz : z ∈ χ.source) (hz' : z' ∈ χ.source) (hzT : z ∈ T) (hz'T : z' ∈ T) :
    chartMove χ z z' '' tangentVectors T z = tangentVectors T z' := by
  obtain h | ⟨L, hL⟩ := hT
  · exact absurd hz (disjoint_left.1 h hzT)
  rw [tangentVectors_eq_of_isFlatIn hχ hL hz hzT, tangentVectors_eq_of_isFlatIn hχ hL hz' hz'T,
    image_image]
  refine image_congr fun w _ => ?_
  have h := (mdifferentiable_chart hχ).comp_symm_deriv (χ.map_source hz)
  rw [χ.left_inv hz] at h
  exact congrArg (invDeriv χ (χ z')) (ContinuousLinearMap.ext_iff.1 h w)

variable {Tα Tβ : Set X} {x y x' y' : X} {φ : WhitneyClass Tα Tβ x y}
  {ψ : WhitneyClass Tα Tβ x' y'} {r : StripRep d X} {v : ℝ × ℝ → X}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] hχ in
/-- The moved frame in the chart. -/
theorem moved_frame {q : ℝ × ℝ} (hr : r.map q ∈ χ.source) (hv : v q ∈ χ.source) :
    (moved r χ v).frame q = (chartMove χ (r.map q) (v q)).comp (r.frame q) :=
  if_pos ⟨hr, hv⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Where the map is not changed the frame is not. -/
theorem moved_frame_of_eq {q : ℝ × ℝ} (h : v q = r.map q) :
    (moved r χ v).frame q = r.frame q ∧ (moved r χ v).coframe q = r.coframe q := by
  classical
  simp only [moved, StripRep.frame, StripRep.coframe]
  split_ifs with hq
  · rw [h, chartMove_self hχ hq.1, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
    exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The moved coframe is the inverse of the moved frame. -/
theorem moved_inverse {q : ℝ × ℝ}
    (hq : (r.frame q).comp (r.coframe q) = ContinuousLinearMap.id ℝ _ ∧
      (r.coframe q).comp (r.frame q) = ContinuousLinearMap.id ℝ _) :
    ((moved r χ v).frame q).comp ((moved r χ v).coframe q) = ContinuousLinearMap.id ℝ _ ∧
      ((moved r χ v).coframe q).comp ((moved r χ v).frame q) = ContinuousLinearMap.id ℝ _ := by
  classical
  show ((if _ then _ else _ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp
    (if _ then _ else _)) = _ ∧ ((if _ then _ else _ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp
    (if _ then _ else _)) = _
  split_ifs with h
  · constructor
    · rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc _ (r.coframe q),
        hq.1, ContinuousLinearMap.id_comp, chartMove_comp hχ _ _ h.1, chartMove_self hχ h.2]
    · rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (chartMove χ _ _),
        chartMove_comp hχ _ _ h.2, chartMove_self hχ h.1, ContinuousLinearMap.id_comp, hq.2]
  · exact hq

/-- **Moved families are continuous.** -/
theorem continuousOn_moved (hr : r.IsOver φ) {v : ℝ → ℝ × ℝ → X}
    (hv : ContinuousOn (fun a : ℝ × ℝ × ℝ => v a.1 a.2) (Icc 0 1 ×ˢ strip))
    (hloc : ∀ a ∈ Icc (0 : ℝ) 1 ×ˢ strip, (r.map a.2 ∈ χ.source ∧ v a.1 a.2 ∈ χ.source) ∨
      ∀ᶠ a' in 𝓝[Icc 0 1 ×ˢ strip] a, v a'.1 a'.2 = r.map a'.2) :
    ContinuousOn (fun a : ℝ × (ℝ × ℝ) × (Fin d → ℂ) =>
      (⟨(moved r χ (v a.1)).map a.2.1, (moved r χ (v a.1)).frame a.2.1 a.2.2⟩ :
        TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) (Icc 0 1 ×ˢ (strip ×ˢ univ)) := by
  intro a ha
  have hπ : Tendsto (fun a' : ℝ × (ℝ × ℝ) × (Fin d → ℂ) => (a'.1, a'.2.1))
      (𝓝[Icc 0 1 ×ˢ (strip ×ˢ univ)] a) (𝓝[Icc 0 1 ×ˢ strip] (a.1, a.2.1)) :=
    ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousWithinAt
      ).tendsto_nhdsWithin fun a' ha' => ⟨ha'.1, ha'.2.1⟩
  have hg : ContinuousOn (fun a' : ℝ × (ℝ × ℝ) × (Fin d → ℂ) =>
      (⟨r.map a'.2.1, r.frame a'.2.1 a'.2.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X))
      (Icc 0 1 ×ˢ (strip ×ˢ univ)) :=
    hr.2.2.1.continuousOn.comp continuous_snd.continuousOn fun a' ha' => ha'.2
  rcases hloc (a.1, a.2.1) ⟨ha.1, ha.2.1⟩ with hin | hev
  · have hm : ContinuousOn (fun a' : ℝ × ℝ × ℝ => r.map a'.2) (Icc 0 1 ×ˢ strip) :=
      (continuousOn_map hr).comp continuous_snd.continuousOn fun a' ha' => ha'.2
    have hev : ∀ᶠ a' in 𝓝[Icc 0 1 ×ˢ strip] (a.1, a.2.1),
        r.map a'.2 ∈ χ.source ∧ v a'.1 a'.2 ∈ χ.source :=
      ((hm _ ⟨ha.1, ha.2.1⟩).eventually_mem (χ.open_source.mem_nhds hin.1)).and
        ((hv _ ⟨ha.1, ha.2.1⟩).eventually_mem (χ.open_source.mem_nhds hin.2))
    obtain ⟨U, hU, haU, hUs⟩ := mem_nhdsWithin.1 hev
    have hD := continuousOn_chartMove hχ (g := fun a' : ℝ × (ℝ × ℝ) × (Fin d → ℂ) =>
        (⟨r.map a'.2.1, r.frame a'.2.1 a'.2.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X))
      (v := fun a' => v a'.1 a'.2.1)
      (D := (Icc 0 1 ×ˢ (strip ×ˢ univ)) ∩ (fun a' => (a'.1, a'.2.1)) ⁻¹' U)
      (hg.mono inter_subset_left)
      ((hv.comp (f := fun a' : ℝ × (ℝ × ℝ) × (Fin d → ℂ) => (a'.1, a'.2.1))
        (by fun_prop) fun a' ha' => ⟨ha'.1.1, ha'.1.2.1⟩))
      (fun a' ha' => (hUs ⟨ha'.2, ha'.1.1, ha'.1.2.1⟩).1)
      fun a' ha' => (hUs ⟨ha'.2, ha'.1.1, ha'.1.2.1⟩).2
    refine ((hD a ⟨ha, haU⟩).congr (fun a' ha' => ?_) ?_).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (hπ.eventually
        (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds haU))))
    · rw [moved_frame (hUs ⟨ha'.2, ha'.1.1, ha'.1.2.1⟩).1 (hUs ⟨ha'.2, ha'.1.1, ha'.1.2.1⟩).2]
      rfl
    · rw [moved_frame (hUs ⟨haU, ha.1, ha.2.1⟩).1 (hUs ⟨haU, ha.1, ha.2.1⟩).2]
      rfl
  · refine (hg a ha).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hπ.eventually hev] with a' ha'
      rw [(moved_frame_of_eq hχ ha').1]
      exact Bundle.TotalSpace.ext ha' HEq.rfl
    · have h := hev.self_of_nhdsWithin ⟨ha.1, ha.2.1⟩
      rw [(moved_frame_of_eq hχ h).1]
      exact Bundle.TotalSpace.ext h HEq.rfl

/-- The moved frame is smooth. -/
theorem contMDiffOn_moved (hr : r.IsOver φ)
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ v strip)
    (hloc : ∀ q ∈ strip, (r.map q ∈ χ.source ∧ v q ∈ χ.source) ∨
      ∀ᶠ q' in 𝓝[strip] q, v q' = r.map q') :
    ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a => (⟨(moved r χ v).map a.1, (moved r χ v).frame a.1 a.2⟩ :
        TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) (strip ×ˢ univ) := by
  intro a ha
  have hπ : Tendsto (fun a' : (ℝ × ℝ) × (Fin d → ℂ) => a'.1) (𝓝[strip ×ˢ univ] a)
      (𝓝[strip] a.1) :=
    continuous_fst.continuousWithinAt.tendsto_nhdsWithin fun a' ha' => ha'.1
  rcases hloc a.1 ha.1 with hin | hev
  · have hev : ∀ᶠ q in 𝓝[strip] a.1, r.map q ∈ χ.source ∧ v q ∈ χ.source :=
      ((continuousOn_map hr _ ha.1).eventually_mem (χ.open_source.mem_nhds hin.1)).and
        ((hv.continuousOn _ ha.1).eventually_mem (χ.open_source.mem_nhds hin.2))
    obtain ⟨U, hU, haU, hUs⟩ := mem_nhdsWithin.1 hev
    have hD := contMDiffOn_chartMove hχ (g := fun a' : (ℝ × ℝ) × (Fin d → ℂ) =>
        (⟨r.map a'.1, r.frame a'.1 a'.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X))
      (v := fun a' => v a'.1) (D := (strip ×ˢ univ) ∩ Prod.fst ⁻¹' U)
      (hr.2.2.1.mono inter_subset_left)
      (hv.comp (contMDiff_iff_contDiff.2 contDiff_fst).contMDiffOn fun a' ha' => ha'.1.1)
      (fun a' ha' => (hUs ⟨ha'.2, ha'.1.1⟩).1) fun a' ha' => (hUs ⟨ha'.2, ha'.1.1⟩).2
    refine ((hD a ⟨ha, haU⟩).congr (fun a' ha' => ?_) ?_).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (hπ.eventually
        (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds haU))))
    · rw [moved_frame (hUs ⟨ha'.2, ha'.1.1⟩).1 (hUs ⟨ha'.2, ha'.1.1⟩).2]
      rfl
    · rw [moved_frame (hUs ⟨haU, ha.1⟩).1 (hUs ⟨haU, ha.1⟩).2]
      rfl
  · refine (hr.2.2.1 a ha).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hπ.eventually hev] with a' ha'
      rw [(moved_frame_of_eq hχ ha').1]
      exact Bundle.TotalSpace.ext ha' HEq.rfl
    · have h := hev.self_of_nhdsWithin ha.1
      rw [(moved_frame_of_eq hχ h).1]
      exact Bundle.TotalSpace.ext h HEq.rfl

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The moved frame carries `ℝ^d` onto the tangent spaces of a flat subset. -/
theorem image_moved_frame {T : Set X} (hT : IsFlatIn T χ) {q : ℝ × ℝ} (hmem : r.map q ∈ T)
    (hvmem : v q ∈ T) (hloc : (r.map q ∈ χ.source ∧ v q ∈ χ.source) ∨ v q = r.map q)
    (himg : r.frame q '' realVectors d = tangentVectors T (r.map q)) :
    (moved r χ v).frame q '' realVectors d = tangentVectors T (v q) := by
  rcases hloc with ⟨h, h'⟩ | h
  · rw [moved_frame h h', ContinuousLinearMap.coe_comp, image_comp, himg,
      image_chartMove_tangentVectors hχ hT h h' hmem hvmem]
  · rw [(moved_frame_of_eq hχ h).1, h, himg]

/-- **A moved representative lies over a class.** -/
theorem isOver_moved (hr : r.IsOver φ) (hα : IsFlatIn Tα χ) (hβ : IsFlatIn Tβ χ)
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ v strip)
    (hloc : ∀ q ∈ strip, (r.map q ∈ χ.source ∧ v q ∈ χ.source) ∨
      ∀ᶠ q' in 𝓝[strip] q, v q' = r.map q')
    (hedge : ∀ t : ℝ, v (1, t) ∈ Tα ∧ v (0, t) ∈ Tβ)
    (hdisc : ∃ (u : C(Metric.closedBall (0 : ℂ) 1, X)) (h : IsWhitneyDisk Tα Tβ x' y' u),
      Quot.mk _ ⟨u, h⟩ = ψ ∧ ∀ p ∈ strip, v p = diskExtension u (stripPoint p))
    (hx : (moved r χ v).HasEnd x' (-1)) (hy : (moved r χ v).HasEnd y' 1) :
    (moved r χ v).IsOver ψ := by
  have hloc' : ∀ q ∈ strip, (r.map q ∈ χ.source ∧ v q ∈ χ.source) ∨ v q = r.map q :=
    fun q hq => (hloc q hq).imp_right fun h => h.self_of_nhdsWithin hq
  refine ⟨hdisc, fun q hq => moved_inverse hχ (hr.2.1 q hq), contMDiffOn_moved hχ hr hv hloc,
    hr.2.2.2.1, fun t => ⟨?_, ?_⟩, hx, hy⟩
  · exact image_moved_frame hχ hα (map_edge_mem hr t).1 (hedge t).1
      (hloc' _ ⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩) (hr.2.2.2.2.1 t).1
  · exact image_moved_frame hχ hβ (map_edge_mem hr t).2 (hedge t).2
      (hloc' _ ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩) (hr.2.2.2.2.1 t).2

end FloerAnalysis.Orientation
