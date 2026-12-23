/-
The directions of the boundary of a surface whose boundary lies on an embedded threefold.
-/
import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Charts
import Canon.Lemmas.BareCurves.Linear.SpanningFields

/-!
# The directions of the boundary

## Main result

* `BareCurves.exists_threefoldDeriv_eq_of_eventually`: if the boundary of a surface lies, near a
  point, on an embedded threefold, its direction there is tangent to the threefold.
-/

open Filter Function Manifold Manifold.BoundaryChart Manifold.BoundaryStatement Set SkeinCount
open scoped ContDiff Topology

noncomputable section

namespace BareCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X} {u : S → X}

/-- If a surface has its boundary on an embedded threefold, the directions of the boundary are
tangent to the threefold. -/
theorem exists_threefoldDeriv_eq_of_eventually
    (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) {p : S}
    (hu : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) u p) (hp : p ∈ (𝓡∂ 2).boundary S)
    (hb : ∀ᶠ q in 𝓝 p, q ∈ (𝓡∂ 2).boundary S → u q ∈ range i) {m : M} (hm : i m = u p)
    (v : EuclideanSpace ℝ (Fin 1)) :
    ∃ w, threefoldDeriv (E := E) i m w = curveDeriv u p (insertZero 2 v) := by
  let := boundaryChartedSpace 2 S
  have := isManifold_boundary 2 S
  let h := hi.isImmersion.isImmersionAt m
  obtain ⟨O, hO, hOφ⟩ := hi.isEmbedding.isInducing.isOpen_iff.1 h.domChart.open_source
  have hmO : i m ∈ O := hOφ.ge h.mem_domChart_source
  let L : E →L[ℝ] h.complement :=
    (ContinuousLinearMap.snd ℝ _ _).comp h.equiv.symm.toContinuousLinearMap
  have h1 : ∀ m' ∈ h.domChart.source, L (h.codChart (i m')) = 0 := fun m' hm' => by
    have h2 := h.writtenInCharts (show h.domChart m' ∈ (h.domChart.extend (𝓡 3)).target by
      simpa using h.domChart.map_source hm')
    simp only [comp_apply, OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_eq, h.domChart.left_inv hm'] at h2
    simp [L, h2]
  have h2 : (fun q : (𝓡∂ 2).boundary S => L (h.codChart (u q))) =ᶠ[𝓝 ⟨p, hp⟩] fun _ => 0 := by
    filter_upwards [continuous_subtype_val.continuousAt.eventually hb,
      continuous_subtype_val.continuousAt.eventually
        (hu.continuousAt.preimage_mem_nhds (hO.mem_nhds (hm ▸ hmO)))] with q hq hqO
    obtain ⟨m', hm'⟩ := hq q.2
    exact (congrArg (fun x => L (h.codChart x)) hm'.symm).trans
      (h1 m' (hOφ.le (show i m' ∈ O from hm' ▸ hqO)))
  have hc := hm ▸ h.mem_codChart_source
  let C : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) h.codChart (u p)
  have h3 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) h.codChart (u p) C :=
    ((contMDiffAt_of_mem_maximalAtlas h.codChart_mem_maximalAtlas hc).mdifferentiableAt
      (by simp)).hasMFDerivAt
  have h4 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, h.complement) (L ∘ h.codChart ∘ u) p
      (L.comp (C.comp (curveDeriv u p))) :=
    HasMFDerivAt.comp p L.hasMFDerivAt (h3.comp p hu.hasMFDerivAt)
  have h5 := HasMFDerivAt.comp (⟨p, hp⟩ : (𝓡∂ 2).boundary S) h4
    (hasMFDerivAt_subtypeVal _ (chartsRestrict_boundaryChartedSpace 2 S) ⟨p, hp⟩)
  have h6 : L (C (curveDeriv u p (insertZero 2 v))) = 0 := by
    have h6 := hasMFDerivAt_unique h5 ((hasMFDerivAt_const (I := 𝓡 1) (0 : h.complement)
      (⟨p, hp⟩ : (𝓡∂ 2).boundary S)).congr_of_eventuallyEq h2)
    exact congrArg (fun T : EuclideanSpace ℝ (Fin 1) →L[ℝ] h.complement => T v) h6
  obtain ⟨w, hw⟩ := (FloerAnalysis.mdifferentiable_of_mem_maximalAtlas
    h.domChart_mem_maximalAtlas).mfderiv_surjective h.mem_domChart_source
      (h.equiv.symm (C (curveDeriv u p (insertZero 2 v)))).1
  have h7 : h.equiv (mfderiv (𝓡 3) (𝓡 3) h.domChart m w, 0) =
      C (curveDeriv u p (insertZero 2 v)) := by
    refine h.equiv.symm.injective ((h.equiv.symm_apply_apply _).trans (Prod.ext hw h6.symm))
  refine ⟨w, (threefoldDeriv_eq_chartField h h.mem_domChart_source w).trans ?_⟩
  rw [hm]
  refine (congrArg (chartField h.codChart · (u p)) h7).trans ?_
  exact (congrArg (fun T : E →L[ℝ] E => T _) (mfderivWithin_of_mem_nhds
    (h.codChart.open_target.mem_nhds (h.codChart.map_source hc)))).trans
      (FloerAnalysis.mfderiv_symm_apply_mfderiv h.codChart_mem_maximalAtlas hc _)

end BareCurves
