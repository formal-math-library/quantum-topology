import Canon.Geometry.Diffeology.PlotTopology
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

universe u

open Topology Manifold Set

namespace TopologicalSpace

theorem canonicalPlotTopology_eq_plotTopology_t2_secondCountable (Y : Type u)
    [TopologicalSpace Y] :
    canonicalPlotTopology Y =
      plotTopology
        (fun q : {q : ManifoldPlot Y // T2Space q.Dom ∧ SecondCountableTopology q.Dom} =>
          ⇑q.1.toContinuousMap) := by
  refine le_antisymm (TopologicalSpace.le_def.2 fun U hU => ?_)
    (TopologicalSpace.le_def.2 fun U hU => isOpen_iSup_iff.2 fun q => isOpen_iSup_iff.1 hU q.1)
  refine isOpen_iSup_iff.2 fun q => isOpen_coinduced.2 <|
    isOpen_iff_forall_mem_open.2 fun x hx => ?_
  let c := chartAt (EuclideanSpace ℝ (Fin q.dim)) x
  obtain ⟨r, hr, hrt⟩ :=
    Metric.isOpen_iff.1 c.open_target (c x) (c.map_source (mem_chart_source _ x))
  let φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin q.dim)) (EuclideanSpace ℝ (Fin q.dim)) :=
    OpenPartialHomeomorph.univBall (c x) r
  have hφt : ∀ w, φ w ∈ c.target := fun w => hrt <| by
    rw [← OpenPartialHomeomorph.univBall_target (c x) hr]
    exact φ.map_source (by simp [φ])
  let g : ManifoldPlot Y :=
    { dim := q.dim
      Dom := EuclideanSpace ℝ (Fin q.dim)
      toContinuousMap := ⟨fun w => q.toContinuousMap (c.symm (φ w)),
        q.toContinuousMap.continuous.comp <| c.continuousOn_symm.comp_continuous
          (OpenPartialHomeomorph.continuous_univBall _ _) hφt⟩ }
  have hT2 : T2Space g.Dom := inferInstanceAs (T2Space (EuclideanSpace ℝ (Fin q.dim)))
  have hSC : SecondCountableTopology g.Dom :=
    inferInstanceAs (SecondCountableTopology (EuclideanSpace ℝ (Fin q.dim)))
  let W := (fun w => q.toContinuousMap (c.symm (φ w))) ⁻¹' U
  have hW : IsOpen W := isOpen_coinduced.1 (isOpen_iSup_iff.1 hU ⟨g, hT2, hSC⟩)
  refine ⟨c.source ∩ c ⁻¹' (φ '' W), ?_,
    c.isOpen_inter_preimage (φ.isOpen_image_of_subset_source hW (by simp [φ])), ?_⟩
  · rintro y ⟨hy, w, hw, hwy⟩
    show q.toContinuousMap y ∈ U
    rw [← c.left_inv hy, ← hwy]
    exact hw
  · refine ⟨mem_chart_source _ x, 0, ?_, by simp [φ]⟩
    show q.toContinuousMap (c.symm (φ 0)) ∈ U
    rw [show φ 0 = c x by simp [φ], c.left_inv (mem_chart_source _ x)]
    exact hx

end TopologicalSpace
