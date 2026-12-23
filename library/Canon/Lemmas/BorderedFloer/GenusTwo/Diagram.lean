/-
A bordered diagram of genus two.
-/
import Canon.BorderedFloer.AnalyticDiagram
import Canon.Lemmas.BorderedFloer.GenusTwo.Connected
import Canon.Lemmas.BorderedFloer.GenusTwo.End
import Canon.Lemmas.Manifold3.HandlebodySurface

/-!
# A bordered diagram of genus two

The curves of the surface of genus two are a bordered diagram with two circles and four arcs.

## Main definitions

* `BorderedFloer.GenusTwo.diagram`: the diagram.
-/

open Set FloerAnalysis.Diag.Hyperelliptic Complex HeegaardFloer Metric
open scoped Manifold ContDiff

noncomputable section

namespace BorderedFloer.GenusTwo

theorem exists_endChart : ∃ e : OpenPartialHomeomorph Surf ℂ, e.source = endMap '' ball 0 1 ∧
    e.target = ball 0 1 ∧ ⇑e.symm = endMap ∧ (∀ z ∈ ball 0 1, e (endMap z) = z) ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target :=
  RiemannSurfaceInjective.exists_chart isOpen_ball mdifferentiableOn_endMap injOn_endMap

/-- The chart at the puncture. -/
def endChart : OpenPartialHomeomorph Surf ℂ := exists_endChart.choose

theorem endChart_spec : endChart.source = endMap '' ball 0 1 ∧ endChart.target = ball 0 1 ∧
    ⇑endChart.symm = endMap ∧ (∀ z ∈ ball 0 1, endChart (endMap z) = z) ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) endChart endChart.source ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) endChart.symm endChart.target :=
  exists_endChart.choose_spec

theorem endMap_zero : endMap 0 = puncture := by simp [endMap, puncture]

theorem arc_isSmoothEmbedding (i : Fin 4) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (arc i) ∧ ∀ s, velocity (arc i) s ≠ 0 :=
  (isSlit_ray i.castSucc).isSmoothEmbedding

theorem beta_isSmoothEmbedding (j : Fin 2) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (beta j) :=
  (isSlit_chord (betaEnds_lt j).ne).isSmoothEmbedding.1

/-- **The diagram.** -/
def diagram : AnalyticBorderedDiagram oppositeCircle where
  Surface := Surf
  alphaCount := 0
  genus_spec := by
    obtain ⟨f⟩ := Manifold3.nonempty_homeomorph_frontier_handlebody_standard 2
    obtain ⟨f'⟩ := exists_homeomorph_standard 2
    exact ⟨(f.trans f').symm⟩
  puncture := puncture
  endChart := endChart
  endChart_spec := by
    obtain ⟨h1, h2, -, h4, h5, h6⟩ := endChart_spec
    have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self one_pos
    refine ⟨?_, ?_, h2, h5, h6⟩
    · rw [h1, ← endMap_zero]
      exact mem_image_of_mem _ h0
    · rw [← endMap_zero, h4 0 h0]
  angle := endAngle
  angle_spec := ⟨strictAnti_endAngle, endAngle_mem⟩
  beta := beta
  alpha := Fin.elim0
  arc := arc
  circle_spec := by
    refine ⟨fun j => ⟨beta_isSmoothEmbedding j, ?_⟩, fun i => i.elim0,
      fun j j' h => disjoint_beta h, fun i => i.elim0⟩
    rw [endChart_spec.1]
    refine disjoint_left.2 ?_
    rintro _ hr ⟨z, hz, rfl⟩
    exact endMap_notMem_range_beta j hz hr
  arc_spec := ⟨fun i => ⟨(arc_isSmoothEmbedding i).1.isEmbedding, arc_one i, fun s _ =>
    ⟨(arc_isSmoothEmbedding i).1.contMDiff.contMDiffAt, (arc_isSmoothEmbedding i).2 s⟩,
      fun i => i.elim0⟩, fun _ _ => range_arc_inter⟩
  arc_rays i z hz := by
    rw [endChart_spec.2.2.1]
    exact endMap_mem_range_arc_iff i hz
  transverse := ⟨fun i => i.elim0, fun i j _ _ => transverse_arc_beta i j⟩
  connected := by
    refine ⟨?_, isConnected_compl_beta⟩
    convert isConnected_compl_arc using 2
    rw [iUnion_of_empty, union_empty]
    exact union_eq_right.2 (singleton_subset_iff.2 (mem_iUnion.2 ⟨(0 : Fin 4), 1, arc_one 0⟩))

end BorderedFloer.GenusTwo

end
