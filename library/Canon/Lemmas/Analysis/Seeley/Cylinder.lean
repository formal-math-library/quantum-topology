/-
Smooth extension of functions from the product of a segment with a manifold.
-/
import Canon.Lemmas.Analysis.Seeley.LocalExtension

/-!
# Smooth extension from a segment times a manifold

## Main results

* `SeeleyExtension.exists_contMDiff_eqOn_Icc_prod`: a function that is smooth on `[a, b] × M`, up
  to the ends of the segment, agrees there with a smooth function on `ℝ × M`.
-/

open Set Filter
open scoped Manifold ContDiff Topology

universe u

namespace SeeleyExtension

variable {E V : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

/-- **Extension from a segment times a manifold.**  A function that is smooth on `[a, b] × M`, up to
the ends of the segment, agrees there with a smooth function on `ℝ × M`. -/
theorem exists_contMDiff_eqOn_Icc_prod {a b : ℝ} (hab : a < b) {f : ℝ × M → V}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) ∞ f (Icc a b ×ˢ univ)) :
    ∃ F : ℝ × M → V, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) ∞ F ∧ EqOn F f (Icc a b ×ˢ univ) := by
  refine exists_contMDiff_eqOn_of_local (isClosed_Icc.prod isClosed_univ) fun p _ => ?_
  set φ := extChartAt I p.2 with hφ
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (extChartAt_target_mem_nhds (I := I) p.2)
  have hs : ContMDiffOn 𝓘(ℝ, E × ℝ) (𝓘(ℝ, ℝ).prod I) ∞ (fun q : E × ℝ => (q.2, φ.symm q.1))
      (Metric.closedBall (φ p.2) r ×ˢ Icc a b) :=
    contDiff_snd.contMDiff.contMDiffOn.prodMk ((contMDiffOn_extChartAt_symm p.2).comp
      contDiff_fst.contMDiff.contMDiffOn fun q hq => hball hq.1)
  obtain ⟨G, hG, hGf⟩ := exists_contDiffOn_extension_strip_of_convex (convex_closedBall (φ p.2) r)
    ⟨φ p.2, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hr)⟩
    Metric.isClosed_closedBall hab (f := fun q => f (q.2, φ.symm q.1))
    (hf.comp hs fun q hq => ⟨hq.2, mem_univ _⟩).contDiffOn
  refine ⟨univ ×ˢ (φ.source ∩ φ ⁻¹' Metric.closedBall (φ p.2) r), prod_mem_nhds univ_mem
    (inter_mem (extChartAt_source_mem_nhds p.2) ((continuousAt_extChartAt p.2).preimage_mem_nhds
      (Metric.closedBall_mem_nhds _ hr))), fun q => G (φ q.2, q.1),
    hG.contMDiffOn.comp (t := Metric.closedBall (φ p.2) r ×ˢ univ) ?_
      fun q hq => ⟨hq.2.2, mem_univ _⟩, fun q hq => ?_⟩
  · exact (contMDiffOn_extChartAt.comp contMDiffOn_snd fun q hq => by
      simpa [hφ, extChartAt_source] using hq.2.1).prodMk_space contMDiffOn_fst
  · exact (hGf _ hq.1.2.2 _ hq.2.1).trans (by rw [φ.left_inv hq.1.2.1])

end SeeleyExtension
