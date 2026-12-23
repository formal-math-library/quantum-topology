import Canon.CobordismProgram.Submanifolds.Proofs.Family
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.Embeddings

/-!
# Continuous families of smooth embeddings are smooth along fibres

A continuous map into a space of smooth embeddings is smooth along the fibres in the interior of a
chart.

## Main results

* `CobordismProgram.Topological.isSmoothAlongFibres_emb`
-/

open Set Manifold Canon.Bordism
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Topological

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type v} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {H : Type w} [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : Type*} [TopologicalSpace T]

/-- In the interior of a chart embeddings which vary continuously are smooth along fibres. -/
theorem isSmoothAlongFibres_emb {f : T → Emb E I M} (hf : Continuous f) (x : M) :
    IsSmoothAlongFibres (fun q : F × T ↦ (f q.2).1 ((extChartAt I x).symm q.1))
      (interior (extChartAt I x).target ×ˢ univ) := by
  have hc : ∀ t, ContDiffOn ℝ ∞ (⇑(f t).1 ∘ (extChartAt I x).symm) (extChartAt I x).target :=
    fun t ↦ contMDiffOn_iff_contDiffOn.1
      ((f t).1.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x))
  have ha : ∀ q ∈ interior (extChartAt I x).target ×ˢ (univ : Set T),
      ContDiffAt ℝ ∞ (⇑(f q.2).1 ∘ (extChartAt I x).symm) q.1 := fun q hq ↦
    (hc q.2).contDiffAt (mem_interior_iff_mem_nhds.1 hq.1)
  refine ⟨ha, fun k ↦ ?_⟩
  have h := continuous_emb_iff.1 hf x k
  rw [continuousOn_iff_continuous_domRestrict]
  let g : ↥(interior (extChartAt I x).target ×ˢ (univ : Set T)) → T × (extChartAt I x).target :=
    fun q ↦ (q.1.2, ⟨q.1.1, interior_subset q.2.1⟩)
  have hg : Continuous g := by fun_prop
  exact (h.comp hg).congr fun q ↦ iteratedFDerivWithin_eq_iteratedFDeriv
    (uniqueDiffOn_extChartAt_target x) ((ha q.1 q.2).of_le (mod_cast le_top))
      (interior_subset q.2.1)

end CobordismProgram.Topological
