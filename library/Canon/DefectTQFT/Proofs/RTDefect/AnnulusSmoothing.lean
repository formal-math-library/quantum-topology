import Canon.DefectTQFT.Proofs.RTDefect.WallSurface
import Canon.Other.Proofs.Lemmas.Manifold.Surface.IsotopicDiffeomorph

/-!
# Smoothing annuli in a closed surface

Finitely many disjoint topological annuli in a closed smooth surface become smooth bands after an
isotopy of the surface: the surface has a second smooth structure in which the annuli are smooth,
and the identity is isotopic to a diffeomorphism from it to the given one.

## Main results

* `DefectTQFT.RTDefect.exists_smoothing_annuli`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff unitInterval

namespace DefectTQFT.RTDefect

/-- Disjoint topological annuli in a closed surface become smooth bands by an isotopy. -/
theorem exists_smoothing_annuli {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {ι : Type*} [Finite ι]
    [TopologicalSpace ι] [DiscreteTopology ι] (c : (ι × Circle) × ℝ → S) (hc : IsOpenEmbedding c) :
    ∃ d : S ≃ₜ S, Canon.AreIsotopic (Homeomorph.refl S) d ∧
      ∀ a z, ∀ r ∈ Icc (-1 : ℝ) 1, IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞
        (fun p : Circle × ℝ => d (c ((a, p.1), p.2))) (z, r) := by
  -- a second copy of the surface, to carry the structure in which the annuli are smooth
  let b : ULift.{0} S ≃ₜ S := Homeomorph.ulift
  have hW : Canon.HasPlaneCharts (ULift.{0} S) := fun x =>
    ⟨b.toOpenPartialHomeomorph.trans ((chartAt (EuclideanSpace ℝ (Fin 2)) (b x)).trans
      Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph),
      ⟨trivial, mem_chart_source _ _, trivial⟩⟩
  have : CompactSpace (ULift.{0} S) := b.symm.compactSpace
  have : T2Space (ULift.{0} S) := b.symm.t2Space
  obtain ⟨_, _, hband⟩ := exists_isManifold_extend_annuli hW (b.symm ∘ c)
    (b.symm.isOpenEmbedding.comp hc)
  obtain ⟨Φ, F, hF, hF0, hF1⟩ := Canon.exists_diffeomorph_areIsotopic b
  refine ⟨b.symm.trans Φ.toHomeomorph,
    ⟨((Homeomorph.refl I).prodCongr b.symm).trans F, fun p => hF _,
      fun x => (hF0 _).trans (Prod.ext rfl (b.apply_symm_apply x)), fun x => hF1 _⟩,
    fun a z r hr => (hband a z r hr).comp (𝓡 2) S (Φ.isLocalDiffeomorph _)⟩

end DefectTQFT.RTDefect

end
