import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Diffeomorphisms of vector spaces as embeddings

Halations and their maps are given by smooth embeddings. In examples these are often diffeomorphisms
of vector spaces, restricted to open subsets.
-/

open Set Manifold TopologicalSpace
open scoped ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.Structured

/-- A diffeomorphism of vector spaces, on an open subset, is a smooth embedding. -/
theorem isSmoothEmbedding_diffeomorph_of_equiv {E E' : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] (L : E ≃L[ℝ] E') (U : Opens E)
    (Φ : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') E E' ∞) :
    IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ (fun p : U => Φ p) := by
  refine ⟨⟨PUnit, inferInstance, inferInstance, fun x => ?_⟩, ?_⟩
  · let ψ : Diffeomorph 𝓘(ℝ, E') 𝓘(ℝ, E') E' E' ∞ := Φ.symm.trans L.toDiffeomorph
    have hψ : ψ.toHomeomorph.toOpenPartialHomeomorph ∈ IsManifold.maximalAtlas 𝓘(ℝ, E') ∞ E' := by
      apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
      · exact ψ.contMDiff.contMDiffOn
      · exact ψ.symm.contMDiff.contMDiffOn
    apply IsImmersionAtOfComplement.mk_of_continuousAt
      (Φ.continuous.comp continuous_subtype_val).continuousAt
      ((ContinuousLinearEquiv.prodUnique ℝ E (PUnit)).trans L) (chartAt E x)
      ψ.toHomeomorph.toOpenPartialHomeomorph (mem_chart_source E x)
      (mem_univ _) (IsManifold.chart_mem_maximalAtlas x) hψ
    intro y hy
    have hy' : y ∈ ((chartAt E (x : E)).subtypeRestr ⟨x⟩).target := by
      simp only [OpenPartialHomeomorph.extend_target, modelWithCornersSelf_coe_symm,
        preimage_id_eq, modelWithCornersSelf_coe, range_id, inter_univ, id_eq] at hy
      rwa [Opens.chartAt_eq] at hy
    have := (chartAt E (x : E)).subtypeRestr_symm_apply ⟨x⟩ hy'
    simp only [Function.comp_apply, OpenPartialHomeomorph.refl_symm,
      OpenPartialHomeomorph.refl_apply, id_eq, chartAt_self_eq] at this
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend, PartialEquiv.coe_trans_symm,
      PartialEquiv.coe_trans]
    change L (Φ.symm (Φ (((chartAt E x).symm y : U) : E))) = L y
    rw [Φ.symm_apply_apply, Opens.chartAt_eq, chartAt_self_eq, this]
  · exact Φ.toHomeomorph.isEmbedding.comp Topology.IsEmbedding.subtypeVal

/-- A diffeomorphism of a vector space, on an open subset, is a smooth embedding. -/
theorem isSmoothEmbedding_diffeomorph {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Opens E) (Φ : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞) :
    IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun p : U => Φ p) :=
  isSmoothEmbedding_diffeomorph_of_equiv (.refl ℝ E) U Φ

end ComplementaryLemmas.Structured
