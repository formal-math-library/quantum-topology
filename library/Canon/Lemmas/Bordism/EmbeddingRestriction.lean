import Canon.Geometry.Manifold.Bordism.Halation

/-!
# Smooth embeddings of open subsets

A smooth embedding of an open subset restricts to a smooth embedding of every smaller open subset.
What holds near one of its values holds at the values of all near points.
-/

open Set Topology TopologicalSpace
open scoped ContDiff Manifold

namespace Manifold

variable {𝕜 E E' H G M N : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H]
  [TopologicalSpace G] {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' G}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N] {n : ℕ∞ω}

/-- A smooth embedding of an open subset restricts to a smaller open subset. -/
theorem IsSmoothEmbedding.comp_inclusion [IsManifold I n M] {U V : Opens M} (hUV : U ≤ V)
    {f : V → N} (hf : IsSmoothEmbedding I J n f) :
    IsSmoothEmbedding I J n (f ∘ Opens.inclusion hUV) := by
  obtain ⟨F, _, _, hF⟩ := hf.isImmersion
  have ho : IsOpenEmbedding (Opens.inclusion hUV) := Opens.isOpenEmbedding_of_le hUV
  refine ⟨⟨F, inferInstance, inferInstance, fun x => ?_⟩, hf.isEmbedding.comp ho.isEmbedding⟩
  have : Nonempty U := ⟨x⟩
  have h := hF (Opens.inclusion hUV x)
  let Φ := ho.toOpenPartialHomeomorph
  have hΦ : ContMDiffOn I I n Φ.symm Φ.target := fun y hy => by
    refine ((ContMDiffAt.iff_comp_isImmersionAt (φ := (Subtype.val : U → M))
      (IsImmersionAt.of_opens U _)).2 ⟨Φ.continuousAt_symm hy, ?_⟩).contMDiffWithinAt
    refine contMDiff_subtype_val.contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Φ.open_target.mem_nhds hy] with z hz
    exact congrArg Subtype.val (Φ.right_inv hz)
  have hc : Φ ≫ₕ h.domChart ∈ IsManifold.maximalAtlas I n U := by
    refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
    · exact (contMDiffOn_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).comp
        (contMDiff_inclusion hUV).contMDiffOn fun y hy => hy.2
    · exact hΦ.comp ((contMDiffOn_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).mono
        fun y hy => hy.1) fun y hy => hy.2
  refine IsImmersionAtOfComplement.mk_of_continuousAt
    (hf.isEmbedding.continuous.comp ho.continuous).continuousAt h.equiv (Φ ≫ₕ h.domChart)
    h.codChart ⟨trivial, h.mem_domChart_source⟩ h.mem_codChart_source hc
    h.codChart_mem_maximalAtlas ?_
  intro z hz
  rw [OpenPartialHomeomorph.extend_target] at hz
  have hz' : z ∈ (h.domChart.extend I).target := by
    rw [OpenPartialHomeomorph.extend_target]
    exact ⟨hz.1.1, hz.2⟩
  refine (congrArg (fun w => h.codChart.extend J (f w)) ?_).trans (h.writtenInCharts hz')
  exact Φ.right_inv hz.1.2

end Manifold

/-- What holds near the value of an embedding at a point holds at its values near the point. -/
theorem SmoothManifoldCat.InteriorEmbedding.eventually {P Y : SmoothManifoldCat} {U : Opens P.M}
    (e : (P.ofOpens U).InteriorEmbedding Y) {y : P.M} (hy : y ∈ U) {Q : Y.M → Prop}
    (hQ : ∀ᶠ z in 𝓝 (e.toFun ⟨y, hy⟩), Q z) : ∀ᶠ x in 𝓝 y, ∀ hx : x ∈ U, Q (e.toFun ⟨x, hx⟩) := by
  have he : Manifold.IsSmoothEmbedding P.I Y.I ∞ (e.toFun : U → Y.M) := e.isSmoothEmbedding
  rw [← U.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨y, hy⟩, Filter.eventually_map]
  exact (he.isEmbedding.continuous.continuousAt.eventually hQ).mono fun _ hx _ => hx
