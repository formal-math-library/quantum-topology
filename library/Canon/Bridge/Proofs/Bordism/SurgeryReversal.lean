/-
Surgery inside a bordism along reversed tubes.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BordismSurgerySymm
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeGermGluing

/-!
# Surgery inside a bordism along reversed tubes

The reversal of a solid torus commutes with the exchange of its circles and keeps its orientation,
so surgery inside a bordism along tubes is surgery along the reversed tubes.

## Main results

* `Canon.Bordism.IsSurgeryAlong.comp_tubeReversal`.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Bordism

variable {X Y : ClosedOrientedManifold 2} {W W' : Bordism X Y} {ι : Type*}
  {τ : ι → Circle × ℂ → W.carrier} {σ : ι → Circle × ℂ → W'.carrier} {ψ : W.carrier → W'.carrier}

/-- An oriented tube in a bordism composed with the reversal is one. -/
theorem isOrientedTube_comp_tubeReversal {K : Set W.carrier} {T : Circle × ℂ → W.carrier}
    (hT : IsOrientedTube W.orientation K T) :
    IsOrientedTube W.orientation (coreCircle (T ∘ tubeReversal)) (T ∘ tubeReversal) := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => !₂[-v 0, v 1, -v 2]
        map_add' := fun v w => by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun c v => by ext i; fin_cases i <;> simp }
  refine .of_preservesOrientationAt
    (hT.isOpenEmbedding.comp tubeReversal.toHomeomorph.isOpenEmbedding) (fun p => (tubeReversal.isLocalDiffeomorph p).comp _ _ (hT.isLocalDiffeomorph _)) rfl
    fun v => ?_
  have hf : (T ∘ tubeReversal) ∘ solidTorusCoord = (T ∘ solidTorusCoord) ∘ L := funext fun w => by
    refine congrArg T (Prod.ext ?_ (Complex.ext ?_ ?_))
    · simp [L, tubeReversal_apply, solidTorusCoord, Circle.exp_neg]
    · simp [L, tubeReversal_apply, solidTorusCoord]
    · simp [L, tubeReversal_apply, solidTorusCoord]
  have hL : PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) L v := by
    unfold PreservesOrientationAt
    rw [show differential (𝓡 3) (𝓡 3) L v = L from L.hasFDerivAt.hasMFDerivAt.mfderiv]
    refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [L, LinearMap.toMatrix_apply]
  rw [hf]
  exact (hT.preservesOrientationAt_coord (L v)).comp hL (hT.mdifferentiableAt_coord _)
    L.differentiableAt.mdifferentiableAt

/-- Surgery inside a bordism is surgery along the reversed tubes. -/
theorem IsSurgeryAlong.comp_tubeReversal (h : W.IsSurgeryAlong W' τ σ ψ) :
    W.IsSurgeryAlong W' (fun i => τ i ∘ tubeReversal) (fun i => σ i ∘ tubeReversal) ψ := by
  have hc : ∀ {M : Type} (f : Circle × ℂ → M), coreCircle (f ∘ tubeReversal) = coreCircle f := by
    intro M f
    refine Subset.antisymm (range_subset_iff.2 fun z => ⟨z⁻¹, ?_⟩)
      (range_subset_iff.2 fun z => ⟨z⁻¹, ?_⟩) <;> simp [tubeReversal_apply]
  have hg := h.gluing
  refine ⟨⟨⟨fun i => isOrientedTube_comp_tubeReversal (hg.link.tube i), fun i j hij => ?_,
    hg.link.finite⟩, fun i => (hg.newTube_isOpenEmbedding i).comp
      tubeReversal.toHomeomorph.isOpenEmbedding,
    fun i q => (tubeReversal.isLocalDiffeomorph q).comp _ _ (hg.newTube_isLocalDiffeomorph i _),
    fun i j hij => by simpa [hc] using hg.newTube_disjoint hij,
    by simpa only [hc] using hg.contMDiffOn, by simpa only [hc] using hg.injOn,
    by simpa only [hc] using hg.image_compl,
    fun p hp => hg.orientation p fun i hi => hp i ((hc (τ i)).symm ▸ hi),
    fun i z w hw => ?_, fun p hp hb => hg.nhds_le_map p (fun i hi => hp i ((hc (τ i)).symm ▸ hi))
      hb⟩, fun i => (range_comp_subset_range _ _).trans (h.range_subset i),
    fun i => (range_comp_subset_range _ _).trans (h.range_newTube_subset i), h.comp_inCollar,
    h.comp_outCollar⟩
  · exact (hg.link.disjoint hij).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)
  · have h0 : (tubeReversal (z, w)).2 ≠ 0 := by simpa [tubeReversal_apply] using hw
    show ψ (τ i (tubeReversal (z, w))) = σ i (tubeReversal (exchangeCircles (z, w)))
    rw [tubeReversal_exchangeCircles (q := (z, w)) hw, ← Prod.mk.eta (p := tubeReversal (z, w)),
      hg.gluing i _ _ h0]

end Canon.Bordism

end
