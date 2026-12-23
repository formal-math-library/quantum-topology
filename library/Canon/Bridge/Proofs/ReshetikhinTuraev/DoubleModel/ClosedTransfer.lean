/-
Surgery gluings read in other models.
-/
import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Orientation
import Canon.Other.Proofs.FiniteType.HomologySphere.FramedSurgery

/-!
# Surgery gluings read in closed models

A framed surgery gluing between three-manifolds in any models, read through orientation-preserving
diffeomorphisms from manifolds charted over space, is a framed surgery gluing between these.

## Main results

* `Canon.IsFramedSurgeryGluing.read`.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E H} {J' : ModelWithCorners ℝ E' H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J' ∞ N]
  {C C' : Type*} [TopologicalSpace C] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) C]
  [IsManifold (𝓡 3) ∞ C] [TopologicalSpace C'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) C']
  [IsManifold (𝓡 3) ∞ C'] {ι : Type*} {o : ManifoldOrientation J M}
  {o' : ManifoldOrientation J' N} {τ : ι → Circle × ℂ → M} {σ : ι → Circle × ℂ → N} {ψ : M → N}

/-- A gluing read through orientation-preserving diffeomorphisms is a gluing. -/
theorem IsFramedSurgeryGluing.read [T2Space M] (h : IsFramedSurgeryGluing o o' τ σ ψ)
    {oC : ManifoldOrientation (𝓡 3) C} {oC' : ManifoldOrientation (𝓡 3) C'}
    (κ : C ≃ₘ^∞⟮𝓡 3, J⟯ M) (hκ : IsOrientationPreserving oC o κ)
    (κ' : C' ≃ₘ^∞⟮𝓡 3, J'⟯ N) (hκ' : IsOrientationPreserving oC' o' κ') :
    IsFramedSurgeryGluing oC oC' (fun i => κ.symm ∘ τ i) (fun i => κ'.symm ∘ σ i)
      (κ'.symm ∘ ψ ∘ κ) := by
  have hmem : ∀ x, x ∈ (⋃ i, coreCircle (κ.symm ∘ τ i))ᶜ ↔ κ x ∈ (⋃ i, coreCircle (τ i))ᶜ :=
    fun x => by
      simp only [mem_compl_iff, mem_iUnion, coreCircle, mem_range, comp_apply]
      exact not_congr (exists_congr fun i => exists_congr fun z =>
        ⟨fun e => by rw [← e, κ.apply_symm_apply], fun e => by rw [e, κ.symm_apply_apply]⟩)
  have hfinite := h.link.finite
  have hcl : IsOpen (⋃ i, coreCircle (τ i))ᶜ :=
    (isClosed_iUnion_of_finite fun i => (isCompact_range
      ((h.link.tube i).isOpenEmbedding.continuous.comp
        (continuous_id.prodMk continuous_const))).isClosed).isOpen_compl
  exact
    { link := ⟨fun i => (h.link.tube i).comp_of_range_subset (subset_univ _)
          κ.symm.injective.injOn (fun p _ => κ.symm.isLocalDiffeomorph p)
          fun p _ => hκ.symm_diffeomorph p,
        fun i j hij => disjoint_left.2 fun _ ⟨p, hp⟩ ⟨q, hq⟩ => disjoint_left.1
          (h.link.disjoint hij) ⟨_, rfl⟩ ⟨_, κ.symm.injective (hq.trans hp.symm)⟩,
        hfinite⟩
      newTube_isOpenEmbedding := fun i =>
        κ'.symm.toHomeomorph.isOpenEmbedding.comp (h.newTube_isOpenEmbedding i)
      newTube_isLocalDiffeomorph := fun i q =>
        (h.newTube_isLocalDiffeomorph i q).comp _ _ (κ'.symm.isLocalDiffeomorph _)
      newTube_disjoint := fun i j hij => by
        refine disjoint_left.2 ?_
        rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
        exact disjoint_left.1 (h.newTube_disjoint hij) ⟨z, rfl⟩ ⟨w, κ'.symm.injective hw⟩
      contMDiffOn := κ'.symm.contMDiff.comp_contMDiffOn
        (h.contMDiffOn.comp κ.contMDiff.contMDiffOn fun x hx => (hmem x).1 hx)
      injOn := fun x hx y hy e =>
        κ.injective (h.injOn ((hmem x).1 hx) ((hmem y).1 hy) (κ'.symm.injective e))
      image_compl := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩ hm
          obtain ⟨i, z, e⟩ := mem_iUnion.1 hm
          exact (h.image_compl.subset ⟨κ x, (hmem x).1 hx, rfl⟩)
            (mem_iUnion.2 ⟨i, z, κ'.symm.injective e⟩)
        · intro hy
          obtain ⟨p, hp, e⟩ := h.image_compl.superset
            (show κ' y ∈ (⋃ i, coreCircle (σ i))ᶜ from fun hm => hy (by
              obtain ⟨i, z, e⟩ := mem_iUnion.1 hm
              exact mem_iUnion.2 ⟨i, z, show κ'.symm (σ i (z, 0)) = y by
                rw [show σ i (z, 0) = κ' y from e, κ'.symm_apply_apply]⟩))
          refine ⟨κ.symm p, (hmem _).2 (by rwa [κ.apply_symm_apply]), ?_⟩
          show κ'.symm (ψ (κ (κ.symm p))) = y
          rw [κ.apply_symm_apply, e, κ'.symm_apply_apply]
      orientation := fun x hx => by
        have hp : κ x ∈ (⋃ i, coreCircle (τ i))ᶜ := (hmem x).1 fun hm =>
          (mem_iUnion.1 hm).elim hx
        have hψ : MDifferentiableAt J J' ψ (κ x) :=
          (h.contMDiffOn.contMDiffAt (hcl.mem_nhds hp)).mdifferentiableAt (by simp)
        exact PreservesOrientationAt.comp (g := ⇑κ'.symm) (f := ψ ∘ κ)
          (hκ'.symm_diffeomorph _)
          (PreservesOrientationAt.comp (g := ψ) (f := ⇑κ)
            (h.orientation (κ x) fun i hi => hp (mem_iUnion.2 ⟨i, hi⟩)) (hκ x) hψ
            (κ.mdifferentiable (by simp) x))
          (κ'.symm.mdifferentiable (by simp) _) (hψ.comp x (κ.mdifferentiable (by simp) x))
      gluing := fun i z x hx => by
        show κ'.symm (ψ (κ (κ.symm (τ i (z, x))))) = _
        rw [κ.apply_symm_apply, h.gluing i z x hx]
        rfl }

end Canon

end
