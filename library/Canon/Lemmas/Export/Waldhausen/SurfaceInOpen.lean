/-
Smooth surfaces and smooth handlebodies in open submanifolds.
-/
import Canon.Lemmas.Manifold3.SmoothHandlebody
import Canon.Manifold3.WeakReducibility

/-!
# Smooth surfaces and balls in open submanifolds

A smooth surface of a 3-manifold that lies in an open set is one of that open submanifold, and a
smooth handlebody of the open submanifold is one of the manifold, with the same frontier.

## Main results

* `Export.isSmoothSurface_preimage_val`
* `Export.isSmoothHandlebody_image_val`
* `Export.frontier_image_of_isCompact`
* `Export.bounds_of_bounds_opens`
-/

noncomputable section

open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Export

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] (O : Opens N)

omit [IsManifold (𝓡 3) ∞ N] in
/-- The trace of a smooth surface on an open submanifold is a smooth surface there. -/
theorem isSmoothSurface_preimage_val {S : Set N} (hS : Manifold3.IsSmoothSurface S) :
    Manifold3.IsSmoothSurface (Subtype.val ⁻¹' S : Set O) := by
  intro x hx
  obtain ⟨Φ, hxΦ, himg⟩ := hS x hx
  have hne : Nonempty O := ⟨x⟩
  let g := O.openPartialHomeomorphSubtypeCoe hne
  let ψ := g ≫ₕ Φ.toOpenPartialHomeomorph
  have hsrc : ∀ y : O, y ∈ ψ.source ↔ (y : N) ∈ Φ.source := fun y => by
    show y ∈ g.source ∧ (y : N) ∈ Φ.source ↔ _
    simp [g]
  refine ⟨⟨ψ.toPartialEquiv, ψ.open_source, ψ.open_target, ?_, ?_⟩, (hsrc x).2 hxΦ, ?_⟩
  · exact Φ.contMDiffOn_toFun.comp contMDiff_subtype_val.contMDiffOn fun y hy => hy.2
  · intro y hy
    refine (ContMDiffWithinAt.subtypeVal_comp_iff O _ _ y).mp ?_
    exact ((Φ.contMDiffOn_invFun y hy.1).mono fun z hz => hz.1).congr
      (fun z hz => g.right_inv hz.2) (g.right_inv hy.2)
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨y, ⟨hy, hyS⟩, rfl⟩
      exact ⟨ψ.map_source hy, (himg.subset ⟨_, ⟨(hsrc y).1 hy, hyS⟩, rfl⟩).2⟩
    · rintro p ⟨hp, hp2⟩
      obtain ⟨z, ⟨hz, hzS⟩, hzp⟩ := himg.superset ⟨hp.1, hp2⟩
      refine ⟨ψ.symm p, ⟨ψ.map_target hp, ?_⟩, ψ.right_inv hp⟩
      show ((g.symm (Φ.symm p)) : N) ∈ S
      rw [show ((g.symm (Φ.symm p)) : N) = Φ.symm p from g.right_inv hp.2, ← hzp,
        show Φ.symm (Φ z) = z from Φ.left_inv hz]
      exact hzS

omit [IsManifold (𝓡 3) ∞ N] in
/-- The inclusion of an open submanifold is a local diffeomorphism at each point. -/
theorem isLocalDiffeomorphAt_val (x : O) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (Subtype.val : O → N) x := by
  let g := O.openPartialHomeomorphSubtypeCoe ⟨x⟩
  have hg : ContMDiffOn (𝓡 3) (𝓡 3) ∞ g.symm g.target := by
    intro y hy
    refine (ContMDiffWithinAt.subtypeVal_comp_iff O _ _ y).mp ?_
    exact contMDiffWithinAt_id.congr (fun z hz => g.right_inv hz) (g.right_inv hy)
  exact ⟨⟨g.toPartialEquiv, g.open_source, g.open_target,
    contMDiff_subtype_val.contMDiffOn, hg⟩, mem_univ _, fun _ _ => rfl⟩

variable [T2Space N]

/-- A smooth handlebody of an open submanifold is one of the manifold. -/
theorem isSmoothHandlebody_image_val {g : ℕ} {H : Set O}
    (h : Manifold3.IsSmoothHandlebody g H) :
    Manifold3.IsSmoothHandlebody g (Subtype.val '' H : Set N) := by
  obtain ⟨f, hf, hinj, rfl⟩ := h
  refine ⟨fun q => (f q : N), fun x => (hf x).comp _ _ (isLocalDiffeomorphAt_val O (f x)),
    fun a ha b hb hab => hinj ha hb (Subtype.ext hab), (image_image _ _ _).symm⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] in
/-- A compact set of an open subspace has the same frontier in the whole space. -/
theorem frontier_image_of_isCompact {B : Set O} (hB : IsCompact B) :
    frontier (Subtype.val '' B : Set N) = Subtype.val '' frontier B := by
  have hv : IsOpenMap (Subtype.val : O → N) := O.isOpen.isOpenMap_subtype_val
  rw [(hB.image continuous_subtype_val).isClosed.frontier_eq, hB.isClosed.frontier_eq,
    image_sdiff Subtype.val_injective]
  congr 1
  refine Subset.antisymm (fun y hy => ?_) (hv.image_interior_subset B)
  obtain ⟨x, -, rfl⟩ := interior_subset hy
  refine mem_image_of_mem _ (mem_interior.2 ⟨_, ?_,
    isOpen_interior.preimage continuous_subtype_val, hy⟩)
  intro z hz
  obtain ⟨w, hw, hwz⟩ := interior_subset hz
  exact Subtype.ext hwz ▸ hw

/-- If smooth spheres of an open submanifold bound smooth balls in it, a smooth sphere of the
manifold contained in the open set bounds a smooth ball of the manifold contained in it. -/
theorem bounds_of_bounds_opens
    (h : ∀ S : Set O, Manifold3.IsSmoothSurface S →
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
      ∃ B : Set O, Manifold3.IsSmoothHandlebody 0 B ∧ frontier B = S)
    {S : Set N} (hSO : S ⊆ O) (hS : Manifold3.IsSmoothSurface S)
    (he : Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ∃ B : Set N, Manifold3.IsSmoothHandlebody 0 B ∧ B ⊆ O ∧ frontier B = S := by
  obtain ⟨e⟩ := he
  have himg : Subtype.val '' (Subtype.val ⁻¹' S : Set O) = S := by
    rw [image_preimage_eq_iff]
    exact fun y hy => ⟨⟨y, hSO hy⟩, rfl⟩
  obtain ⟨B, hB, hBS⟩ := h _ (isSmoothSurface_preimage_val O hS)
    ⟨((IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr himg)).trans e⟩
  refine ⟨_, isSmoothHandlebody_image_val O hB, ?_, ?_⟩
  · rintro _ ⟨y, -, rfl⟩
    exact y.2
  · rw [frontier_image_of_isCompact O hB.isCompact, hBS, himg]

end Export
