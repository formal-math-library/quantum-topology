import Canon.Lemmas.FiniteTypeFoundations.Regluing.Pieces
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Manifold3.HomologySphere

/-!
# Regluing a homology sphere by a map trivial on the loops of the surface

A regluing of an integral homology sphere along a connected surface, by a gluing map which fixes
the abelian loops of the surface, is an integral homology sphere.

## Main results

* `IsRegluingData.pathConnectedSpace`, `IsRegluingData.subsingleton_abelianization`;
* `IsRegluingData.isIntegralHomologySphere`.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.Regluing

/-- A space made of the pieces of a path connected space is path connected. -/
theorem CutPaste.pathConnectedSpace {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] (P : CutPaste X Y) : PathConnectedSpace Y := by
  have hU : PathConnectedSpace P.U₁ := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_of_cover P.isOpen.1 P.isOpen.2.1 P.cover.1 P.isPathConnected.1)
  have hV : PathConnectedSpace P.V₁ := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_of_cover P.isOpen.2.1 P.isOpen.1 (by rw [union_comm]; exact P.cover.1)
      (by rw [inter_comm]; exact P.isPathConnected.1))
  have h2 : IsPathConnected P.U₂ :=
    isPathConnected_iff_pathConnectedSpace.2 (P.eU.surjective.pathConnectedSpace P.eU.continuous)
  have h3 : IsPathConnected P.V₂ :=
    isPathConnected_iff_pathConnectedSpace.2 (P.eV.surjective.pathConnectedSpace P.eV.continuous)
  rw [pathConnectedSpace_iff_univ, ← P.cover.2]
  exact h2.union h3 P.isPathConnected.2.nonempty

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N]
  {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N} {H₁ H₂ : Set M}
  {ψ : ↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂)} {j₁ j₂ : M → N}

/-- The regluing of a homology sphere by a map which fixes the abelian loops of the connected
surface is a homology sphere. -/
theorem IsRegluingData.isIntegralHomologySphere [PathConnectedSpace ↥(H₁ ∩ H₂)]
    (h : IsRegluingData oM H₁ H₂ ψ oN j₁ j₂) (hs : Manifold3.IsTwoSidedSplitting H₁ H₂)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hψ : ∀ {G : Type} [CommGroup G] (τ : PathTransport ↥(H₁ ∩ H₂) G),
      SameLoops (τ.comap ψ) τ) :
    Manifold3.IsIntegralHomologySphere (𝓡 3) N := by
  have := hM.2.2.2.2.1
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  obtain ⟨c, hc⟩ := exists_isBicollar hs
  let P : CutPaste M N := h.cutPaste (A := ∅) (iX := id) (iY := id) hs hc hψ (empty_subset _)
    (fun _ _ _ => id) IsEmbedding.id (by simp) IsEmbedding.id (by simp)
  have := P.pathConnectedSpace
  obtain ⟨m⟩ : Nonempty M := inferInstance
  obtain ⟨n⟩ : Nonempty N := inferInstance
  have hMsub : Subsingleton (Abelianization (FundamentalGroup M m)) :=
    (Hurewicz.subsingleton_homology_one_iff ULift.moduleEquiv m).1 hM.2.2.2.2.2
  obtain ⟨α, -⟩ := P.exists_abelianization_equiv m n
  refine ⟨by simp, inferInstance, ?_, inferInstance, inferInstance,
    (Hurewicz.subsingleton_homology_one_iff ULift.moduleEquiv n).2 α.symm.subsingleton⟩
  have hK : IsCompact (j₁ '' H₁ ∪ j₂ '' H₂) :=
    (hs.1.isCompact.image_of_continuousOn h.continuousOn_fst).union
      (hs.2.1.isCompact.image_of_continuousOn h.continuousOn_snd)
  exact ⟨h.cover ▸ hK⟩

end FiniteTypeFoundations.Regluing

end
