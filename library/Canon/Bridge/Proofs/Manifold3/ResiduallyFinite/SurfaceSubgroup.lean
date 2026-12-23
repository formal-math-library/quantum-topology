/-
Orientable surface groups of finite index in the groups of closed surfaces.
-/
import Canon.Lemmas.Covering.FibreIndex
import Canon.Lemmas.Manifold.OrientationCover.Smooth
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceCells.FundamentalGroup
import Canon.Other.Proofs.Manifold.Orientation

/-!
# Orientable surface groups of finite index

The group of a compact connected surface without boundary has a subgroup of finite index that is
presented by a product of commutators: the whole group if the surface is orientable, and otherwise
the image of the group of the orientation double cover.

## Main results

* `Manifold.Orientation.isSmoothlyOrientable`: the two forms of orientability.
* `Surface.exists_finiteIndex_mulEquiv_orientableWord`: the subgroup.
-/

open Set Function Module
open scoped Manifold ContDiff Topology

noncomputable section

/-- An orientation gives orientability in the sense of frames. -/
theorem Manifold.Orientation.isSmoothlyOrientable {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (o : Manifold.Orientation I M) : Canon.IsSmoothlyOrientable I M := by
  refine ⟨⟨fun x => (o.toFun x : _root_.Orientation ℝ E (Fin (finrank ℝ E))), fun x => ?_⟩⟩
  filter_upwards [o.locally_const x] with y hy
  obtain ⟨A, hA, h⟩ := hy
  let A' : E ≃ₗ[ℝ] E := A
  have hA' : (tangentCoordChange I y x y).toLinearMap = A'.toLinearMap :=
    LinearMap.ext fun v => (hA v).symm
  have hp := Canon.preservesOrientation_push A' (o.toFun y)
  rw [show Canon.pushOrientation A' (o.toFun y) = o.toFun x by
    unfold Canon.pushOrientation
    rw [finCongr_refl, _root_.Orientation.reindex_refl]
    exact h] at hp
  rwa [hA']

namespace Surface

open Manifold Manifold.TwistedIBundle
open Canon.SurfaceWord (orientableWord)

/-- **An orientable surface group of finite index.** -/
theorem exists_finiteIndex_mulEquiv_orientableWord {B : Type} [TopologicalSpace B] [T2Space B]
    [CompactSpace B] [ConnectedSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) B]
    [IsManifold (𝓡 2) ∞ B] (x : B) :
    ∃ H : Subgroup (FundamentalGroup B x), H.FiniteIndex ∧
      ∃ g, Nonempty (H ≃* PresentedGroup {orientableWord g}) := by
  have : IsManifold (𝓡 2) 1 B := .of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have h2 : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  by_cases hB : IsOrientableB (𝓡 2) B
  · obtain ⟨o⟩ := hB
    obtain ⟨g, ⟨e⟩⟩ := (Canon.SurfaceCells.surfaceGroup_of_forall_mem_interior (I := 𝓡 2) (F := B) h2
      (fun _ => BoundarylessManifold.isInteriorPoint) x).2 o.isSmoothlyOrientable
    exact ⟨⊤, inferInstance, g, ⟨Subgroup.topEquiv.trans e⟩⟩
  have : ConnectedSpace (Cover (𝓡 2) B) := Cover.connectedSpace_of_not_isOrientableB hB
  have : CompactSpace (Cover (𝓡 2) B) := ⟨by
    simpa using Cover.isCompact_preimage_proj (I := 𝓡 2) (isCompact_univ (X := B))⟩
  obtain ⟨ξ, rfl⟩ := Cover.surjective_proj (I := 𝓡 2) x
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) (Cover (𝓡 2) B)
  have : PathConnectedSpace (Cover (𝓡 2) B) := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have hc := Cover.isCoveringMap_proj (I := 𝓡 2) (S := B)
  obtain ⟨g, ⟨e⟩⟩ := (Canon.SurfaceCells.surfaceGroup_of_forall_mem_interior (I := 𝓡 2)
    (F := Cover (𝓡 2) B) h2 (fun _ => BoundarylessManifold.isInteriorPoint) ξ).2
      (Cover.orientation (I := 𝓡 2) (S := B)).isSmoothlyOrientable
  set f := FundamentalGroup.map ⟨Cover.proj (I := 𝓡 2) (S := B), hc.continuous⟩ ξ
  have hf : Injective f := hc.injective_path_homotopic_map ξ ξ
  refine ⟨f.range, ⟨?_⟩, g, ⟨(MonoidHom.ofInjective hf).symm.trans e⟩⟩
  rw [← hc.natCard_fiber_eq_index_range_map ξ]
  have : Finite (Cover.proj ⁻¹' {Cover.proj ξ} : Set (Cover (𝓡 2) B)) :=
    Set.Finite.to_subtype ((Set.toFinite {ξ, Cover.deck ξ}).subset fun η hη =>
      (Cover.eq_or_eq_deck_of_proj_eq hη).imp id id)
  have : Nonempty (Cover.proj ⁻¹' {Cover.proj ξ} : Set (Cover (𝓡 2) B)) := ⟨⟨ξ, rfl⟩⟩
  exact (Nat.card_pos (α := ↥(Cover.proj ⁻¹' {Cover.proj ξ}))).ne'

end Surface
