/-
The space of a triangulation of a level.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandDepth
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandStages

/-!
# The space of a triangulation of a level

A list of tetrahedra carried linearly and one to one onto a level with more than one torus has a
space that is an irreducible manifold in space, whose boundary is injective and goes to the
frontier.

## Main results

* `LowDimensionalTopology.Tower.IsBandTriangulation.exists_space`: the space.

This file contains auxiliary lemmas only.
-/

open Set Topology NormalSurfaces Manifold3

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Irreducibility goes along a homeomorphism. -/
private theorem isIrreducible_image {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (hM : Manifold3.IsIrreducible M) (e : M ≃ₜ N) : Manifold3.IsIrreducible N := by
  intro c hc
  obtain ⟨f, hf, ho, hfS⟩ := hM (e.symm ∘ c) (e.symm.isOpenEmbedding.comp hc)
  refine ⟨e ∘ f, e.isEmbedding.comp hf, ?_, ?_⟩
  · rw [image_comp]; exact e.isOpenMap _ ho
  · rw [image_comp, hfS]
    ext y
    simp

/-- **The space of a triangulation of a level** is as the level: the tetrahedra are carried onto
it by a homeomorphism that takes the boundary to the frontier. -/
theorem IsBandTriangulation.exists_space {t B : ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))}
    {h : ∀ x : X, FundamentalGroup X x} {d P} (hX : IsSeifertLevel t X h)
    (hne : ¬ IsConnected (frontier X)) (hT : IsBandTriangulation B X d P) :
    TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d) ∧ IsConnected (tetrahedraSpace d) ∧
      Manifold3.IsIrreducible (tetrahedraSpace d) ∧
      (∃ e : tetrahedraSpace d → EuclideanSpace ℝ (Fin 3), IsEmbedding e) ∧
      Canon.Chartwise.DiscsRetreat univ (edgeSet (univ : Set (tetrahedraSpace d))) ∧
      ∀ u ∈ tetrahedraSpace d, u ∈ edgeSet (tetrahedraSpace d) ↔ P u ∈ frontier X := by
  classical
  have : CompactSpace (tetrahedraSpace d) := compactSpace_tetrahedraSpace
  let f : tetrahedraSpace d ≃ X :=
    Set.BijOn.equiv P (hT.image_eq ▸ hT.injOn.bijOn_image : BijOn P (tetrahedraSpace d) X)
  have hf : Continuous f := (P.continuous_of_finiteDimensional.comp
    continuous_subtype_val).subtype_mk _
  let Φ : tetrahedraSpace d ≃ₜ X := Continuous.homeoOfEquivCompactToT2 (f := f) hf
  have hΦ : ∀ u, (Φ u : EuclideanSpace ℝ (Fin 3)) = P u := fun u => rfl
  have hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d) :=
    hX.isManifold.of_homeomorph Φ.symm
  have : ConnectedSpace X := isConnected_iff_connectedSpace.1 hX.isConnected
  refine ⟨hman, isConnected_iff_connectedSpace.2 (Φ.symm.surjective.connectedSpace
    (@Φ.symm.continuous) ), isIrreducible_image hX.isIrreducible Φ.symm,
    ⟨fun u => Φ u, IsEmbedding.subtypeVal.comp Φ.isEmbedding⟩, ?_, fun u hu => ?_⟩
  · have hX' := isToralPiece_of_not_isConnected_frontier hX.polyhedron.isCompact hX.isConnected
      hX.isIrreducible hX.isManifold hX.tori hne
    have hd := TorusTheorem.isToralPiece_of_homeomorph hX' Φ.symm
    have hU := TorusTheorem.isToralPiece_of_homeomorph hd
      (Homeomorph.Set.univ (tetrahedraSpace d)).symm
    have hb := (hman.of_homeomorph (Homeomorph.Set.univ (tetrahedraSpace d)).symm).boundary_eq_other
    exact Canon.Chartwise.discsRetreat_of_isPi1Injective rfl (hb ▸ hU.isPi1Injective)
  · rw [edgeSet]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [← TopManifold.image_boundary Φ.symm] at hv
      obtain ⟨x, hx, rfl⟩ := hv
      rw [← hΦ, Φ.apply_symm_apply]
      exact (mem_boundary_iff_mem_frontier hX.polyhedron.isClosed hX.isManifold x).1 hx
    · intro hfr
      refine ⟨⟨u, hu⟩, ?_, rfl⟩
      rw [← TopManifold.image_boundary Φ.symm]
      exact ⟨Φ ⟨u, hu⟩, (mem_boundary_iff_mem_frontier hX.polyhedron.isClosed hX.isManifold _).2
        hfr, Φ.symm_apply_apply _⟩

end LowDimensionalTopology.Tower
