/-
Boundary spheres and second homotopy of three-manifolds with boundary, carried over.
-/
import Canon.Bridge.Proofs.Export.Waldhausen.CompactOrientable
import Canon.Bridge.Proofs.KneserMilnor.SideModel
import Canon.Bridge.Proofs.Manifold3.Incompressible
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Manifold3.TopologicalHaken
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.HakenBoundary

/-!
# Manifolds with boundary that are irreducible or Haken

A two-sided surface that is incompressible in this library is incompressible in the other one,
whatever its number of components.  In a simply connected manifold in which discs are boundary
parallel there is no such surface, so a ball is not Haken, and a Haken manifold has no boundary
sphere.

## Main results

* `Export.subsingleton_piTwo_of_boundary_nonempty`
* `Export.isEmpty_homeomorph_closedBall_of_isTopologicalHaken`
* `Export.isEmpty_boundaryComponent_homeomorph_sphere`
-/

open Set Metric Topology
open scoped Manifold ContDiff Topology.Homotopy

noncomputable section

namespace Export

/-- The older part of the library's theorem on the second homotopy group, over the definitions of this one. -/
theorem subsingleton_piTwo_of_boundary_nonempty {M : Type} [TopologicalSpace M]
    [CompactSpace M] [ConnectedSpace M] (hM : TopManifold.IsTopologicalManifold 3 M)
    (hor : Nonempty (TopManifold.Orientation 3 M)) (hirr : Manifold3.IsIrreducible M)
    (hbd : (TopManifold.boundary 3 M).Nonempty) (x : M) :
    Subsingleton (π_ 2 M x) :=
  (hirr.toOther hM).subsingleton_piTwo_of_manifoldBoundary_nonempty
    (isOrientableManifold_three_of_orientation hM hor) (hM.boundary_eq_other ▸ hbd) x

/-- A two-sided incompressible surface, with any number of components, is incompressible in the
other part of the library, by the loop theorem. -/
theorem isIncompressible_other_of_isTwoSided {M : Type*} [TopologicalSpace M] {S : Set M}
    (h : Manifold3.IsIncompressible S) (h2 : Manifold3.IsTwoSided S) :
    Canon.IsIncompressible S := by
  obtain ⟨hM, hS, -, hcl, -, hsph, hproj, hdisc, hloop⟩ := h
  have hprop := h2.isProperlyEmbeddedSurface hM hS hcl
  let e := Complex.closedBallHomeomorphEuclidean
  have hns : ∀ x ∈ S, IsEmpty (connectedComponentIn S x ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun x hx => ⟨fun φ => hsph x hx ⟨φ⟩⟩
  have hnp : ∀ x ∈ S, IsEmpty (connectedComponentIn S x ≃ₜ Canon.RealProjectivePlane) :=
    fun x hx => ⟨fun φ =>
      hproj x hx (Canon.nonempty_homeomorph_realProjectivePlane_iff.1 ⟨φ⟩)⟩
  have hnd : ∀ x ∈ S, Nonempty (connectedComponentIn S x ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) →
      ¬ Canon.IsBoundaryParallel (connectedComponentIn S x) := fun x hx ⟨φ⟩ hp => by
    refine hdisc x hx ⟨⟨φ.trans e.symm⟩, hp.isIsotopicIntoBoundary hM ?_⟩
    obtain ⟨-, f, hf, -, -⟩ := Canon.exists_component_embedding hprop.isSurface ⟨x, hx⟩
    exact hprop.isSurface.of_isOpenEmbedding hf
  refine ⟨hprop, (Canon.isLoopIncompressible_iff_isPi1Injective_proved hM.toOther hprop
    (h2.toOther hM hS) hns hnp hnd).1 ⟨hprop, ?_, hns, hnp, hnd⟩, hns, hnp, hnd⟩
  rintro f ⟨hf, hfS, hno⟩
  have hd : (f ∘ e) ⁻¹' S = {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
    rw [preimage_comp, hfS]
    exact Set.ext fun z => by simp [e, Complex.norm_closedBallHomeomorphEuclidean]
  have himg : (f ∘ e) '' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} =
      f '' {p | ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1} := by
    rw [← hd, ← hfS, preimage_comp, image_comp, image_preimage_eq _ e.surjective]
  have := hloop (f ∘ e) (hf.comp e.isEmbedding) hd
  rw [himg] at this
  exact hno
    ((Canon.boundsDisk_preimage_iff_boundsDiscIn (Canon.image_norm_eq_one_subset hfS)).1 this)

/-- A simply connected manifold in which two-sided properly embedded discs are boundary parallel
has no compact two-sided incompressible surface. -/
theorem not_isIncompressible_of_simplyConnected {M : Type*} [TopologicalSpace M]
    [SimplyConnectedSpace M]
    (hdisc : ∀ D : Set M, Canon.IsProperlyEmbeddedSurface D → Canon.IsTwoSided D →
      Nonempty (D ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) → Canon.IsBoundaryParallel D)
    {S : Set M} (hne : S.Nonempty) (hc : IsCompact S) (ht : Canon.IsTwoSided S) :
    ¬ Canon.IsIncompressible S := by
  intro hi
  obtain ⟨x, hx⟩ := hne
  obtain ⟨hC, _, _, -⟩ :=
    hi.isPi1Injective.component_simplyConnected hi.properlyEmbedded.isSurface hc hx
  obtain ⟨hl, -⟩ := Canon.exists_component_embedding hi.properlyEmbedded.isSurface ⟨x, hx⟩
  set C := connectedComponentIn S x with hCdef
  have hCS : C ⊆ S := connectedComponentIn_subset _ _
  have hpre : (Subtype.val ⁻¹' C : Set S) = connectedComponent ⟨x, hx⟩ := by
    rw [hCdef, connectedComponentIn_eq_image hx, preimage_image_eq _ Subtype.val_injective]
  have hopen : IsOpen (Subtype.val ⁻¹' C : Set S) := hpre ▸ isOpen_connectedComponent
  have := hC.t2Space
  rcases (Canon.manifoldBoundary 2 C).eq_empty_or_nonempty with hb | hb
  · exact (hi.not_sphere x hx).false (Canon.nonempty_homeomorph_sphere_of_simplyConnected
      (Canon.manifoldBoundary_eq_empty_iff.1 hb)).some
  have hclC : IsClosed C := by
    have := hi.properlyEmbedded.isClosed.isClosedMap_subtype_val _
      (isClosed_connectedComponent (x := (⟨x, hx⟩ : S)))
    rwa [← connectedComponentIn_eq_image hx] at this
  have hclC' : IsClosed (S \ C) := by
    have := hi.properlyEmbedded.isClosed.isClosedMap_subtype_val _ hopen.isClosed_compl
    rwa [← preimage_compl, Subtype.image_preimage_coe, ← sdiff_eq] at this
  obtain ⟨ψ⟩ := Canon.nonempty_homeomorph_closedBall_of_simplyConnected hC hb
  have e : Nonempty (C ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨ψ.trans (Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z => by simp)⟩
  exact hi.not_boundaryParallel_disc x hx e
    (hdisc C (hi.properlyEmbedded.of_clopen hCS hclC hclC') (ht.of_isOpen_preimage hCS hopen) e)

/-- A ball is not Haken. -/
theorem isEmpty_homeomorph_closedBall_of_isTopologicalHaken {M : Type*} [TopologicalSpace M]
    (hM : Manifold3.IsTopologicalHaken M) :
    IsEmpty (M ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  refine ⟨fun e => ?_⟩
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).contractibleSpace ⟨0, by simp⟩
  obtain ⟨hK, -, hMm, -, -, S, -, h2, hi⟩ := hM
  have := hK
  have hi' := isIncompressible_other_of_isTwoSided hi h2
  obtain ⟨-, hS, -, hcl, hne, -⟩ := hi
  exact not_isIncompressible_of_simplyConnected
    (fun D _ hside ⟨d⟩ => Canon.isBoundaryParallel_of_disc d hside) (hne.image e)
    (hcl.isCompact.image e.continuous) ((h2.toOther hMm hS).image e) (hi'.image e)

/-- The boundary components of a Haken manifold are no spheres. -/
theorem isEmpty_boundaryComponent_homeomorph_sphere {M : Type} [TopologicalSpace M]
    (hM : Manifold3.IsTopologicalHaken M) (a : TopManifold.boundary 3 M) :
    IsEmpty (connectedComponent a ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have hno := isEmpty_homeomorph_closedBall_of_isTopologicalHaken hM
  obtain ⟨hK, hconn, hMm, -, hirr, -⟩ := hM
  have := hK
  have := hconn
  obtain ⟨P, _, _, _, _, _, h, hh, -, e, -⟩ := KneserMilnor.exists_compactSideModel hMm.toOther
  have : CompactSpace {x | 0 ≤ h x} := isCompact_iff_compactSpace.1 hh.isCompact
  have : ConnectedSpace {x | 0 ≤ h x} := e.surjective.connectedSpace e.continuous
  obtain ⟨cs, hsm, -⟩ := hh.exists_sideManifold
  let _ : ChartedSpace (EuclideanHalfSpace 3) {x | 0 ≤ h x} := cs
  have : IsManifold (𝓡∂ 3) ∞ {x | 0 ≤ h x} := hsm
  have hball : IsEmpty ({x | 0 ≤ h x} ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨fun d => hno.false (e.trans d)⟩
  have hea : e a ∈ Canon.manifoldBoundary 3 {x | 0 ≤ h x} := by
    rw [← Canon.image_manifoldBoundary e]
    exact mem_image_of_mem e (hMm.boundary_eq_other.subset a.2)
  have hs := ((hirr.toOther hMm).of_homeomorph e).isEmpty_boundaryComponent_homeomorph_sphere
    hball _ hea
  let eb : TopManifold.boundary 3 M ≃ₜ Canon.manifoldBoundary 3 {x | 0 ≤ h x} :=
    (Homeomorph.setCongr hMm.boundary_eq_other).trans
      ((e.image _).trans (Homeomorph.setCongr (Canon.image_manifoldBoundary e)))
  refine ⟨fun φ => hs.false ?_⟩
  refine Homeomorph.trans ?_ φ
  refine Homeomorph.trans (Homeomorph.setCongr (connectedComponentIn_eq_image hea))
    ((IsEmbedding.subtypeVal.homeomorphImage _).symm.trans ?_)
  refine (Homeomorph.setCongr (Subset.antisymm ?_ ?_)).trans (eb.image _).symm
  · intro z hz
    refine ⟨eb.symm z, ?_, eb.apply_symm_apply z⟩
    exact (isPreconnected_connectedComponent.image _
      eb.symm.continuous.continuousOn).subset_connectedComponent
      ⟨_, mem_connectedComponent, eb.symm_apply_apply a⟩ ⟨z, hz, rfl⟩
  · exact (isPreconnected_connectedComponent.image _
      eb.continuous.continuousOn).subset_connectedComponent ⟨a, mem_connectedComponent, rfl⟩

end Export
