/-
A bounded class of a complex that is not zero on the boundary.
-/
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.LowDimensionalTopology.Tower.BoundedClass
import Canon.Lemmas.Topology.SuperlevelComponent
import Canon.Manifold3.TopologicalHaken.Proofs.Orientable
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.EdgeCircleMap
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.SideModel

/-!
# The map to the circle that starts a level

An irreducible orientable manifold whose boundary is not empty and has no sphere component has a
map to the circle without lift on the boundary, by half lives, half dies in a side model.  On the
space of a finite complex the map may be taken affine on every simplex with turns along the edges
bounded by Cramer's rule, so a level of it cuts every edge at most that often.  No placement in
space is used.

## Main results

* `LowDimensionalTopology.Tower.exists_circleMap_no_lift_boundary`
* `LowDimensionalTopology.Tower.exists_bounded_circleMap_no_lift_boundary`

This file contains auxiliary lemmas only.
-/

open Set Metric AbstractSimplicialComplex
open scoped Manifold ContDiff Real

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **A map to the circle without lift on the boundary.** -/
theorem exists_circleMap_no_lift_boundary {M : Type} [TopologicalSpace M] [CompactSpace M]
    [ConnectedSpace M] (hM : TopManifold.IsTopologicalManifold 3 M)
    (hor : Nonempty (TopManifold.Orientation 3 M)) (hirr : Manifold3.IsIrreducible M)
    (hne : (TopManifold.boundary 3 M).Nonempty)
    (hns : ∀ x ∈ TopManifold.boundary 3 M, IsEmpty (connectedComponentIn
      (TopManifold.boundary 3 M) x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ∃ g : C(M, Circle), ¬ ∃ θ : M → ℝ, ContinuousOn θ (TopManifold.boundary 3 M) ∧
      ∀ x ∈ TopManifold.boundary 3 M, Circle.exp (θ x) = g x := by
  classical
  rw [hM.boundary_eq_other] at hne hns ⊢
  obtain ⟨P, _, _, _, _, _, _, o, h, hh, -, -, -, -, e, he⟩ :=
    (hirr.toOther hM).exists_sideModel
      (NormalSurfaces.Haken.isOrientableManifold_of_orientation hM hor.some) hne
  have hcon : IsConnected {x | 0 ≤ h x} :=
    isConnected_iff_connectedSpace.2 (e.surjective.connectedSpace e.continuous)
  have hedge : {x | h x = 0} = (fun a => (e a : P)) '' Canon.manifoldBoundary 3 M := by
    ext x
    refine ⟨fun (hx : h x = 0) => ⟨e.symm ⟨x, hx.ge⟩, (he _).1 (by simp [hx]), by simp⟩, ?_⟩
    rintro ⟨a, ha, rfl⟩
    exact (he a).2 ha
  have hval : Topology.IsEmbedding fun a => (e a : P) :=
    Topology.IsEmbedding.subtypeVal.comp e.isEmbedding
  obtain ⟨g, hg, hno⟩ := hh.exists_circleMap_no_lift_edge o hcon
    (by obtain ⟨a, ha⟩ := hne; exact ⟨e a, (he a).2 ha⟩) fun x hx => ⟨fun φ => by
      obtain ⟨a, ha, rfl⟩ := hedge.subset hx
      obtain ⟨ψ⟩ : Nonempty (connectedComponentIn (Canon.manifoldBoundary 3 M) a ≃ₜ
          connectedComponentIn {y | h y = 0} (e a : P)) := by
        rw [hedge, ← hval.image_connectedComponentIn_eq]
        exact ⟨hval.homeomorphImage _⟩
      exact (hns a ha).false (ψ.trans φ)⟩
  refine ⟨⟨fun a => g (e a), hg.comp_continuous hval.continuous fun a => (e a).2⟩,
    fun ⟨θ, hθ, hθg⟩ => hno ?_⟩
  refine ⟨fun x => if hx : 0 ≤ h x then θ (e.symm ⟨x, hx⟩) else 0, ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (hθ.comp_continuous (f := fun x : {x | h x = 0} =>
        e.symm ⟨x.1, (mem_ofPred.1 x.2).ge⟩) (by fun_prop)
      fun x => (he _).1
        ((congrArg h (congrArg Subtype.val (e.apply_symm_apply _))).trans x.2)).congr
      fun x => by
        simp [Set.domRestrict, (mem_ofPred.1 x.2).ge]
  · simpa [hx.ge] using hθg (e.symm ⟨x, hx.ge⟩) ((he _).1 (by simp [hx]))

/-- **The class that starts a level of a complex.**  On an irreducible orientable complex whose
boundary is a subcomplex without sphere components, a map to the circle affine on every simplex,
with turns at most Cramer's bound, has no lift on the boundary. -/
theorem exists_bounded_circleMap_no_lift_boundary {ι : Type} [Fintype ι] [DecidableEq ι]
    (K A : Finset (Finset ι)) (hAK : ∀ s ∈ A, ∃ t ∈ K, s ⊆ t)
    (hM : TopManifold.IsTopologicalManifold 3 ↥(⋃ s ∈ K, closedFace s))
    (hc : IsConnected (⋃ s ∈ K, closedFace s))
    (hor : Nonempty (TopManifold.Orientation 3 ↥(⋃ s ∈ K, closedFace s)))
    (hirr : Manifold3.IsIrreducible ↥(⋃ s ∈ K, closedFace s))
    (hbd : Subtype.val '' TopManifold.boundary 3 ↥(⋃ s ∈ K, closedFace s) =
      ⋃ s ∈ A, closedFace s)
    (hne : (⋃ s ∈ A, closedFace s).Nonempty)
    (hns : ∀ x ∈ ⋃ s ∈ A, closedFace s, IsEmpty (connectedComponentIn (⋃ s ∈ A, closedFace s) x
      ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ∃ (z : ι → ι → ℤ) (G : (ι → ℝ) → Circle),
      (∀ u v, |z u v| ≤ cramerBound (Fintype.card (ι × ι)) 3) ∧
      (∀ s ∈ K, ∀ u ∈ s, ∀ v ∈ s, ∀ w ∈ s, z u v + z v w = z u w) ∧
      (∀ s ∈ K, ∀ o ∈ s, ∀ x ∈ closedFace s,
        G x = Circle.exp (2 * π * ∑ v, x v * z o v)) ∧
      ContinuousOn G (⋃ s ∈ K, closedFace s) ∧
      ¬ ∃ θ : (ι → ℝ) → ℝ, ContinuousOn θ (⋃ s ∈ A, closedFace s) ∧
        ∀ x ∈ ⋃ s ∈ A, closedFace s, Circle.exp (θ x) = G x := by
  classical
  have : CompactSpace ↥(⋃ s ∈ K, closedFace s) := isCompact_iff_compactSpace.1
    (K.finite_toSet.isCompact_biUnion fun s _ => isCompact_closedFace s)
  have : ConnectedSpace ↥(⋃ s ∈ K, closedFace s) := isConnected_iff_connectedSpace.1 hc
  obtain ⟨g, hg⟩ := exists_circleMap_no_lift_boundary hM hor hirr
    ((hbd.symm ▸ hne : (Subtype.val '' TopManifold.boundary 3
      ↥(⋃ s ∈ K, closedFace s)).Nonempty).of_image) fun x hx => ⟨fun φ => by
      have hxA := hbd.subset (mem_image_of_mem Subtype.val hx)
      obtain ⟨ψ⟩ : Nonempty (connectedComponentIn (⋃ s ∈ A, closedFace s) x.1 ≃ₜ
          connectedComponentIn (TopManifold.boundary 3 ↥(⋃ s ∈ K, closedFace s)) x) := by
        rw [← hbd, ← Topology.IsEmbedding.subtypeVal.image_connectedComponentIn_eq]
        exact ⟨(Topology.IsEmbedding.subtypeVal.homeomorphImage _).symm⟩
      exact (hns _ hxA).false (ψ.trans φ)⟩
  refine exists_affine_circleMap_no_lift K A hAK
    (g := fun x => if hx : x ∈ ⋃ s ∈ K, closedFace s then g ⟨x, hx⟩ else 1) ?_
    fun ⟨θ, hθ, hθg⟩ => hg ?_
  · exact continuousOn_iff_continuous_domRestrict.2
      (g.continuous.congr fun x => by simp [Set.domRestrict, x.2])
  · refine ⟨fun a => θ a.1, hθ.comp continuous_subtype_val.continuousOn
      fun a ha => hbd.subset (mem_image_of_mem _ ha), fun a ha => ?_⟩
    simpa [a.2] using hθg a.1 (hbd.subset (mem_image_of_mem _ ha))

end LowDimensionalTopology.Tower
