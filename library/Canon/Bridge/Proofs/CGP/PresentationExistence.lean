/-
Every ribbon graph in a closed connected oriented 3-manifold has a surgery presentation.
-/
import Canon.Bridge.Proofs.CGP.DrawingEmbedding
import Canon.Bridge.Proofs.CGP.PresentationOfGluing
import Canon.Bridge.Proofs.CGP.PresentationTriple.SmallModel
import Canon.Bridge.Proofs.CGP.SurgeryGluingCurves
import Canon.Bridge.Proofs.Skein.Ribbon.Surjective
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.Presentation

/-!
# Surgery presentations exist

The manifold is surgery on a framed link of the 3-sphere. An isotopy moves the new cores and the
point at infinity off the graph, which is then drawn in space off the link.

## Main results

* `CGP.exists_isSurgeryPresentation`
-/

open CategoryTheory Set Function
open scoped Manifold ContDiff

noncomputable section

namespace CGP

open Metric

universe u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

open Canon in
/-- **Every ribbon graph in a closed connected oriented 3-manifold has a surgery presentation.** -/
theorem exists_isSurgeryPresentation [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (T : RibbonGraphB.InManifold C o) :
    ∃ (n : ℕ) (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (Tb : Knot.Tube L) (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
      (Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
        RibbonGraphB.Boundary.empty)
      (κ : Fin n → Fin Λ.graph.ribbons), IsSurgeryPresentation Tb φ Λ κ T := by
  obtain ⟨P, rfl⟩ := T.exists_graph_eq
  obtain ⟨X₀, e, he⟩ := exists_smallModel o
  have : ConnectedSpace X₀.carrier :=
    e.toHomeomorph.symm.surjective.connectedSpace e.toHomeomorph.symm.continuous
  obtain ⟨R⟩ := P.diagram.exists_realisation
  set G₀ := R.embedded P.diagram.colourLabelling (P.isEmbeddingOn_comp e.symm) P.support_subset_nhd
    P.diagram.not_isFree_empty with hG₀
  have hK : e '' G₀.1.image = P.graph.support := by
    rw [hG₀, R.image_embedded, P.support_graph, image_image]
    exact image_congr fun p _ => e.apply_symm_apply _
  obtain ⟨L, τ, ψ₁, σ₁, k, hτ, g₁, hk, hclosed, hkσ, hkψ⟩ := exists_surgeryGluing_curves X₀
  obtain ⟨h, hh, hd⟩ := G₀.1.exists_isIsotopicToIdIn_disjoint_image hk hclosed subset_rfl
    isOpen_univ (subset_univ _)
  obtain ⟨D, rfl⟩ := hh.exists_diffeomorph
  have g₂ := g₁.postcomp_diffeomorph D.symm
    hh.isCompactlyIsotopicToId.isOrientationPreserving.symm_diffeomorph
  have hoff : ∀ j t, D.symm (k j t) ∉ G₀.1.image := fun j t hm =>
    disjoint_left.1 hd ⟨_, hm, D.apply_symm_apply _⟩ (mem_iUnion.2 ⟨j, t, rfl⟩)
  obtain ⟨G, hdis, hcar⟩ := g₂.exists_isCarriedBy G₀.1 G₀.2
    (fun i t hm => hoff (.inl i) t ((congrArg D.symm (hkσ i t)).symm ▸ hm))
    (fun hm => hoff (.inr ()) 0 ((congrArg D.symm (hkψ 0)).symm ▸ hm))
  obtain ⟨a, ha, v, e₁, Φ, ψ', Lk, Tb, Λ, κ, hpres, -⟩ :=
    exists_presentation_of_covered he P hτ g₂ fun q hq => by
      have hm : P.chart q ∈ e '' G₀.1.image := by
        rw [hK, P.support_graph]
        exact mem_image_of_mem _ hq
      rw [← hcar.image_eq] at hm
      obtain ⟨_, ⟨x, hx, rfl⟩, hxq⟩ := hm
      exact ⟨x, fun hxL => hdis.notMem_of_mem_left hxL hx, hxq⟩
  exact ⟨_, Lk, Tb, _, Λ, κ, hpres⟩

end CGP

end
