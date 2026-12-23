/-
The components of a connected sum of two surfaces.
-/
import Canon.Bridge.Proofs.Manifold.BoundaryJoin.Collapse
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# A connected sum has fewer components

The map of two surfaces to their connected sum is continuous away from the two centres and sends a
neighbourhood of either into one component.  So the components of the connected sum are an image
of those of the two surfaces in which the components of the two centres become one.

## Main results

* `Canon.BoundaryJoin.natCard_connectedComponents_lt`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

namespace Canon.BoundaryJoin

open Canon.Manifold

variable {X X' F : ClosedOrientedManifold 2} {iL : Plane → X.carrier} {iR : Plane → X'.carrier}
  {ψ₁ : puncturedAt (𝓡 2) (iL 0) → F.carrier} {ψ₂ : puncturedAt (𝓡 2) (iR 0) → F.carrier}
  (h : IsOrientedConnectedSumBy X.orientation X'.orientation F.orientation iL iR ψ₁ ψ₂)

/-- The component in which a point arrives. -/
private def component (a : X.carrier ⊕ X'.carrier) : ConnectedComponents F.carrier :=
  ConnectedComponents.mk (toSum h a)

private theorem isPreconnected_punctured : IsPreconnected ({0}ᶜ : Set Plane) :=
  (isPathConnected_compl_singleton_of_one_lt_rank
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _).isConnected
    |>.isPreconnected

/-- All points of a disc arrive in the component of the base point. -/
private theorem component_foot (b : Bool) (v : Plane) :
    component h (foot iL iR b v) = ConnectedComponents.mk (basePoint h) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) F.carrier
  set u : Plane := EuclideanSpace.single 0 1
  have hu : ‖u‖ = 1 := by simp [u]
  have hne : ∀ {Y : ClosedOrientedManifold 2} {o : ManifoldOrientation (𝓡 2) Y.carrier}
      {k : Plane → Y.carrier}, IsOrientedDisc o k → ∀ w : Plane, w ≠ 0 →
      k w ∈ puncturedAt (𝓡 2) (k 0) := fun hk w hw e =>
    hw (hk.isOpenEmbedding.injective (mem_singleton_iff.1 e))
  have : PreconnectedSpace ({0}ᶜ : Set Plane) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_punctured
  let f : ({0}ᶜ : Set Plane) → F.carrier := fun w => ψ₁ ⟨iL w, hne h.disc₁ w w.2⟩
  let g : ({0}ᶜ : Set Plane) → F.carrier := fun w => ψ₂ ⟨iR w, hne h.disc₂ w w.2⟩
  have hf : Continuous f := h.isOpenEmbedding₁.continuous.comp
    ((h.disc₁.isOpenEmbedding.continuous.comp continuous_subtype_val).subtype_mk _)
  have hg : Continuous g := h.isOpenEmbedding₂.continuous.comp
    ((h.disc₂.isOpenEmbedding.continuous.comp continuous_subtype_val).subtype_mk _)
  have hu0 : u ∈ ({0}ᶜ : Set Plane) := fun e => by simp [mem_singleton_iff.1 e] at hu
  have hh0 : (1 / 2 : ℝ) • u ∈ ({0}ᶜ : Set Plane) := fun e => hu0 (by simpa using e)
  have hf₁ : ∀ w, ConnectedComponents.mk (f w) = ConnectedComponents.mk (basePoint h) := fun w =>
    ConnectedComponents.coe_eq_coe'.2
      ((isPreconnected_range hf).subset_connectedComponent ⟨⟨u, hu0⟩, rfl⟩ ⟨w, rfl⟩)
  have e : f ⟨_, hh0⟩ = g ⟨_, hh0⟩ :=
    (h.eq_iff _ _).2 ⟨u, mem_sphere_zero_iff_norm.2 hu, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl,
      by norm_num⟩
  rcases eq_or_ne v 0 with rfl | hv
  · cases b <;> simp [component, foot, toSum, puncturedAt]
  cases b
  · rw [component, ← hf₁ ⟨_, hh0⟩, e, show toSum h (foot iL iR false v) = g ⟨v, hv⟩ by
      simp [foot, toSum, g, hne h.disc₂ v hv]]
    exact ConnectedComponents.coe_eq_coe'.2
      ((isPreconnected_range hg).subset_connectedComponent ⟨⟨_, hh0⟩, rfl⟩ ⟨⟨v, hv⟩, rfl⟩)
  · rw [component, show toSum h (foot iL iR true v) = f ⟨v, hv⟩ by
      simp [foot, toSum, f, hne h.disc₁ v hv]]
    exact hf₁ _

private theorem continuous_component : Continuous (component h) := by
  refine continuous_iff_continuousAt.2 fun a => ?_
  by_cases ha : ∃ b v, foot iL iR b v = a
  · obtain ⟨b, v, rfl⟩ := ha
    refine continuousAt_const (y := ConnectedComponents.mk (basePoint h)) |>.congr ?_
    filter_upwards [(isOpenEmbedding_foot h b).isOpen_range.mem_nhds (mem_range_self v)] with c hc
    obtain ⟨w, rfl⟩ := hc
    exact (component_foot h b w).symm
  rcases a with a | a
  · have hne : a ∈ puncturedAt (𝓡 2) (iL 0) := fun e =>
      ha ⟨true, 0, congrArg Sum.inl (mem_singleton_iff.1 e).symm⟩
    refine (IsOpenEmbedding.inl.comp
      (puncturedAt (𝓡 2) (iL 0)).2.isOpenEmbedding_subtypeVal).continuousAt_iff
        (x := ⟨a, hne⟩) |>.1 ?_
    refine (ConnectedComponents.continuous_coe.comp
      h.isOpenEmbedding₁.continuous).continuousAt.congr (.of_forall fun p => ?_)
    simp [component, toSum, p.2]
  · have hne : a ∈ puncturedAt (𝓡 2) (iR 0) := fun e =>
      ha ⟨false, 0, congrArg Sum.inr (mem_singleton_iff.1 e).symm⟩
    refine (IsOpenEmbedding.inr.comp
      (puncturedAt (𝓡 2) (iR 0)).2.isOpenEmbedding_subtypeVal).continuousAt_iff
        (x := ⟨a, hne⟩) |>.1 ?_
    refine (ConnectedComponents.continuous_coe.comp
      h.isOpenEmbedding₂.continuous).continuousAt.congr (.of_forall fun p => ?_)
    simp [component, toSum, p.2]

include h in
/-- **A connected sum has fewer components than the two surfaces.** -/
theorem natCard_connectedComponents_lt :
    Nat.card (ConnectedComponents F.carrier) <
      Nat.card (ConnectedComponents (X.carrier ⊕ X'.carrier)) := by
  classical
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2))
    (X.carrier ⊕ X'.carrier)
  set φ := (continuous_component h).connectedComponentsLift
  have hφ : ∀ a, φ (ConnectedComponents.mk a) = component h a := fun a =>
    (continuous_component h).connectedComponentsLift_apply_coe a
  have hs : Surjective φ := fun c => by
    obtain ⟨f, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨a, -, rfl⟩ := exists_toSum_eq h f
    exact ⟨ConnectedComponents.mk a, hφ a⟩
  refine lt_of_le_of_ne (Nat.card_le_card_of_surjective φ hs) fun e => ?_
  have := Fintype.ofFinite (ConnectedComponents (X.carrier ⊕ X'.carrier))
  have := Fintype.ofSurjective φ hs
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at e
  have hi : Injective φ :=
    ((Fintype.bijective_iff_surjective_and_card φ).2 ⟨hs, e.symm⟩).injective
  have hl : IsClopen (range (Sum.inl : X.carrier → X.carrier ⊕ X'.carrier)) :=
    ⟨isClosed_range_inl, isOpen_range_inl⟩
  obtain ⟨z, hz⟩ := hl.connectedComponent_subset (x := Sum.inl (iL 0)) ⟨_, rfl⟩
    (ConnectedComponents.coe_eq_coe'.1 (hi ((hφ (foot iL iR false 0)).trans
      ((component_foot h false 0).trans ((component_foot h true 0).symm.trans
        (hφ (foot iL iR true 0)).symm)))))
  exact Sum.inl_ne_inr hz

end Canon.BoundaryJoin

end
