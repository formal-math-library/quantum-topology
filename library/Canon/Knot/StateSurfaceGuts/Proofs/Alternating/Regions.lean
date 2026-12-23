/-
The regions of a normal fibred submanifold are path connected.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Alternating.Bundle
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Characteristic
import Canon.Lemmas.SkeinStructure.Guts.GutsEuler

/-!
# Regions are path connected

A fibred submanifold is a manifold, so its components are locally path connected, and so are
their parts off the middle discs.  For a normal one the push retracts these onto the parts in the
balls, whose components, the regions, are therefore path connected.

## Main results

* `SkeinStructure.Guts.DiscSystem.IsNormalFibred.isPathConnected_region`
-/

open Set Topology Metric TopManifold Manifold3
open scoped unitInterval Manifold

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type} [TopologicalSpace X] [T2Space X] {P C W : Set X} {m : ℕ} {D : DiscSystem P m}

/-- **The regions are path connected.** -/
theorem IsNormalFibred.isPathConnected_region (hC : D.IsNormalFibred C) (hX : IsPared P) {x₁ : X}
    (hW : W = connectedComponentIn C x₁) {p : X} (hp : p ∈ W ∩ D.cut) :
    IsPathConnected (connectedComponentIn (W ∩ D.cut) p) := by
  have := hX.compactSpace
  obtain ⟨k, c, h, -⟩ := exists_isCollaredPiece_of_isFibredSubmanifold hC.isFibred
  have hY := h.isTopologicalManifold (n := 2) hX.isManifold (isTopologicalManifold_fin_prod
    (isTopologicalManifold_circle.prod_one isTopologicalManifold_unitInterval) k)
  have := hY.locallyPathConnectedSpace
  have hx₁ : x₁ ∈ C := connectedComponentIn_nonempty_iff.1 ⟨p, hW ▸ hp.1⟩
  let U : Set ↥C := connectedComponent ⟨x₁, hx₁⟩ ∩ Subtype.val ⁻¹' D.middleᶜ
  have hU : IsOpen U := isOpen_connectedComponent.inter
    (D.isClosed_middle.isOpen_compl.preimage continuous_subtype_val)
  have := hU.locallyPathConnectedSpace
  have hWimage : W = Subtype.val '' connectedComponent (⟨x₁, hx₁⟩ : ↥C) := by
    rw [hW, connectedComponentIn_eq_image hx₁]
  have hmem : ∀ u : ↥U, ((u : ↥C) : X) ∈ W := fun u => hWimage ▸ mem_image_of_mem _ u.2.1
  let r : ↥U → ↥(W ∩ D.cut) := fun u =>
    ⟨D.push ((u : ↥C) : X) 1, hC.push_mem_component hW (hmem u) u.2.2⟩
  have hsec : ∀ w : ↥(W ∩ D.cut), ∃ u : ↥U, ((u : ↥C) : X) = (w : X) := by
    rintro ⟨w, hwW, hwcut⟩
    obtain ⟨v, hv, rfl⟩ := hWimage.subset hwW
    refine ⟨⟨v, hv, fun h => ?_⟩, rfl⟩
    obtain ⟨i, q, hq : q.2 = 0, he⟩ := mem_iUnion.1 h
    exact hwcut i ⟨q, by simp [hq], he⟩
  choose sct hsc using hsec
  have hsecc : Continuous sct := by
    rw [continuous_induced_rng, continuous_induced_rng]
    exact continuous_subtype_val.congr fun w => (hsc w).symm
  have hr : Continuous r := (D.continuousOn_push.comp_continuous
    (continuous_subtype_val.comp continuous_subtype_val) fun u => u.2.2).subtype_mk _
  have hq : IsQuotientMap r := IsQuotientMap.of_comp hsecc hr (by
    convert IsQuotientMap.id
    funext w
    refine Subtype.ext ?_
    show D.push ((sct w : ↥C) : X) 1 = (w : X)
    rw [hsc]
    refine D.push_eq_self (fun i => ?_) _
    rintro ⟨q, hq, he⟩
    exact w.2.2 i ⟨q, abs_lt.1 hq, he⟩)
  have := hq.locallyPathConnectedSpace
  rw [connectedComponentIn_eq_image hp]
  exact ((isOpen_connectedComponent.isConnected_iff_isPathConnected).1
    isConnected_connectedComponent).image continuous_subtype_val

end SkeinStructure.Guts.DiscSystem

end
