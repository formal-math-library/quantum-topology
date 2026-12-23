/-
The open cones over the top-dimensional faces of a seminorm ball are nonempty and disjoint.
-/
import Canon.Lemmas.Convexity.TopFace

/-!
# The cones over different top-dimensional faces

Near a vector in the open cone over a top-dimensional face the seminorm is the functional that cuts
out the face.  So no vector lies in the open cones over two such faces.

## Main results

* `Seminorm.IsUnitBallFace.nonempty_openConeOver`
* `Seminorm.IsTopDimensionalFace.eq_of_mem_openConeOver`
-/

open Filter Set Topology

namespace Seminorm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {p : Seminorm ℝ V}
  {F G : Set V}

/-- The open cone over a face is not empty. -/
theorem IsUnitBallFace.nonempty_openConeOver (h : p.IsUnitBallFace F) :
    (openConeOver F).Nonempty := by
  let _ : TopologicalSpace V := moduleTopology ℝ V
  have : IsModuleTopology ℝ V := ⟨rfl⟩
  have : ContinuousSMul ℝ V := IsModuleTopology.toContinuousSMul ℝ V
  have : ContinuousAdd V := IsModuleTopology.toContinuousAdd ℝ V
  obtain ⟨hne, ℓ, -, hF⟩ := h
  let e : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) :=
    { (Module.finBasis ℝ V).equivFun with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap _
      continuous_invFun := IsModuleTopology.continuous_of_linearMap
        (Module.finBasis ℝ V).equivFun.symm.toLinearMap }
  have hc : Convex ℝ F := hF ▸ (p.convex_closedBall 0 1).inter (convex_hyperplane ℓ.isLinear 1)
  obtain ⟨_, hx⟩ := (hne.image e).intrinsicInterior
    (hc.is_linear_image (e : V →ₗ[ℝ] Fin (Module.finrank ℝ V) → ℝ).isLinear)
  obtain ⟨v, hv, -⟩ := (e.toContinuousAffineEquiv.intrinsicInterior_image F).subset hx
  exact ⟨v, 1, one_pos, v, hv, (one_smul ℝ v).symm⟩

/-- **The open cones over different top-dimensional faces are disjoint.** -/
theorem IsTopDimensionalFace.eq_of_mem_openConeOver (hF : p.IsTopDimensionalFace F)
    (hG : p.IsTopDimensionalFace G) {w : V} (hwF : w ∈ openConeOver F) (hwG : w ∈ openConeOver G) :
    F = G := by
  let _ : TopologicalSpace V := moduleTopology ℝ V
  have : IsModuleTopology ℝ V := ⟨rfl⟩
  have : ContinuousSMul ℝ V := IsModuleTopology.toContinuousSMul ℝ V
  have : ContinuousAdd V := IsModuleTopology.toContinuousAdd ℝ V
  obtain ⟨-, ℓ, hℓ, hFℓ⟩ := hF.1
  obtain ⟨-, k, hk, hGk⟩ := hG.1
  have h1 := ((hF.mem_intrinsicInterior_iff hFℓ (le_of_forall_mem_closedBall_le_one hℓ)).1 hwF).2
  have h2 := ((hG.mem_intrinsicInterior_iff hGk (le_of_forall_mem_closedBall_le_one hk)).1 hwG).2
  suffices h : ℓ = k by rw [hFℓ, hGk, h]
  refine LinearMap.ext fun z => ?_
  have hc : Tendsto (fun s : ℝ => w + s • z) (𝓝[≠] 0) (𝓝 w) := by
    have : ContinuousAt (fun s : ℝ => w + s • z) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨s, ⟨hs1, hs2⟩, hs⟩ :=
    ((hc.eventually (h1.and h2)).and eventually_mem_nhdsWithin).exists
  have h0 := h1.self_of_nhds.symm.trans h2.self_of_nhds
  have h3 := hs1.symm.trans hs2
  simp only [map_add, map_smul, smul_eq_mul, h0] at h3
  exact mul_left_cancel₀ hs (add_left_cancel h3)

end Seminorm
