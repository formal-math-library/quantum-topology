/-
Uniform convergence on the whole space is discrete on sets of linear isometric equivalences.
-/
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

/-!
# Uniform convergence on the whole space, for linear isometric equivalences

Two different linear maps are not uniformly close on the whole of a normed space: their
difference is unbounded.  So the topology of uniform convergence on the whole space, unlike
that of the operator norm, which is uniform convergence on the unit ball, makes the set of
linear isometric equivalences `E ≃ₗᵢ[𝕜] F` a discrete space, and composition is continuous
for it.
-/

open Topology UniformConvergence

namespace LinearIsometryEquiv

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Two linear isometric equivalences whose values are at distance less than `1` at every
point of the space are equal. -/
theorem eq_of_forall_dist_lt_one {f g : E ≃ₗᵢ[𝕜] F} (h : ∀ x, dist (f x) (g x) < 1) : f = g := by
  ext x
  by_contra hx
  have hpos : 0 < ‖f x - g x‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm 𝕜 ‖f x - g x‖⁻¹
  have h1 := h (c • x)
  rw [map_smul, map_smul, dist_eq_norm, ← smul_sub, norm_smul] at h1
  have h2 : 1 < ‖c‖ * ‖f x - g x‖ := by
    calc 1 = ‖f x - g x‖⁻¹ * ‖f x - g x‖ := (inv_mul_cancel₀ hpos.ne').symm
      _ < ‖c‖ * ‖f x - g x‖ := mul_lt_mul_of_pos_right hc hpos
  exact lt_irrefl _ (h2.trans h1)

/-- The topology of uniform convergence on the whole space makes the set of linear isometric
equivalences a discrete space. -/
theorem discreteTopology_induced_uniformFun :
    @DiscreteTopology (E ≃ₗᵢ[𝕜] F)
      (TopologicalSpace.induced (fun f : E ≃ₗᵢ[𝕜] F => UniformFun.ofFun (f : E → F))
        inferInstance) := by
  let _ : TopologicalSpace (E ≃ₗᵢ[𝕜] F) :=
    TopologicalSpace.induced (fun f : E ≃ₗᵢ[𝕜] F => UniformFun.ofFun (f : E → F)) inferInstance
  refine discreteTopology_iff_singleton_mem_nhds.2 fun f => ?_
  rw [nhds_induced]
  refine ⟨{g | (UniformFun.ofFun (f : E → F), g) ∈ UniformFun.gen E F {p | dist p.1 p.2 < 1}},
    (UniformFun.hasBasis_nhds E F _).mem_of_mem (Metric.dist_mem_uniformity one_pos), ?_⟩
  intro g hg
  exact (eq_of_forall_dist_lt_one hg).symm

/-- Composition of linear isometric equivalences is jointly continuous for the topologies of
uniform convergence on the whole space. -/
theorem continuous_trans_induced_uniformFun :
    @Continuous ((E ≃ₗᵢ[𝕜] F) × (F ≃ₗᵢ[𝕜] G)) (E ≃ₗᵢ[𝕜] G)
      (@instTopologicalSpaceProd _ _
        (TopologicalSpace.induced (fun f : E ≃ₗᵢ[𝕜] F => UniformFun.ofFun (f : E → F))
          inferInstance)
        (TopologicalSpace.induced (fun f : F ≃ₗᵢ[𝕜] G => UniformFun.ofFun (f : F → G))
          inferInstance))
      (TopologicalSpace.induced (fun f : E ≃ₗᵢ[𝕜] G => UniformFun.ofFun (f : E → G))
        inferInstance)
      fun p => p.1.trans p.2 := by
  let _ : TopologicalSpace (E ≃ₗᵢ[𝕜] F) :=
    TopologicalSpace.induced (fun f : E ≃ₗᵢ[𝕜] F => UniformFun.ofFun (f : E → F)) inferInstance
  let _ : TopologicalSpace (F ≃ₗᵢ[𝕜] G) :=
    TopologicalSpace.induced (fun f : F ≃ₗᵢ[𝕜] G => UniformFun.ofFun (f : F → G)) inferInstance
  have : DiscreteTopology (E ≃ₗᵢ[𝕜] F) := discreteTopology_induced_uniformFun
  have : DiscreteTopology (F ≃ₗᵢ[𝕜] G) := discreteTopology_induced_uniformFun
  exact continuous_def.2 fun _ _ => isOpen_discrete _

end LinearIsometryEquiv
