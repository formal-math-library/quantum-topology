/-
Continuity of composition and inversion of linear isometric equivalences, and of composition
of continuous linear equivalences, for the topology of the operator norm.
-/
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-!
# The operator norm topology on linear equivalences

The set of linear isometric equivalences `E ≃ₗᵢ[𝕜] F` is given the topology induced from the
operator norm of `E →L[𝕜] F`.  For it composition is jointly continuous and inversion is
continuous; the estimate behind the second is `‖g⁻¹ - f⁻¹‖ ≤ ‖g - f‖`.

Composition is also continuous for the set of all continuous linear equivalences `E ≃L[𝕜] F`
with the topology induced from the operator norm.
-/

open Topology Filter

namespace LinearIsometryEquiv

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- The inverses of two linear isometric equivalences are at most as far apart, in the
operator norm, as the equivalences. -/
theorem norm_symm_sub_symm_le (f g : E ≃ₗᵢ[𝕜] F) :
    ‖g.symm.toLinearIsometry.toContinuousLinearMap - f.symm.toLinearIsometry.toContinuousLinearMap‖
      ≤ ‖g.toLinearIsometry.toContinuousLinearMap - f.toLinearIsometry.toContinuousLinearMap‖ := by
  have e : g.symm.toLinearIsometry.toContinuousLinearMap -
      f.symm.toLinearIsometry.toContinuousLinearMap =
      g.symm.toLinearIsometry.toContinuousLinearMap.comp
        ((f.toLinearIsometry.toContinuousLinearMap - g.toLinearIsometry.toContinuousLinearMap).comp
          f.symm.toLinearIsometry.toContinuousLinearMap) := by
    ext x
    simp
  rw [e, norm_sub_rev g.toLinearIsometry.toContinuousLinearMap]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h1 := g.symm.toLinearIsometry.norm_toContinuousLinearMap_le
  have h2 := f.symm.toLinearIsometry.norm_toContinuousLinearMap_le
  calc _ ≤ 1 * (‖f.toLinearIsometry.toContinuousLinearMap -
        g.toLinearIsometry.toContinuousLinearMap‖ * 1) := by
        gcongr
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr)
    _ = _ := by ring

/-- Inversion of linear isometric equivalences is continuous for the topologies induced from
the operator norm. -/
theorem continuous_symm_induced :
    @Continuous (E ≃ₗᵢ[𝕜] F) (F ≃ₗᵢ[𝕜] E)
      (TopologicalSpace.induced (fun f => f.toLinearIsometry.toContinuousLinearMap) inferInstance)
      (TopologicalSpace.induced (fun f => f.toLinearIsometry.toContinuousLinearMap) inferInstance)
      fun f => f.symm := by
  let t : TopologicalSpace (E ≃ₗᵢ[𝕜] F) :=
    TopologicalSpace.induced (fun f => f.toLinearIsometry.toContinuousLinearMap) inferInstance
  refine continuous_induced_rng.2 (continuous_iff_continuousAt.2 fun f => ?_)
  have hι : Continuous fun f : E ≃ₗᵢ[𝕜] F => f.toLinearIsometry.toContinuousLinearMap :=
    continuous_induced_dom
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun g : E ≃ₗᵢ[𝕜] F => ‖g.toLinearIsometry.toContinuousLinearMap -
      f.toLinearIsometry.toContinuousLinearMap‖) (𝓝 f) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 hι.continuousAt
  exact squeeze_zero (fun _ => norm_nonneg _) (fun g => norm_symm_sub_symm_le f g) h0

/-- Composition of linear isometric equivalences is jointly continuous for the topologies
induced from the operator norm. -/
theorem continuous_trans_induced :
    @Continuous ((E ≃ₗᵢ[𝕜] F) × (F ≃ₗᵢ[𝕜] G)) (E ≃ₗᵢ[𝕜] G)
      (@instTopologicalSpaceProd _ _
        (TopologicalSpace.induced (fun f => f.toLinearIsometry.toContinuousLinearMap) inferInstance)
        (TopologicalSpace.induced (fun f => f.toLinearIsometry.toContinuousLinearMap)
          inferInstance))
      (TopologicalSpace.induced (fun f => f.toLinearIsometry.toContinuousLinearMap) inferInstance)
      fun p => p.1.trans p.2 := by
  let t1 : TopologicalSpace (E ≃ₗᵢ[𝕜] F) :=
    TopologicalSpace.induced (fun f => f.toLinearIsometry.toContinuousLinearMap) inferInstance
  let t2 : TopologicalSpace (F ≃ₗᵢ[𝕜] G) :=
    TopologicalSpace.induced (fun f => f.toLinearIsometry.toContinuousLinearMap) inferInstance
  refine continuous_induced_rng.2 ?_
  have h2 : Continuous fun p : (E ≃ₗᵢ[𝕜] F) × (F ≃ₗᵢ[𝕜] G) =>
      p.2.toLinearIsometry.toContinuousLinearMap :=
    (continuous_induced_dom (t := inferInstance)
      (f := fun f : F ≃ₗᵢ[𝕜] G => f.toLinearIsometry.toContinuousLinearMap)).comp continuous_snd
  have h1 : Continuous fun p : (E ≃ₗᵢ[𝕜] F) × (F ≃ₗᵢ[𝕜] G) =>
      p.1.toLinearIsometry.toContinuousLinearMap :=
    (continuous_induced_dom (t := inferInstance)
      (f := fun f : E ≃ₗᵢ[𝕜] F => f.toLinearIsometry.toContinuousLinearMap)).comp continuous_fst
  exact (isBoundedBilinearMap_comp (𝕜 := 𝕜) (E := E) (F := F) (G := G)).continuous.comp
    (h2.prodMk h1)

/-- Composing with a fixed linear isometric equivalence on the right is continuous for the
topologies induced from the operator norm. -/
theorem continuous_trans_right_induced (g : F ≃ₗᵢ[𝕜] G) :
    @Continuous (E ≃ₗᵢ[𝕜] F) (E ≃ₗᵢ[𝕜] G)
      (TopologicalSpace.induced (fun f => f.toLinearIsometry.toContinuousLinearMap) inferInstance)
      (TopologicalSpace.induced (fun f => f.toLinearIsometry.toContinuousLinearMap) inferInstance)
      fun f => f.trans g := by
  let t1 : TopologicalSpace (E ≃ₗᵢ[𝕜] F) :=
    TopologicalSpace.induced (fun f => f.toLinearIsometry.toContinuousLinearMap) inferInstance
  let t2 : TopologicalSpace (F ≃ₗᵢ[𝕜] G) :=
    TopologicalSpace.induced (fun f => f.toLinearIsometry.toContinuousLinearMap) inferInstance
  let t3 : TopologicalSpace (E ≃ₗᵢ[𝕜] G) :=
    TopologicalSpace.induced (fun f => f.toLinearIsometry.toContinuousLinearMap) inferInstance
  exact (continuous_trans_induced (E := E) (F := F) (G := G)).comp
    (Continuous.prodMk continuous_id continuous_const)

end LinearIsometryEquiv

namespace ContinuousLinearEquiv

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Composition of continuous linear equivalences is jointly continuous for the topologies
induced from the operator norm. -/
theorem continuous_trans_induced :
    @Continuous ((E ≃L[𝕜] F) × (F ≃L[𝕜] G)) (E ≃L[𝕜] G)
      (@instTopologicalSpaceProd _ _
        (TopologicalSpace.induced (fun f => f.toContinuousLinearMap) inferInstance)
        (TopologicalSpace.induced (fun f => f.toContinuousLinearMap) inferInstance))
      (TopologicalSpace.induced (fun f => f.toContinuousLinearMap) inferInstance)
      fun p => p.1.trans p.2 := by
  let t1 : TopologicalSpace (E ≃L[𝕜] F) :=
    TopologicalSpace.induced (fun f => f.toContinuousLinearMap) inferInstance
  let t2 : TopologicalSpace (F ≃L[𝕜] G) :=
    TopologicalSpace.induced (fun f => f.toContinuousLinearMap) inferInstance
  refine continuous_induced_rng.2 ?_
  have h2 : Continuous fun p : (E ≃L[𝕜] F) × (F ≃L[𝕜] G) => p.2.toContinuousLinearMap :=
    (continuous_induced_dom (t := inferInstance)
      (f := fun f : F ≃L[𝕜] G => f.toContinuousLinearMap)).comp continuous_snd
  have h1 : Continuous fun p : (E ≃L[𝕜] F) × (F ≃L[𝕜] G) => p.1.toContinuousLinearMap :=
    (continuous_induced_dom (t := inferInstance)
      (f := fun f : E ≃L[𝕜] F => f.toContinuousLinearMap)).comp continuous_fst
  exact (isBoundedBilinearMap_comp (𝕜 := 𝕜) (E := E) (F := F) (G := G)).continuous.comp
    (h2.prodMk h1)

end ContinuousLinearEquiv
