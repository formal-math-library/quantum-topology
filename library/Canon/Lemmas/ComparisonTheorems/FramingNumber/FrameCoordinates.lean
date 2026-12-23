/-
Coordinates of the vectors of a vector bundle in a continuous frame.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.VectorBundle.Basic

/-!
# Coordinates in a continuous frame

A frame of a vector bundle, over an open set or along a map, is written as a linear isomorphism from
a fixed space `G` to each fibre.
-/

open Bundle Set
open scoped Topology

namespace ComparisonTheorems.FramingNumber

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle 𝕜 F V] {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  [FiniteDimensional 𝕜 G]

/-- The coordinates of a field along a map in a frame are continuous where the field and the frame
are. -/
theorem continuousAt_symm_apply {Z : Type*} [TopologicalSpace Z] {p : Z → X} {z₀ : Z}
    (g : ∀ z, G ≃ₗ[𝕜] V (p z))
    (hg : ∀ v, ContinuousAt (fun z => TotalSpace.mk' F (p z) (g z v)) z₀) {f : ∀ z, V (p z)}
    (hf : ContinuousAt (fun z => TotalSpace.mk' F (p z) (f z)) z₀) :
    ContinuousAt (fun z => (g z).symm (f z)) z₀ := by
  have : CompleteSpace G := FiniteDimensional.complete 𝕜 G
  let t := trivializationAt F V (p z₀)
  have ht : p z₀ ∈ t.baseSet := mem_baseSet_trivializationAt F V (p z₀)
  have hmem : ∀ᶠ z in 𝓝 z₀, p z ∈ t.baseSet :=
    ((FiberBundle.continuousAt_totalSpace F _).1 hf).1.eventually (t.open_baseSet.mem_nhds ht)
  let M : Z → G →L[𝕜] F := fun z =>
    LinearMap.toContinuousLinearMap ((t.linearMapAt 𝕜 (p z)).comp (g z).toLinearMap)
  have hMe : ∀ z (hz : p z ∈ t.baseSet),
      M z = (((g z).trans (t.linearEquivAt 𝕜 (p z) hz)).toContinuousLinearEquiv : G →L[𝕜] F) :=
    fun z hz => ContinuousLinearMap.ext fun v => by
      change t.linearMapAt 𝕜 (p z) (g z v) = t.linearEquivAt 𝕜 (p z) hz (g z v)
      rw [t.coe_linearMapAt_of_mem hz, t.linearEquivAt_apply]
  have hM : ContinuousAt M z₀ := continuousAt_clm_apply.2 fun v =>
    ((FiberBundle.continuousAt_totalSpace F _).1 (hg v)).2.congr (hmem.mono fun z hz => by
      change (t ⟨p z, g z v⟩).2 = t.linearMapAt 𝕜 (p z) (g z v)
      rw [t.coe_linearMapAt_of_mem hz])
  have hinv : ContinuousAt (fun z => (M z).inverse) z₀ := by
    refine ContinuousAt.comp (g := ContinuousLinearMap.inverse) ?_ hM
    rw [hMe _ ht]
    exact (contDiffAt_map_inverse (n := 0) _).continuousAt
  refine (hinv.clm_apply ((FiberBundle.continuousAt_totalSpace F _).1 hf).2).congr
    (hmem.mono fun z hz => ?_)
  change (M z).inverse (t ⟨p z, f z⟩).2 = _
  rw [hMe _ hz, ContinuousLinearMap.inverse_equiv]
  change (g z).symm ((t.linearEquivAt 𝕜 (p z) hz).symm (t ⟨p z, f z⟩).2) = _
  rw [show (t ⟨p z, f z⟩).2 = t.linearEquivAt 𝕜 (p z) hz (f z) from rfl,
    LinearEquiv.symm_apply_apply]

/-- The coordinates of a vector in a continuous frame depend continuously on the vector. -/
theorem continuousAt_frame_symm {U : Set X} (hU : IsOpen U) (g : ∀ x, G ≃ₗ[𝕜] V x)
    (hg : ∀ v, ContinuousOn (fun x => TotalSpace.mk' F x (g x v)) U) {p : TotalSpace F V}
    (hp : p.proj ∈ U) :
    ContinuousAt (fun p : TotalSpace F V => (g p.proj).symm p.2) p :=
  continuousAt_symm_apply (fun q : TotalSpace F V => g q.proj)
    (fun v => ContinuousAt.comp (f := TotalSpace.proj) ((hg v).continuousAt (hU.mem_nhds hp))
      (FiberBundle.continuous_proj F V).continuousAt) continuousAt_id

end ComparisonTheorems.FramingNumber
