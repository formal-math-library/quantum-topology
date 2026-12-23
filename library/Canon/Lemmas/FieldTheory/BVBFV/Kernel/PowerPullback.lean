/-
The pull-back of forms on a power of a manifold along the power of a map.
-/
import Canon.Lemmas.ComplementaryLemmas.Manifold.Pi
import Canon.Lemmas.FieldTheory.BVBFV.Kernel.ProductForm
import Canon.Lemmas.Manifold.SmoothFormTopology.FormSpace

/-!
# Pull-back along the power of a map

A map `r` into a manifold `X`, smooth on an open set of a vector space, has a power into `X ^ m`.
The pull-back of forms on `X ^ m` along it, evaluated on fixed vectors, is smooth, depends
continuously on the form, and is a product of values for a product of forms on the factors.

## Main results

* `BVBFV.Kernel.exists_powerPullback`: the pull-back.
-/

open scoped ContDiff Topology Manifold
open Filter Set Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.Kernel

variable {n m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  [IsManifold (𝓡 n) ∞ X]

/-- **The pull-back of forms** on `X ^ m` along the power of a smooth map into `X`, on fixed
vectors: it is continuous in the form, smooth, and the product of the values for a product. -/
theorem exists_powerPullback {ι : Type*} [Fintype ι] {r : (ι → ℝ) → X} {U : Set (ι → ℝ)}
    (hU : IsOpen U) (hr : ContMDiffOn 𝓘(ℝ, ι → ℝ) (𝓡 n) ∞ r U) {d : Fin m → ℕ}
    (v : ∀ k, Fin (d k) → ι → ℝ) :
    ∃ G : (Fin m × ι → ℝ) →
        FormSpace (ModelWithCorners.pi fun _ : Fin m => 𝓡 n) (Fin m → X) (∑ k, d k) →ₗ[ℝ] ℝ,
      (∀ z, Continuous (G z)) ∧
      (∀ η, ContDiffOn ℝ ∞ (fun z => G z η) {z | ∀ k, (fun j => z (k, j)) ∈ U}) ∧
      ∀ (z : Fin m × ι → ℝ) (β : ∀ k, smoothForms (𝓡 n) X (d k)),
        G z ⟨productForm fun k => (β k).1, isSmoothForm_productForm fun k => (β k).2⟩ =
          ∏ k, (β k).1 (r fun j => z (k, j)) fun a =>
            mfderiv 𝓘(ℝ, ι → ℝ) (𝓡 n) r (fun j => z (k, j)) (v k a) := by
  obtain ⟨w, hw⟩ := exists_vectors v
  let R : Fin m → (Fin m × ι → ℝ) →L[ℝ] ι → ℝ := fun k =>
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (k, j)
  let P : (Fin m × ι → ℝ) → Fin m → X := fun z k => r (R k z)
  let G : (Fin m × ι → ℝ) →
      FormSpace (ModelWithCorners.pi fun _ : Fin m => 𝓡 n) (Fin m → X) (∑ k, d k) →ₗ[ℝ] ℝ :=
    fun z =>
      { toFun := fun η => η.1 (P z) fun a k => mfderiv 𝓘(ℝ, ι → ℝ) (𝓡 n) r (R k z) (w a k)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  refine ⟨G, fun z => FormSpace.continuous_eval _ _, fun η z hz => ?_, fun z β => ?_⟩
  · have hV : IsOpen {z : Fin m × ι → ℝ | ∀ k, (fun j => z (k, j)) ∈ U} := by
      rw [ofPred_forall]
      exact isOpen_iInter_of_finite fun k => hU.preimage (R k).continuous
    have hP : ∀ z ∈ {z : Fin m × ι → ℝ | ∀ k, (fun j => z (k, j)) ∈ U},
        ContMDiffAt 𝓘(ℝ, Fin m × ι → ℝ) (ModelWithCorners.pi fun _ : Fin m => 𝓡 n) ∞ P z :=
      fun z hz => ComplementaryLemmas.contMDiffAt_pi.2 fun k =>
        (hr.contMDiffAt (hU.mem_nhds (hz k))).comp z (R k).contMDiff.contMDiffAt
    have hf : ContDiffAt ℝ ∞ (fun z => (show (Fin m × ι → ℝ) [⋀^Fin (∑ k, d k)]→L[ℝ] ℝ from
        pullback 𝓘(ℝ, Fin m × ι → ℝ) (ModelWithCorners.pi fun _ : Fin m => 𝓡 n) P η.1 z)) z := by
      have h := contDiffWithinAt_formInChart_pullback
        (eventually_of_mem (hV.mem_nhds hz) hP) (η.2.contDiffWithinAt (P z))
      rw [formInChart_modelSpace, modelWithCornersSelf_coe, range_id] at h
      exact h
    refine (((ContinuousAlternatingMap.apply ℝ (Fin m × ι → ℝ) ℝ fun a p =>
      w a p.1 p.2).contDiff.contDiffAt.comp z hf).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hV.mem_nhds hz] with z hz
    have hd : HasMFDerivAt 𝓘(ℝ, Fin m × ι → ℝ) (ModelWithCorners.pi fun _ : Fin m => 𝓡 n) P z
        (ContinuousLinearMap.pi fun k =>
          (mfderiv 𝓘(ℝ, ι → ℝ) (𝓡 n) r (R k z)).comp (R k)) := by
      have hk : ∀ k, HasMFDerivAt 𝓘(ℝ, Fin m × ι → ℝ) (𝓡 n) (fun z => P z k) z
          ((mfderiv 𝓘(ℝ, ι → ℝ) (𝓡 n) r (R k z)).comp (R k)) := fun k =>
        ((hr.contMDiffAt (hU.mem_nhds (hz k))).mdifferentiableAt (by simp)).hasMFDerivAt.comp z
          (R k).hasMFDerivAt
      exact ⟨continuousAt_pi.2 fun k => (hk k).1, hasFDerivWithinAt_pi'.2 fun k => (hk k).2⟩
    exact congrArg (η.1 (P z)) (funext fun a =>
      DFunLike.congr_fun hd.mfderiv.symm fun p : Fin m × ι => w a p.1 p.2)
  · let L : Fin m → (ι → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) := fun k =>
      mfderiv 𝓘(ℝ, ι → ℝ) (𝓡 n) r (R k z)
    exact (congrArg (· w) (blockWedge_comp _ (ContinuousLinearMap.pi fun k =>
      (L k).comp (ContinuousLinearMap.proj k)) L fun _ _ => rfl)).trans (hw _)

end BVBFV.Kernel
