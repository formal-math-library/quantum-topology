/-
The coordinates of a continuous field in a smooth frame are continuous.
-/
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Coordinates of a continuous field

On a three-manifold the coordinates of a continuous vector field in a smooth global frame are
continuous functions.  This is apart from the existence of Chern pairings, so that the spin
classes of frames do not need that.

## Main results

* `FloerAnalysis.SpinAdmissible.continuous_frame_coeff`.
-/

open scoped Manifold ContDiff Topology
open Set Module

noncomputable section

namespace FloerAnalysis.SpinAdmissible

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- The coordinates of a continuous field in a smooth frame are continuous. -/
theorem continuous_frame_coeff (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {u : (x : M) → TangentSpace (𝓡 3) x}
    (hu : Continuous fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M)) (j : Fin 3) :
    Continuous fun x => he.coeff j x (u x) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  set t := trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3) (M := M)) x₀ with ht
  have hx₀ : x₀ ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have hsec : ∀ {v : (x : M) → TangentSpace (𝓡 3) x},
      Continuous (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) M)) →
        ContinuousAt (fun y => (t ⟨y, v y⟩).2) x₀ := fun {v} hv =>
    (ContinuousAt.comp (f := fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) M))
      (t.continuousAt (t.mem_source.2 hx₀)) hv.continuousAt).snd
  have hW : ∀ i, ContinuousAt (fun y => (t ⟨y, e i y⟩).2) x₀ := fun i =>
    hsec (continuousOn_univ.1 (he.contMDiffOn i).continuousOn)
  let A : M → (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun y =>
    ∑ i, (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ).smulRight (t ⟨y, e i y⟩).2
  have hA : ContinuousAt A x₀ := tendsto_finsetSum _ fun i _ =>
    (((ContinuousLinearMap.smulRightL ℝ (Fin 3 → ℝ) (EuclideanSpace ℝ (Fin 3))
      (ContinuousLinearMap.proj i)).continuous.continuousAt).comp (hW i))
  let eqv : ∀ y, y ∈ t.baseSet → (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := fun y hy =>
    (((he.toBasisAt (mem_univ y)).equivFun.symm).trans
      (t.continuousLinearEquivAt ℝ y hy).toLinearEquiv).toContinuousLinearEquiv
  have hAeq : ∀ y hy, A y = (eqv y hy : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)) := by
    intro y hy
    ext1 c
    show _ = t.continuousLinearEquivAt ℝ y hy ((he.toBasisAt (mem_univ y)).equivFun.symm c)
    simp [A, Basis.equivFun_symm_apply, _root_.sum_apply]
  have hinv : ContinuousAt (fun y => ContinuousLinearMap.inverse (A y)) x₀ := by
    refine ContinuousAt.comp (g := ContinuousLinearMap.inverse) ?_ hA
    rw [hAeq x₀ hx₀]
    exact (contDiffAt_map_inverse (n := 1) _).continuousAt
  refine (((continuous_apply j).continuousAt).comp (hinv.clm_apply (hsec hu))).congr ?_
  filter_upwards [t.open_baseSet.mem_nhds hx₀] with y hy
  show ContinuousLinearMap.inverse (A y) (t ⟨y, u y⟩).2 j = _
  rw [hAeq y hy, ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe]
  suffices h : (eqv y hy).symm (t ⟨y, u y⟩).2 = fun i => he.coeff i y (u y) from congrFun h j
  rw [ContinuousLinearEquiv.symm_apply_eq]
  show _ = t.continuousLinearEquivAt ℝ y hy ((he.toBasisAt (mem_univ y)).equivFun.symm
    fun i => he.coeff i y (u y))
  rw [Basis.equivFun_symm_apply]
  simp only [IsLocalFrameOn.toBasisAt_coe, ← he.coeff_sum_eq u (mem_univ y)]
  rfl

end FloerAnalysis.SpinAdmissible

end
