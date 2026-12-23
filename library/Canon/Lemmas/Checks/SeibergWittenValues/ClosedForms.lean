/-
The weakly closed two-forms that perturb the Seiberg-Witten equations are the closed ones.
-/
import Canon.Lemmas.Manifold.DifferentialForm.ApplyFields
import Canon.Lemmas.Manifold.DifferentialForm.FunctionWedge
import Canon.Lemmas.Manifold.Divergence.Frame
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.Manifold.Integral.FrameVolumeIntegrable
import Canon.Lemmas.Manifold.Integral.InteriorStokes
import Canon.SeibergWitten.Count
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.LinearAlgebra.Determinant

/-!
# Closed two-forms of Sobolev class

The perturbations of the Seiberg-Witten equations are closed two-forms of a Sobolev class `L²_k`,
where closed is meant in the weak sense.  On a closed oriented three-manifold with a frame a smooth
two-form belongs to them, for every `k`, exactly when its exterior derivative vanishes.

## Main results

* `Checks.SeibergWittenValues.mem_closedTwoForms_iff_extDeriv_eq_zero`
-/

open Set MeasureTheory Manifold Module SeibergWitten
open scoped Manifold ContDiff

namespace Checks.SeibergWittenValues

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- The value of the exterior derivative of a smooth two-form on a frame is continuous. -/
theorem continuous_extDeriv_apply_frame (o : Manifold.Orientation I M)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hη : IsSmoothForm I η) :
    Continuous fun x => Manifold.extDeriv I η x ![e 0 x, e 1 x, e 2 x] := by
  refine (continuous_apply_frame I o he (finCongr finrank_euclideanSpace_fin.symm) ho
    hη.extDeriv.continuousInCharts finrank_euclideanSpace_fin.symm).congr fun x => ?_
  show Manifold.extDeriv I η x _ = _
  congr 1
  funext i
  fin_cases i <;> rfl

/-- **Stokes' theorem** for the product of a function and a two-form, read in a frame. -/
theorem integral_sum_frameDeriv_mul (o : Manifold.Orientation I M)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hη : IsSmoothForm I η) {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) ∞ w) :
    ∫ x, ∑ i : Fin 3, frameDeriv e i w x * η x ![e (i + 1) x, e (i + 2) x] ∂frameVolume e =
      -∫ x, w x * Manifold.extDeriv I η x ![e 0 x, e 1 x, e 2 x] ∂frameVolume e := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have := isLocallyFiniteMeasure_frameVolume he
  have hfr : ∀ i, ContMDiff I I.tangent ∞ (fun x => (⟨x, e i x⟩ : TangentBundle I M)) :=
    fun i => contMDiffOn_univ.1 (he.contMDiffOn i)
  have hs : IsSmoothForm I fun x => w x • η x := hη.fun_smul hw
  -- the exterior derivative of the product has integral zero
  have h0 : integral I o (Manifold.extDeriv I fun x => w x • η x) = 0 :=
    integral_extDeriv_eq_zero_of_forall_mem_interior o hE.symm hs fun c x hx => by
      rw [(isOpen_extChartAt_target_of_boundaryless c).interior_eq]
      exact (extChartAt I c).map_source hx.1
  rw [integral_eq_integral_frameVolume_three I o he ho hs.extDeriv.continuousInCharts] at h0
  have hval : ∀ x, Manifold.extDeriv I (fun x => w x • η x) x ![e 0 x, e 1 x, e 2 x] =
      ∑ i : Fin 3, frameDeriv e i w x * η x ![e (i + 1) x, e (i + 2) x] +
        w x * Manifold.extDeriv I η x ![e 0 x, e 1 x, e 2 x] := fun x => by
    rw [extDeriv_fun_smul hw hη, Pi.add_apply, ContinuousAlternatingMap.add_apply,
      wedgeOne_mul_apply_frame]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => congrArg (· * _) ?_) rfl
    rw [frameDeriv, ← differential_apply (hw.mdifferentiableAt (by simp))]
    congr 1
    funext j
    fin_cases j
    rfl
  have hc1 : Continuous fun x =>
      ∑ i : Fin 3, frameDeriv e i w x * η x ![e (i + 1) x, e (i + 2) x] :=
    continuous_finsetSum _ fun i _ => (continuous_frameDeriv (hfr i).continuous
      (hw.of_le (by simp)) le_rfl).mul (hη.contMDiff_apply_vectorFields (hfr _) (hfr _)).continuous
  have hc2 : Continuous fun x => w x * Manifold.extDeriv I η x ![e 0 x, e 1 x, e 2 x] :=
    hw.continuous.mul (continuous_extDeriv_apply_frame o he ho hη)
  simp only [hval] at h0
  rw [integral_add (hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))] at h0
  exact eq_neg_of_add_eq_zero_left h0

/-- **Weakly closed means closed.**  A smooth two-form belongs to the closed forms of class `L²_k`,
whatever `k`, exactly when its exterior derivative vanishes. -/
theorem mem_closedTwoForms_iff_extDeriv_eq_zero (o : Manifold.Orientation I M)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hη : IsSmoothForm I η) (k : ℕ) :
    η ∈ closedTwoForms he k ↔ Manifold.extDeriv I η = 0 := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hfr : ∀ i, ContMDiff I I.tangent ∞ (fun x => (⟨x, e i x⟩ : TangentBundle I M)) :=
    fun i => contMDiffOn_univ.1 (he.contMDiffOn i)
  have hc : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => η x ![e i x, e j x] := fun i j =>
    hη.contMDiff_apply_vectorFields (hfr i) (hfr j)
  constructor
  · intro h
    have hg := continuous_extDeriv_apply_frame o he ho hη
    have hae : ∀ᵐ x ∂frameVolume e, Manifold.extDeriv I η x ![e 0 x, e 1 x, e 2 x] = 0 :=
      ae_eq_zero_of_integral_contMDiff_smul_eq_zero I hg.locallyIntegrable fun w hw hcs => by
        have h1 := integral_sum_frameDeriv_mul o he ho hη hw
        rw [(h.2 w hw hcs).2] at h1
        exact neg_eq_zero.1 h1.symm
    have := isOpenPosMeasure_frameVolume he
    have h0 := congrFun ((hg.ae_eq_iff_eq (frameVolume e) continuous_const).1 hae)
    funext x
    refine ContinuousAlternatingMap.toAlternatingMap_injective
      ((AlternatingMap.map_basis_eq_zero_iff (he.toBasisAt (mem_univ x)) _).1 ?_)
    refine (congrArg (Manifold.extDeriv I η x) (funext fun i => ?_)).trans (h0 x)
    rw [he.toBasisAt_coe (mem_univ x) i]
    fin_cases i <;> rfl
  · intro h
    refine ⟨fun i j => memFrameL2Sobolev_of_contMDiff he k (hc i j), fun w hw hcs => ⟨?_, ?_⟩⟩
    · refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
      exact continuous_finsetSum _ fun i _ => (continuous_frameDeriv (hfr i).continuous
        (hw.of_le (by simp)) le_rfl).mul (hc _ _).continuous
    · rw [integral_sum_frameDeriv_mul o he ho hη hw, h]
      simp

end Checks.SeibergWittenValues
