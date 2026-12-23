/-
A smooth field of a class near a given one.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.FrameMap
import Canon.Lemmas.FloerAnalysis.SpinClass.GradientFlow
import Canon.Lemmas.FloerAnalysis.SpinClass.HomotopyOffFinite
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# A smooth field near a given one

A continuous field without zeros on a closed three-manifold with a smooth frame has a smooth one
of its class whose directions in the frame are nearer than `1 / 2` to its own
(`FloerAnalysis.SpinPairing.exists_smooth_field_near`).
-/

open scoped Manifold ContDiff Topology Uniformity
open Set Filter Function PoleDegree EulerVect FloerAnalysis.SpinClass

noncomputable section

namespace FloerAnalysis.SpinPairing

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- **A smooth field of the class near the given one.** -/
theorem exists_smooth_field_near (he : IsLocalFrameOn (𝓡 3) R3 ∞ e univ)
    {u₀ : ∀ x : M, TangentSpace (𝓡 3) x}
    (hu₀ : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u₀) :
    ∃ (u : ∀ x : M, TangentSpace (𝓡 3) x)
      (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u),
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, R3)) ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M)) ∧
      Manifold.VectorFieldClass.mk u hu = Manifold.VectorFieldClass.mk u₀ hu₀ ∧
      ∀ x, dist (unit (frameMap he x (u₀ x))) (unit (frameMap he x (u x))) < 1 / 2 := by
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact R3 M
  set n : M → ℝ × ℂ := fun x => frameCoord he x (u₀ x)
  have hn : Continuous n := continuous_frameCoord he hu₀.1
  have hn0 : ∀ x, n x ≠ 0 := fun x => frameCoord_ne_zero he (hu₀.2.1 x)
  have hK : IsCompact (range n) := isCompact_range hn
  obtain ⟨V, hV, hVn⟩ := Metric.mem_uniformity_dist.1
    (hK.uniformContinuousAt_of_continuousAt unit (fun v hv => by
      obtain ⟨x, rfl⟩ := hv
      exact (continuous_len.continuousAt.inv₀ (len_pos (hn0 x)).ne').smul continuousAt_id)
      (Metric.dist_mem_uniformity (show (0 : ℝ) < 1 / 2 by norm_num)))
  obtain ⟨d, hd, -⟩ := Continuous.exists_contMDiff_approx (𝓡 3) ⊤ hn
    (ε := fun x => min V (‖n x‖ / 2)) (continuous_const.min (hn.norm.div_const _))
    fun x => lt_min hV (half_pos (norm_pos_iff.2 (hn0 x)))
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (1 - t) • n x + t • d x ≠ 0 := fun t ht x h => by
    have h1 : ‖t • (d x - n x)‖ = ‖n x‖ := by
      rw [show t • (d x - n x) = -n x by
        rw [smul_sub, eq_neg_iff_add_eq_zero, ← h]
        module, norm_neg]
    have h2 := (hd x).trans_le (min_le_right _ _)
    rw [dist_eq_norm] at h2
    rw [norm_smul, Real.norm_of_nonneg ht.1] at h1
    nlinarith [norm_nonneg ((d x : ℝ × ℂ) - n x), ht.2, norm_pos_iff.2 (hn0 x)]
  have hd0 : ∀ x, d x ≠ 0 := fun x h => hseg 1 (right_mem_Icc.2 zero_le_one) x (by simp [h])
  set u : ∀ x : M, TangentSpace (𝓡 3) x := fun x => frameVector e x (d x)
  have hus : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, R3)) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M)) := by
    refine contMDiffOn_univ.1 (ContMDiffOn.sum_section fun i _ =>
      ContMDiffOn.smul_section ?_ (he.contMDiffOn i))
    fin_cases i
    · exact ((ContinuousLinearMap.fst ℝ ℝ ℂ).contMDiff.comp d.contMDiff).contMDiffOn
    · exact ((Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).contMDiff.comp
        d.contMDiff).contMDiffOn
    · exact ((Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).contMDiff.comp
        d.contMDiff).contMDiffOn
  have hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u := by
    refine ⟨hus.continuous, fun x => frameVector_ne_zero he (hd0 x), fun x hx => ?_⟩
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact absurd hx (notMem_empty x)
  refine ⟨u, hu, hus, (Quotient.sound (homologous_of_homotopy_off_finite hu₀ hu finite_empty
    (H := fun t x => frameVector e x ((1 - t) • n x + t • d x))
    (continuousOn_frameVector he continuousOn_snd
      (((continuous_const.sub continuous_fst).smul (hn.comp continuous_snd)).add
        (continuous_fst.smul (d.contMDiff.continuous.comp continuous_snd))).continuousOn)
    (fun t ht x _ => frameVector_ne_zero he (hseg t ht x))
    fun x _ => ⟨by simp [n, frameVector_frameCoord he], by simp [u]⟩)).symm, fun x => ?_⟩
  rw [frameMap_apply, frameMap_apply, frameCoord_frameVector he]
  exact hVn (show dist (n x) (d x) < V by
    rw [dist_comm]; exact (hd x).trans_le (min_le_left _ _)) (mem_range_self x)

end FloerAnalysis.SpinPairing
