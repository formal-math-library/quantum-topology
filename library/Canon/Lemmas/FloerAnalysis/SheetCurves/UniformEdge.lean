/-
Holomorphic maps near a totally real set are uniformly continuous along edges in the set.
-/
import Canon.Lemmas.FloerAnalysis.SheetCurves.TotallyRealSet

/-!
# Uniform continuity along the edges

By the gradient bounds at a totally real set, a holomorphic map of a half strip that stays near such
a compact set is uniformly continuous along an edge that it maps to the set.

## Main result

* `FloerAnalysis.IsTotallyRealSet.exists_uniformContinuousOn`
-/

open Complex Filter Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace FloerAnalysis

variable {E W V X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
  [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X]

/-- A holomorphic map of a square near a compact totally real set is Lipschitz along an edge in the
set. -/
theorem IsTotallyRealSet.exists_norm_sub_le {T : Set X} (hT : IsTotallyRealSet E W T)
    (hc : IsCompact T) {e : X → V} (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) 2 e) :
    ∃ N, IsOpen N ∧ T ⊆ N ∧ ∀ (v : ℂ → X) (t : ℝ),
      ContinuousOn v (Icc 0 1 ×ℂ Icc (t - 1) (t + 1)) →
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, E) v (Ioo 0 1 ×ℂ Ioo (t - 1) (t + 1)) →
      (∀ s ∈ Icc (t - 1) (t + 1), v (s * I) ∈ T) →
      (∀ ζ ∈ Icc 0 1 ×ℂ Icc (t - 1) (t + 1), v ζ ∈ N) →
        ∀ s ∈ Icc (t - 1 / 4) (t + 1 / 4), ‖e (v (s * I)) - e (v (t * I))‖ ≤ 2 * |s - t| := by
  obtain ⟨N, hNo, hTN, hN⟩ := hT.exists_gradient_bound hc he one_pos
  refine ⟨N, hNo, hTN, fun v t hv hvd h0 hvN s hs => ?_⟩
  have ho : IsOpen (Ioo (0 : ℝ) 1 ×ℂ Ioo (t - 1) (t + 1)) := isOpen_Ioo.reProdIm isOpen_Ioo
  have hgrad := hN v t (1 / 2) (by norm_num) (by norm_num) (fun z hz => ?_) (fun s hs => ?_)
  · have hcl : closure (Ioo (0 : ℝ) (1 / 2 / 2) ×ˢ Ioo (t - 1 / 2 / 2) (t + 1 / 2 / 2)) =
        Icc 0 (1 / 2 / 2) ×ˢ Icc (t - 1 / 2 / 2) (t + 1 / 2 / 2) := by
      rw [closure_prod_eq, closure_Ioo (by norm_num), closure_Ioo (by linarith)]
    have hlip : LipschitzOnWith 2 (fun q => e (v (equivRealProdCLM.symm q)))
        (closure (Ioo (0 : ℝ) (1 / 2 / 2) ×ˢ Ioo (t - 1 / 2 / 2) (t + 1 / 2 / 2))) := by
      refine LipschitzOnWith.closure ?_ (((convex_Ioo _ _).prod
        (convex_Ioo _ _)).lipschitzOnWith_of_nnnorm_fderiv_le (fun z hz => (hgrad z hz).1)
          fun z hz => NNReal.coe_le_coe.1 ((hgrad z hz).2.trans_eq (by norm_num)))
      rw [hcl]
      refine he.continuous.comp_continuousOn
        (hv.comp equivRealProdCLM.symm.continuous.continuousOn fun z hz => ?_)
      simp only [mem_reProdIm, equivRealProdCLM_symm_apply_re, equivRealProdCLM_symm_apply_im]
      exact ⟨⟨hz.1.1, by linarith [hz.1.2]⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩
    rw [hcl] at hlip
    have h1 := hlip.dist_le_mul (0, s) ⟨by norm_num, by linarith [hs.1], by linarith [hs.2]⟩ (0, t)
      ⟨by norm_num, by linarith, by linarith⟩
    simpa [Prod.dist_eq, Real.dist_eq, equivRealProdCLM_symm_apply, dist_eq_norm] using h1
  · have h1 : equivRealProdCLM.symm z ∈ Ioo (0 : ℝ) 1 ×ℂ Ioo (t - 1) (t + 1) := by
      simp only [mem_reProdIm, equivRealProdCLM_symm_apply_re, equivRealProdCLM_symm_apply_im]
      exact ⟨⟨hz.1.1, by linarith [hz.1.2]⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩
    exact ⟨hvN _ ⟨Ioo_subset_Icc_self h1.1, Ioo_subset_Icc_self h1.2⟩,
      eventually_of_mem (ho.mem_nhds h1) fun ζ hζ => hvd.mdifferentiableAt (ho.mem_nhds hζ)⟩
  · have h1 : equivRealProdCLM.symm (0, s) = s * I := by simp [equivRealProdCLM_symm_apply]
    have h2 : s ∈ Ioo (t - 1) (t + 1) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [h1]
    refine Tendsto.mono_right ?_ (nhds_le_nhdsSet (h0 s (Ioo_subset_Icc_self h2)))
    have h3 : s * I ∈ Icc (0 : ℝ) 1 ×ℂ Icc (t - 1) (t + 1) := by
      simpa [mem_reProdIm] using Ioo_subset_Icc_self h2
    refine (hv _ h3).mono_of_mem_nhdsWithin ?_
    have h4 : IsOpen (Iio (1 : ℝ) ×ℂ Ioo (t - 1) (t + 1)) := isOpen_Iio.reProdIm isOpen_Ioo
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (h4.mem_nhds
      (x := s * I) (by simpa [mem_reProdIm] using h2))] with ζ h5 h6
    exact ⟨⟨le_of_lt h5, le_of_lt h6.1⟩, Ioo_subset_Icc_self h6.2⟩

/-- A holomorphic map of a half strip near a compact totally real set is uniformly continuous along
an edge in the set. -/
theorem IsTotallyRealSet.exists_uniformContinuousOn {T : Set X} (hT : IsTotallyRealSet E W T)
    (hc : IsCompact T) {e : X → V} (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) 2 e) :
    ∃ N, IsOpen N ∧ T ⊆ N ∧ ∀ (v : ℂ → X) (R : ℝ), ContinuousOn v (Icc 0 1 ×ℂ Ici R) →
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, E) v (Ioo 0 1 ×ℂ Ioi R) → MapsTo v (Icc 0 1 ×ℂ Ici R) N →
        ((∀ t ≥ R, v (t * I) ∈ T) →
          UniformContinuousOn (fun t : ℝ => e (v (t * I))) (Ici (R + 1))) ∧
        ((∀ t ≥ R, v (1 + t * I) ∈ T) →
          UniformContinuousOn (fun t : ℝ => e (v (1 + t * I))) (Ici (R + 1))) := by
  obtain ⟨N, hNo, hTN, hN⟩ := hT.exists_norm_sub_le hc he
  refine ⟨N, hNo, hTN, fun v R hv hvd hvN => ?_⟩
  have huc {u : ℝ → V} (hu : ∀ t ≥ R + 1, ∀ s ∈ Icc (t - 1 / 4) (t + 1 / 4),
      ‖u s - u t‖ ≤ 2 * |s - t|) : UniformContinuousOn u (Ici (R + 1)) := by
    refine Metric.uniformContinuousOn_iff.2 fun ε hε => ⟨min (1 / 4) (ε / 2), by positivity,
      fun s hs t ht hst => ?_⟩
    rw [Real.dist_eq, lt_min_iff] at hst
    have h1 := abs_lt.1 hst.1
    rw [dist_eq_norm]
    exact (hu t ht s ⟨by linarith, by linarith⟩).trans_lt (by linarith)
  refine ⟨fun h => huc fun t ht => hN v t (hv.mono fun ζ hζ => ⟨hζ.1, ?_⟩)
    (hvd.mono fun ζ hζ => ⟨hζ.1, ?_⟩) (fun s hs => h s (by linarith [hs.1]))
      fun ζ hζ => hvN ⟨hζ.1, ?_⟩, fun h => huc fun t ht s hs => ?_⟩
  · exact le_trans (by linarith) hζ.2.1
  · exact lt_of_le_of_lt (by linarith) hζ.2.1
  · exact le_trans (by linarith) hζ.2.1
  · have hcl {ζ : ℂ} (hζ : ζ ∈ Icc 0 1 ×ℂ Icc (t - 1) (t + 1)) :
        1 + 2 * t * I - ζ ∈ Icc 0 1 ×ℂ Ici R := by
      have h1 := hζ.2.2
      refine ⟨by simpa using ⟨hζ.1.2, hζ.1.1⟩, ?_⟩
      show R ≤ (1 + 2 * t * I - ζ).im
      simp
      linarith
    have hop {ζ : ℂ} (hζ : ζ ∈ Ioo 0 1 ×ℂ Ioo (t - 1) (t + 1)) :
        1 + 2 * t * I - ζ ∈ Ioo 0 1 ×ℂ Ioi R := by
      have h1 := hζ.2.2
      refine ⟨by simpa using ⟨hζ.1.2, hζ.1.1⟩, ?_⟩
      show R < (1 + 2 * t * I - ζ).im
      simp
      linarith
    have he (s : ℝ) : (1 + 2 * t * I - s * I : ℂ) = 1 + (2 * t - s : ℝ) * I := by
      push_cast
      ring
    have h1 := hN (fun ζ => v (1 + 2 * t * I - ζ)) t (hv.comp (by fun_prop) fun ζ hζ => hcl hζ)
      (hvd.comp (mdifferentiableOn_iff_differentiableOn.2 (by fun_prop)) fun ζ hζ => hop hζ)
      (fun s hs => he s ▸ h _ (by linarith [hs.2])) (fun ζ hζ => hvN (hcl hζ)) (2 * t - s)
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    simp only [he] at h1
    rwa [sub_sub_cancel, two_mul, add_sub_cancel_right, add_sub_right_comm, add_sub_cancel_right,
      abs_sub_comm] at h1

end FloerAnalysis
