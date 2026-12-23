/-
Diffeomorphisms of a surface isotopic to the identity preserve orientation.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.FloerAnalysis.SurfaceJacobian

/-!
# Orientation along a diffeotopy

The determinant of the derivative of a smooth family of diffeomorphisms of a Riemann surface,
read in charts, depends continuously on the time and never vanishes, so its sign is constant.

## Main results

* `FarFloer.Signs.isOrientationPreservingOn_of_diffeotopy`: a family that starts at the identity
  preserves orientation.
-/

open Set Filter Function FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Signs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **The members of a diffeotopy from the identity preserve orientation.** -/
theorem isOrientationPreservingOn_of_diffeotopy (Φ : ℝ → S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S)
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × S => Φ p.1 p.2)
    (h0 : ∀ x, Φ 0 x = x) (t : ℝ) : IsOrientationPreservingOn (Φ t) univ := by
  intro x _
  set J : ℝ → ℝ := fun s => (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Φ s) x : ℂ →L[ℝ] ℂ).det
  -- the sign is locally constant
  have hloc : ∀ s₀, ∀ᶠ s in 𝓝 s₀, (0 < J s ↔ 0 < J s₀) := fun s₀ => by
    set φ := chartAt ℂ x with hφ
    set ψ := chartAt ℂ (Φ s₀ x) with hψ
    set F : ℝ × ℂ → ℂ := fun p => ψ (Φ p.1 (φ.symm p.2)) with hF
    have hx : x ∈ φ.source := mem_chart_source ℂ x
    have hsm : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℂ) ∞ F (s₀, φ x) := by
      have hg : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℂ) ∞ (fun p : ℝ × ℂ => Φ p.1 (φ.symm p.2))
          (s₀, φ x) :=
        hΦ.contMDiffAt.comp _ ((contDiff_fst.contMDiff.contMDiffAt).prodMk
          (((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ))).contMDiffAt
            (φ.open_target.mem_nhds (φ.map_source hx))).comp (s₀, φ x)
            contDiff_snd.contMDiff.contMDiffAt))
      refine ContMDiffAt.comp (g := ψ) (s₀, φ x) ?_ hg
      refine (contMDiffOn_chart (I := 𝓘(ℝ, ℂ))).contMDiffAt (ψ.open_source.mem_nhds ?_)
      rw [φ.left_inv hx]
      exact mem_chart_source ℂ _
    have hFc : ContDiffAt ℝ ∞ F (s₀, φ x) := hsm.contDiffAt
    set K : ℝ → ℝ := fun s => ((fderiv ℝ F (s, φ x)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)).det
    have hK : ContinuousAt K s₀ := by
      refine ContinuousLinearMap.continuous_det.continuousAt.comp
        (f := fun s => (fderiv ℝ F (s, φ x)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) ?_
      exact ((hFc.continuousAt_fderiv (by simp)).comp (f := fun s => (s, φ x))
        (continuous_id.prodMk continuous_const).continuousAt).clm_comp continuousAt_const
    have hd : ∀ᶠ s in 𝓝 s₀, DifferentiableAt ℝ F (s, φ x) :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually
        (p := fun q => DifferentiableAt ℝ F q)
        (((hFc.of_le (m := 1) (by simp)).eventually (by simp)).mono
          fun _ h => h.differentiableAt (by simp))
    have hsrc : ∀ᶠ s in 𝓝 s₀, Φ s x ∈ ψ.source :=
      (hΦ.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt.eventually_mem
        (ψ.open_source.mem_nhds (mem_chart_source ℂ _))
    have hKJ : ∀ᶠ s in 𝓝 s₀, ∃ c : ℝ, 0 < c ∧ K s = c * J s := by
      filter_upwards [hd, hsrc] with s hds hs
      have hline : HasFDerivAt (fun z => F (s, z))
          ((fderiv ℝ F (s, φ x)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) (φ x) :=
        hds.hasFDerivAt.comp (φ x) (hasFDerivAt_prodMk_right s (φ x))
      have hφs : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (φ x) :=
        mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x) (φ.map_source hx)
      have hΦs : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Φ s) (φ.symm (φ x)) :=
        (Φ s).mdifferentiable (by simp) _
      have hψd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ ((Φ s ∘ φ.symm) (φ x)) := by
        rw [comp_apply, φ.left_inv hx]
        exact mdifferentiableAt_atlas (chart_mem_atlas ℂ _) hs
      have hprod := det_mfderiv_comp hψd (hΦs.comp _ hφs)
      rw [det_mfderiv_comp hΦs hφs, mfderiv_eq_fderiv, comp_apply, φ.left_inv hx] at hprod
      have h1 := det_mfderiv_chartAt_pos hs
      have h2 := det_mfderiv_chartAt_symm_pos (φ.map_source hx)
      refine ⟨_, mul_pos h1 h2, ?_⟩
      show ((fderiv ℝ F (s, φ x)).comp _).det = _
      rw [← hline.fderiv]
      exact hprod.trans (by simp only [J]; ring)
    obtain ⟨c₀, hc₀, hK₀⟩ := hKJ.self_of_nhds
    have hJ₀ : J s₀ ≠ 0 := MOV.det_mfderiv_ne_zero (Φ s₀) x
    rcases hJ₀.lt_or_gt with h | h
    · filter_upwards [hKJ, hK.eventually (eventually_lt_nhds (show K s₀ < 0 from hK₀ ▸
        mul_neg_of_pos_of_neg hc₀ h))] with s ⟨c, hc, hs⟩ hneg
      exact iff_of_false (fun hJ => lt_irrefl _ ((mul_pos hc hJ).trans (hs ▸ hneg))) h.asymm
    · filter_upwards [hKJ, hK.eventually (eventually_gt_nhds (show 0 < K s₀ from hK₀ ▸
        mul_pos hc₀ h))] with s ⟨c, hc, hs⟩ hpos
      exact iff_of_true (pos_of_mul_pos_right (hs ▸ hpos) hc.le) h
  have hcl : IsClopen {s | 0 < J s} := by
    refine ⟨⟨isOpen_iff_mem_nhds.2 fun s hs => ?_⟩, isOpen_iff_mem_nhds.2 fun s hs => ?_⟩
    · exact (hloc s).mono fun r hr h => hs (hr.1 h)
    · exact (hloc s).mono fun r hr => hr.2 hs
  have h00 : (0 : ℝ) ∈ {s | 0 < J s} := by
    show 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Φ 0) x : ℂ →L[ℝ] ℂ).det
    rw [show (⇑(Φ 0) : S → S) = id from funext h0, mfderiv_id]
    exact zero_lt_one.trans_eq LinearMap.det_id.symm
  exact (hcl.eq_univ ⟨0, h00⟩).ge (mem_univ t)

end FarFloer.Signs

end
