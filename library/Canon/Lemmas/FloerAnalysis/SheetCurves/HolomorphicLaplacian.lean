/-
The Laplacian of functions of holomorphic maps of the plane.
-/
import Canon.Lemmas.FloerAnalysis.REG.EquationCalculus
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.Coordinates
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Functions of holomorphic maps

A holomorphic map `F` of one variable, read as a map of the real plane, is harmonic.  So the
Laplacian of a smooth function `Ψ` of it is at most a multiple of `|F'|²`.  Where the derivative of
`Ψ` vanishes on no complex line, that of `Ψ ∘ F` bounds `|F'|`.

## Main results

* `FloerAnalysis.planeLaplacian_comp`: the Laplacian of a composite.
* `FloerAnalysis.exists_norm_planeLaplacian_comp_le`: the bounds from above.
* `FloerAnalysis.exists_norm_deriv_le`: the bound from below.
-/

open Complex Filter Set Topology

noncomputable section

namespace FloerAnalysis

variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The Laplacian of a composite. -/
theorem planeLaplacian_comp {Ψ : V → W} {f : ℝ × ℝ → V} {z : ℝ × ℝ} (hΨ : ContDiffAt ℝ 2 Ψ (f z))
    (hf : ContDiffAt ℝ 2 f z) :
    planeLaplacian (fun q => Ψ (f q)) z =
      fderiv ℝ (fderiv ℝ Ψ) (f z) (dirDeriv (1, 0) f z) (dirDeriv (1, 0) f z) +
        fderiv ℝ (fderiv ℝ Ψ) (f z) (dirDeriv (0, 1) f z) (dirDeriv (0, 1) f z) +
          fderiv ℝ Ψ (f z) (planeLaplacian f z) := by
  have h (e : ℝ × ℝ) : dirDeriv e (dirDeriv e fun q => Ψ (f q)) z =
      fderiv ℝ (fderiv ℝ Ψ) (f z) (dirDeriv e f z) (dirDeriv e f z) +
        fderiv ℝ Ψ (f z) (dirDeriv e (dirDeriv e f) z) := by
    have hev : dirDeriv e (fun q => Ψ (f q)) =ᶠ[𝓝 z]
        fun q => fderiv ℝ Ψ (f q) (dirDeriv e f q) := by
      filter_upwards [hf.eventually (by simp),
        hf.continuousAt.eventually (hΨ.eventually (by simp))] with q h1 h2
      exact dirDeriv_comp (h2.differentiableAt (by norm_num)) (h1.differentiableAt (by norm_num))
    have hΨ' : DifferentiableAt ℝ (fderiv ℝ Ψ) (f z) :=
      (hΨ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hf' := hf.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
    rw [(dirDeriv_congr hev).eq_of_nhds, dirDeriv_clm_apply (A := fun q => fderiv ℝ Ψ (f q))
      (hΨ'.comp z hf') ((contDiffAt_dirDeriv (m := 1) hf (by norm_num)).differentiableAt
        (by norm_num)), dirDeriv_comp hΨ' hf', add_comm]
  simp only [planeLaplacian, h, map_add]
  abel

/-- The derivatives of a holomorphic map, as a map of the real plane. -/
theorem dirDeriv_comp_equivRealProd {F : ℂ → E} {z : ℝ × ℝ} (e : ℝ × ℝ)
    (hF : DifferentiableAt ℂ F (equivRealProdCLM.symm z)) :
    dirDeriv e (fun q => F (equivRealProdCLM.symm q)) z =
      equivRealProdCLM.symm e • deriv F (equivRealProdCLM.symm z) := by
  have h := (hF.hasFDerivAt.restrictScalars ℝ).comp z equivRealProdCLM.symm.hasFDerivAt
  refine (congrArg (fun A => A e) h.fderiv).trans ?_
  simp

/-- A holomorphic map is harmonic. -/
theorem planeLaplacian_comp_equivRealProd [CompleteSpace E] {F : ℂ → E} {z : ℝ × ℝ}
    (hF : ∀ᶠ ζ in 𝓝 (equivRealProdCLM.symm z), DifferentiableAt ℂ F ζ) :
    planeLaplacian (fun q => F (equivRealProdCLM.symm q)) z = 0 := by
  have hF' : ∀ᶠ ζ in 𝓝 (equivRealProdCLM.symm z), DifferentiableAt ℂ (deriv F) ζ :=
    (analyticAt_iff_eventually_differentiableAt.2 hF).deriv.eventually_analyticAt.mono
      fun ζ h => h.differentiableAt
  have h (e : ℝ × ℝ) : dirDeriv e (dirDeriv e fun q => F (equivRealProdCLM.symm q)) z =
      equivRealProdCLM.symm e • equivRealProdCLM.symm e •
        deriv (deriv F) (equivRealProdCLM.symm z) := by
    have hev : dirDeriv e (fun q => F (equivRealProdCLM.symm q)) =ᶠ[𝓝 z]
        fun q => (equivRealProdCLM.symm e • fun ζ => deriv F ζ) (equivRealProdCLM.symm q) :=
      (equivRealProdCLM.symm.continuous.continuousAt.eventually hF).mono fun q hq =>
        dirDeriv_comp_equivRealProd e hq
    rw [(dirDeriv_congr hev).eq_of_nhds, dirDeriv_comp_equivRealProd e
      (hF'.self_of_nhds.const_smul _), deriv_const_smul _ hF'.self_of_nhds]
  rw [planeLaplacian, h, h]
  simp [equivRealProdCLM_symm_apply, smul_smul]

/-- On a compact set the first derivatives of a function of a holomorphic map are bounded by the
derivative of the map, and its Laplacian by the square. -/
theorem exists_norm_planeLaplacian_comp_le [CompleteSpace E] {Ψ : E → V} {O K : Set E}
    (hO : IsOpen O) (hΨ : ContDiffOn ℝ 2 Ψ O) (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ C ≥ 0, ∀ (F : ℂ → E) (z : ℝ × ℝ),
      (∀ᶠ ζ in 𝓝 (equivRealProdCLM.symm z), DifferentiableAt ℂ F ζ) →
        F (equivRealProdCLM.symm z) ∈ K →
          ContDiffAt ℝ 2 (fun q => Ψ (F (equivRealProdCLM.symm q))) z ∧
          ‖fderiv ℝ (fun q => Ψ (F (equivRealProdCLM.symm q))) z‖ ≤
            C * ‖deriv F (equivRealProdCLM.symm z)‖ ∧
          ‖planeLaplacian (fun q => Ψ (F (equivRealProdCLM.symm q))) z‖ ≤
            C * ‖deriv F (equivRealProdCLM.symm z)‖ ^ 2 := by
  obtain ⟨C₁, h1⟩ := hK.exists_bound_of_continuousOn
    ((hΨ.continuousOn_fderiv_of_isOpen hO (by norm_num)).mono hKO)
  obtain ⟨C₂, h2⟩ := hK.exists_bound_of_continuousOn
    (((hΨ.fderiv_of_isOpen hO (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen hO
      le_rfl).mono hKO)
  refine ⟨2 * max (max C₁ C₂) 0, by positivity, fun F z hF hz => ?_⟩
  set M := max (max C₁ C₂) 0
  set D := deriv F (equivRealProdCLM.symm z)
  have hΨz : ContDiffAt ℝ 2 Ψ (F (equivRealProdCLM.symm z)) :=
    hΨ.contDiffAt (hO.mem_nhds (hKO hz))
  have hFz : ContDiffAt ℝ 2 (fun q => F (equivRealProdCLM.symm q)) z :=
    ((analyticAt_iff_eventually_differentiableAt.2 hF).contDiffAt.restrict_scalars ℝ).comp z
      equivRealProdCLM.symm.contDiff.contDiffAt
  have hd (e : ℝ × ℝ) (he : ‖equivRealProdCLM.symm e‖ = 1) :
      ‖dirDeriv e (fun q => F (equivRealProdCLM.symm q)) z‖ = ‖D‖ := by
    rw [dirDeriv_comp_equivRealProd e hF.self_of_nhds, norm_smul, he, one_mul]
  have h10 := hd (1, 0) (by simp [equivRealProdCLM_symm_apply])
  have h01 := hd (0, 1) (by simp [equivRealProdCLM_symm_apply])
  have hM1 : ‖fderiv ℝ Ψ (F (equivRealProdCLM.symm z))‖ ≤ M :=
    (h1 _ hz).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hM2 : ‖fderiv ℝ (fderiv ℝ Ψ) (F (equivRealProdCLM.symm z))‖ ≤ M :=
    (h2 _ hz).trans ((le_max_right _ _).trans (le_max_left _ _))
  refine ⟨hΨz.comp z hFz, ?_, ?_⟩
  · have h (e : ℝ × ℝ) (he : ‖dirDeriv e (fun q => F (equivRealProdCLM.symm q)) z‖ = ‖D‖) :
        ‖dirDeriv e (fun q => Ψ (F (equivRealProdCLM.symm q))) z‖ ≤ M * ‖D‖ := by
      rw [dirDeriv_comp (f := fun q => F (equivRealProdCLM.symm q))
        (hΨz.differentiableAt (by norm_num)) (hFz.differentiableAt (by norm_num)), ← he]
      exact ContinuousLinearMap.le_of_opNorm_le _ hM1 _
    refine (norm_fderiv_le_dirDeriv _ _).trans ((add_le_add (h _ ?_) (h _ ?_)).trans_eq ?_)
    all_goals first | exact h10 | exact h01 | ring
  · rw [planeLaplacian_comp (f := fun q => F (equivRealProdCLM.symm q)) hΨz hFz,
      planeLaplacian_comp_equivRealProd hF, map_zero, add_zero]
    have h (w : E) (hw : ‖w‖ = ‖D‖) :
        ‖fderiv ℝ (fderiv ℝ Ψ) (F (equivRealProdCLM.symm z)) w w‖ ≤ M * ‖D‖ ^ 2 := by
      refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
      rw [hw, mul_assoc, ← pow_two]
      gcongr
    exact (norm_add_le _ _).trans ((add_le_add (h _ h10) (h _ h01)).trans_eq (by ring))

/-- Where the derivative of a function vanishes on no complex line, it bounds the derivatives of
holomorphic maps. -/
theorem exists_norm_deriv_le [FiniteDimensional ℂ E] {h : E → W} {y₀ : E}
    (hh : ContDiffAt ℝ 2 h y₀)
    (h0 : ∀ w, fderiv ℝ h y₀ w = 0 → fderiv ℝ h y₀ (I • w) = 0 → w = 0) :
    ∃ c ≥ 0, ∀ᶠ y in 𝓝 y₀, ∀ (F : ℂ → E) (z : ℝ × ℝ),
      DifferentiableAt ℂ F (equivRealProdCLM.symm z) → F (equivRealProdCLM.symm z) = y →
        ‖deriv F (equivRealProdCLM.symm z)‖ ≤
          c * ‖fderiv ℝ (fun q => h (F (equivRealProdCLM.symm q))) z‖ := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  obtain ⟨O, hO, hOo, hO0⟩ := eventually_nhds_iff.1 (hh.eventually (by simp))
  have hc : ContinuousOn (fderiv ℝ h) O :=
    ContDiffOn.continuousOn_fderiv_of_isOpen (fun y hy => (hO y hy).contDiffWithinAt) hOo
      (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  obtain ⟨c, hc0, hcb⟩ := TorusChart.exists_pos_lower_bound (P := Unit) isCompact_univ hOo hO0
    (q := fun p w => ‖fderiv ℝ h p.2 w‖ + ‖fderiv ℝ h p.2 (I • w)‖) one_ne_zero
    (((hc.comp (by fun_prop) fun p hp => hp.1.2).clm_apply continuous_snd.continuousOn).norm.add
      ((hc.comp (by fun_prop) fun p hp => hp.1.2).clm_apply
        (continuous_snd.const_smul I).continuousOn).norm)
    (fun p w t ht => by simp [smul_comm I t, norm_smul, abs_of_nonneg ht, mul_add])
    (fun _ _ w hw => by
      by_contra hle
      have h1 := norm_nonneg (fderiv ℝ h y₀ w)
      have h2 := norm_nonneg (fderiv ℝ h y₀ (I • w))
      exact hw (h0 w (norm_eq_zero.1 (by linarith)) (norm_eq_zero.1 (by linarith))))
  refine ⟨c⁻¹ * 2, by positivity, hcb.mono fun y hy F z hF hFy => ?_⟩
  subst hFy
  set D := deriv F (equivRealProdCLM.symm z)
  have h1 (e : ℝ × ℝ) (he : ‖e‖ ≤ 1) :
      ‖fderiv ℝ h (F (equivRealProdCLM.symm z)) (equivRealProdCLM.symm e • D)‖ ≤
        ‖fderiv ℝ (fun q => h (F (equivRealProdCLM.symm q))) z‖ := by
    rw [← dirDeriv_comp_equivRealProd e hF, ← dirDeriv_comp
      (f := fun q => F (equivRealProdCLM.symm q)) ((hO _ hy.1).differentiableAt (by norm_num))
      ((hF.restrictScalars ℝ).comp z equivRealProdCLM.symm.differentiableAt)]
    exact norm_dirDeriv_le he _ _
  have h2 := h1 (1, 0) norm_basis_fst_le
  have h3 := h1 (0, 1) norm_basis_snd_le
  rw [show equivRealProdCLM.symm (1, 0) = 1 by simp [equivRealProdCLM_symm_apply], one_smul] at h2
  rw [show equivRealProdCLM.symm (0, 1) = I by simp [equivRealProdCLM_symm_apply]] at h3
  have h4 := hy.2 () (mem_univ _) D
  rw [mul_assoc, inv_mul_eq_div, le_div_iff₀ hc0, mul_comm]
  linarith [pow_one ‖D‖ ▸ h4]

end FloerAnalysis
