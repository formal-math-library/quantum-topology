import Canon.Lemmas.ComplementaryLemmas.EichlerShimura.LocalConvergence
import Canon.Lemmas.ComplementaryLemmas.EichlerShimura.Projection

/-!
# The gradient with the smallest energy is harmonic

Let `b` be a limit of gradients of functions with constant periods, for the quadratic mean over
`Γ \ ℍ`. If `b` is orthogonal to the gradients of the invariant functions, then it is orthogonal to
the gradients of the functions with compact support in the upper half plane.

## Main results

* `ComplementaryLemmas.EichlerShimura.memLp_hgrad_orbitSum`
* `ComplementaryLemmas.EichlerShimura.integral_mul_conj_hgrad_eq_zero`
-/

open UpperHalfPlane hiding I
open Complex MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate MatrixGroups ENNReal

noncomputable section

namespace ComplementaryLemmas.EichlerShimura

variable {Γ : Subgroup SL(2, ℤ)} {u : SL(2, ℤ) → ℝ} {w φ : ℂ → ℝ} {ν : Measure ℍ}

/-- The hyperbolic gradient of a function with constant periods is continuous. -/
theorem HasPeriods.continuous_hgrad (hw : HasPeriods Γ u w) : Continuous (hgrad w) :=
  (continuous_ofReal.comp UpperHalfPlane.continuous_im).mul
    ((continuousOn_grad isOpen_upperHalfPlaneSet hw.contDiffOn).comp_continuous continuous_coe
      fun z ↦ z.im_pos)

/-- The hyperbolic gradient of a smooth function is continuous. -/
theorem continuous_hgrad (hφ : ContDiff ℝ ∞ φ) : Continuous (hgrad φ) :=
  (continuous_ofReal.comp UpperHalfPlane.continuous_im).mul
    ((continuousOn_univ.1 (continuousOn_grad isOpen_univ hφ.contDiffOn)).comp continuous_coe)

/-- The hyperbolic gradient of a function with compact support has compact support. -/
theorem hasCompactSupport_hgrad (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ upperHalfPlaneSet) :
    HasCompactSupport (hgrad φ) := by
  have hL : IsCompact (UpperHalfPlane.coe ⁻¹' tsupport φ) :=
    (isOpenEmbedding_coe.isInducing.isCompact_preimage_iff (range_coe_eq.symm ▸ hs)).2 hc
  refine HasCompactSupport.intro hL fun z hz ↦ ?_
  rw [hgrad, grad_eq_zero_of_notMem_tsupport hz, mul_zero]

/-- The sum of the translates of a smooth function with compact support has finite energy over the
quotient. -/
theorem memLp_hgrad_orbitSum (hν : IsQuotientMeasure Γ volume ν) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ upperHalfPlaneSet) :
    MemLp (hgrad (orbitSum Γ φ)) 2 ν := by
  have hψ := hasPeriods_orbitSum (Γ := Γ) hφ hc hs
  have hcont := hψ.continuous_hgrad
  set P : ℍ → ℝ≥0∞ := fun z ↦ ‖hgrad (orbitSum Γ φ) z * conj (hgrad φ z)‖ₑ with hP
  have hP' : Measurable P :=
    (hcont.mul (continuous_conj.comp (continuous_hgrad hφ))).enorm.measurable
  refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).2
    ⟨(hcont.norm.pow 2).aestronglyMeasurable, ?_⟩
  calc ∫⁻ z, ‖‖hgrad (orbitSum Γ φ) z‖ ^ 2‖ₑ ∂ν ≤ ∫⁻ z, ∑' γ : Γ, P (γ • z) ∂ν := by
        refine lintegral_mono fun z ↦ ?_
        have h : ‖‖hgrad (orbitSum Γ φ) z‖ ^ 2‖ₑ =
            ‖hgrad (orbitSum Γ φ) z * conj (hgrad (orbitSum Γ φ) z)‖ₑ := by
          rw [mul_conj, normSq_eq_norm_sq, ← enorm_norm (ofReal _), norm_real, enorm_norm]
        rw [h, ← tsum_hgrad_mul_conj hψ hφ hc hs z]
        exact enorm_tsum_le_tsum_enorm
    _ = ∫⁻ z, P z := hν.lintegral_tsum P hP'
    _ < ⊤ := by
        have h := (hcont.mul (continuous_conj.comp
          (continuous_hgrad hφ))).integrable_of_hasCompactSupport (μ := volume)
          ((hasCompactSupport_hgrad hc hs).comp_left (map_zero _)).mul_left
        exact h.2

/-- An integral over the upper half plane of a product with a hyperbolic gradient as an integral for
the Lebesgue measure. -/
theorem integral_im_mul_mul_conj_hgrad (f : ℂ → ℂ) (hs : tsupport φ ⊆ upperHalfPlaneSet) :
    ∫ z : ℍ, z.im * f z * conj (hgrad φ z) = ∫ z, f z * conj (grad φ z) := by
  let F (v : ℂ) : ℂ := (v.im : ℂ) ^ 2 * (f v * conj (grad φ v))
  have h1 (z : ℍ) : z.im * f z * conj (hgrad φ z) = F z := by
    simp only [F, hgrad, map_mul, conj_ofReal, coe_im]
    ring
  refine (integral_congr_ae (ae_of_all _ h1)).trans ((integral_eq_setIntegral F).trans ?_)
  refine Eq.trans (setIntegral_congr_fun isOpen_upperHalfPlaneSet.measurableSet fun z hz ↦ ?_)
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_)
  · have h2 : (z.im : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hz)
    simp only [F, real_smul]
    push_cast
    field_simp
  · rw [grad_eq_zero_of_notMem_tsupport fun h ↦ hz (hs h), map_zero, mul_zero]

/-- A limit of gradients of functions with constant periods that is orthogonal to the gradients of
the invariant functions is orthogonal to the gradients of the functions with compact support. -/
theorem integral_mul_conj_hgrad_eq_zero (hν : IsQuotientMeasure Γ volume ν) {b : ℍ → ℂ}
    (hb : MemLp b 2 ν) (h0 : ∀ φ, HasPeriods Γ 0 φ → MemLp (hgrad φ) 2 ν →
      ∫ z, (b z * conj (hgrad φ z)).re ∂ν = 0) {w : ℕ → ℂ → ℝ}
    (hw : ∀ n, HasPeriods Γ u (w n) ∧ MemLp (hgrad (w n)) 2 ν)
    (hlim : Tendsto (fun n ↦ eLpNorm (hgrad (w n) - b) 2 ν) atTop (𝓝 0)) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ upperHalfPlaneSet) :
    ∫ z : ℍ, b z * conj (hgrad φ z) = 0 := by
  have hφc : Continuous fun z ↦ conj (hgrad φ z) := continuous_conj.comp (continuous_hgrad hφ)
  have hφs : HasCompactSupport fun z ↦ conj (hgrad φ z) :=
    (hasCompactSupport_hgrad hc hs).comp_left (map_zero _)
  have hψ := hasPeriods_orbitSum (Γ := Γ) hφ hc hs
  have hψ2 := memLp_hgrad_orbitSum hν hφ hc hs
  have hψ2' : MemLp (fun z ↦ conj (hgrad (orbitSum Γ φ) z)) 2 ν := hψ2.star
  have h1 := hν.tendsto_integral_mul (fun n ↦ (hw n).2) hb hlim hφc hφs
  have h2 (n : ℕ) : ∫ z : ℍ, hgrad (w n) z * conj (hgrad φ z) =
      ∫ z, hgrad (w n) z * conj (hgrad (orbitSum Γ φ) z) ∂ν := by
    have h := hν.integral_tsum (fun z ↦ hgrad (w n) z * conj (hgrad φ z))
      (((hw n).1.continuous_hgrad.mul hφc).integrable_of_hasCompactSupport hφs.mul_left)
    rw [← h]
    simp only [tsum_hgrad_mul_conj (hw n).1 hφ hc hs]
  have h3 := tendsto_integral_mul (fun n ↦ (hw n).2) hb hlim hψ2'
  have h4 : ∫ z : ℍ, b z * conj (hgrad φ z) = ∫ z, b z * conj (hgrad (orbitSum Γ φ) z) ∂ν :=
    tendsto_nhds_unique h1 (by simpa only [h2] using h3)
  refine Complex.ext ?_ ?_
  · rw [h4]
    refine Eq.trans ?_ (h0 _ hψ hψ2)
    exact (integral_re (hb.integrable_mul (p := 2) (q := 2) hψ2')).symm
  · refine tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp h1)
      (tendsto_const_nhds.congr fun n ↦ ?_)
    have h5 := integral_im_grad_mul_conj_grad isOpen_upperHalfPlaneSet (hw n).1.contDiffOn hφ hc hs
    have h6 := integral_im_mul_mul_conj_hgrad (grad (w n)) hs
    have h7 : Integrable fun z ↦ grad (w n) z * conj (grad φ z) :=
      integrable_mul_of_tsupport_subset
        (continuousOn_grad isOpen_upperHalfPlaneSet (hw n).1.contDiffOn)
        (continuous_conj.comp (continuousOn_univ.1 (continuousOn_grad isOpen_univ hφ.contDiffOn)))
        (hc.mono' ((subset_tsupport _).trans (tsupport_conj_grad_subset φ)))
        ((tsupport_conj_grad_subset φ).trans hs)
    rw [zero_im, ← h5]
    refine (integral_im h7).trans ?_
    rw [← h6]
    rfl

end ComplementaryLemmas.EichlerShimura
