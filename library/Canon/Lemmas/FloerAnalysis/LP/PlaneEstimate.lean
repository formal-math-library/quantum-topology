import Canon.Lemmas.FloerAnalysis.LP.DirectionalAverage
import Canon.Lemmas.FloerAnalysis.LP.Marcinkiewicz
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The `L^p` estimate for the Cauchy-Riemann operator on the plane

The operator taking `f_x + i f_y` to `f_x - i f_y` is bounded in `L^2` and in every `L^(2^(k+1))`,
hence by interpolation in every `L^p` with `2 ≤ p < ∞`.  This gives `‖df‖_p ≤ C ‖f_x + i f_y‖_p`
for smooth maps of compact support on `ℂ`, and on `ℝ × ℝ` with values in `ℂ^d`.
-/

open MeasureTheory FourierTransform SchwartzMap
open scoped ENNReal NNReal ContDiff ComplexConjugate

noncomputable section

namespace FloerAnalysis.LP

/-- The operator with multiplier `conj ξ / ξ` is bounded on test functions in every `L^p`,
`2 ≤ p < ∞`. -/
theorem exists_eLpNorm_conjQuotient_testFunction_le {p : ℝ≥0∞} (hp : 2 ≤ p) (hp' : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ f : ℂ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
      eLpNorm (𝓕 fun ξ : ℂ => conj ξ / ξ * 𝓕⁻ f ξ) p (volume : Measure ℂ) ≤
        C * eLpNorm f p volume := by
  rcases hp.eq_or_lt with rfl | hlt
  · obtain ⟨C, hC⟩ := exists_eLpNorm_conjQuotient_le 0
    refine ⟨C, fun f hf hc => ?_⟩
    have h := hC (hc.toSchwartzMap hf)
    rw [show ⇑(hc.toSchwartzMap hf) = f from rfl] at h
    simpa using h
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, p = ENNReal.ofReal r := ⟨p.toReal, (ENNReal.ofReal_toReal hp').symm⟩
  have hr : 2 < r := (ENNReal.lt_ofReal_iff_toReal_lt ENNReal.ofNat_ne_top).1 hlt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt r (one_lt_two (α := ℝ))
  have hk' : r < 2 ^ (k + 1) := hk.trans_le (pow_le_pow_right₀ one_le_two k.le_succ)
  have e2 : ∀ n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ n) = (2 : ℝ≥0∞) ^ n := fun n => by
    rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  obtain ⟨C₀, hC₀⟩ := exists_eLpNorm_conjQuotient_le 0
  obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_conjQuotient_le k
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_of_interpolate (E := ℂ) (F := ℂ) (μ := (volume : Measure ℂ))
    (ν := (volume : Measure ℂ)) two_pos hr hk' C₀ C₁
  have hm : ∀ ξ : ℂ, ‖conj ξ / ξ‖ ≤ 1 := fun ξ => by
    rw [norm_div, Complex.norm_conj]
    exact div_self_le_one _
  have hint : ∀ g : 𝓢(ℂ, ℂ), Integrable fun ξ : ℂ => conj ξ / ξ * 𝓕⁻ (g : ℂ → ℂ) ξ := fun g => by
    rw [← fourierInv_coe]
    exact (𝓕⁻ g : 𝓢(ℂ, ℂ)).integrable.bdd_mul (Measurable.aestronglyMeasurable (by fun_prop))
      (.of_forall hm)
  refine ⟨C, fun f hf hc => hC (fun g => 𝓕 fun ξ : ℂ => conj ξ / ξ * 𝓕⁻ g ξ)
    (fun g => ContDiff ℝ ∞ g ∧ HasCompactSupport g) ?_ (fun g hg t ht =>
      exists_smooth_split hg.1 hg.2 ht) ?_ ?_ f ⟨hf, hc⟩⟩
  · exact fun g hg => ⟨hg.1.continuous.aestronglyMeasurable,
      (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner
        (hint (hg.2.toSchwartzMap hg.1))).aestronglyMeasurable⟩
  · refine fun g h hg hh => .of_forall fun b => ?_
    let ψ : 𝓢(ℂ, ℂ) := hg.2.toSchwartzMap hg.1
    let χ : 𝓢(ℂ, ℂ) := hh.2.toSchwartzMap hh.1
    show ‖𝓕 (fun ξ => conj ξ / ξ * 𝓕⁻ (⇑(ψ + χ)) ξ) b‖ ≤
      ‖𝓕 (fun ξ => conj ξ / ξ * 𝓕⁻ (⇑ψ) ξ) b‖ + ‖𝓕 (fun ξ => conj ξ / ξ * 𝓕⁻ (⇑χ) ξ) b‖
    have e : (fun ξ : ℂ => conj ξ / ξ * 𝓕⁻ (⇑(ψ + χ)) ξ) =
        (fun ξ => conj ξ / ξ * 𝓕⁻ (⇑ψ) ξ) + fun ξ => conj ξ / ξ * 𝓕⁻ (⇑χ) ξ := by
      simp only [← fourierInv_coe, FourierTransform.fourierInv_add]
      ext ξ
      simp [mul_add]
    have e' := congrFun (VectorFourier.fourierIntegral_add (L := innerₗ ℂ)
      (μ := (volume : Measure ℂ)) Real.continuous_fourierChar continuous_inner (hint ψ) (hint χ)) b
    rw [e]
    exact (le_of_eq (congrArg norm e')).trans (norm_add_le _ _)
  · intro g hg
    have h0 := hC₀ (hg.2.toSchwartzMap hg.1)
    have h1 := hC₁ (hg.2.toSchwartzMap hg.1)
    rw [show ⇑(hg.2.toSchwartzMap hg.1) = g from rfl] at h0 h1
    exact ⟨by simpa using h0, by simpa only [e2] using h1⟩

/-- The derivative of a plane map is bounded by its two Cauchy-Riemann combinations. -/
theorem norm_fderiv_le_add_cr (f : ℂ → ℂ) (z : ℂ) :
    ‖fderiv ℝ f z‖ ≤ ‖fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I‖ +
      ‖fderiv ℝ f z 1 - Complex.I * fderiv ℝ f z Complex.I‖ := by
  set a := fderiv ℝ f z 1
  set b := fderiv ℝ f z Complex.I
  have ha : ‖a‖ ≤ (‖a + Complex.I * b‖ + ‖a - Complex.I * b‖) / 2 := by
    have h := norm_add_le (a + Complex.I * b) (a - Complex.I * b)
    rw [show a + Complex.I * b + (a - Complex.I * b) = 2 * a by ring, norm_mul, Complex.norm_two]
      at h
    linarith
  have hb : ‖b‖ ≤ (‖a + Complex.I * b‖ + ‖a - Complex.I * b‖) / 2 := by
    have h := norm_sub_le (a + Complex.I * b) (a - Complex.I * b)
    rw [show a + Complex.I * b - (a - Complex.I * b) = 2 * Complex.I * b by ring, norm_mul,
      norm_mul, Complex.norm_two, Complex.norm_I, mul_one] at h
    linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  have hdec : fderiv ℝ f z h = h.re • a + h.im • b := by
    have e : h = h.re • (1 : ℂ) + h.im • Complex.I := by
      simp [Complex.real_smul, Complex.re_add_im]
    conv_lhs => rw [e]
    rw [map_add, map_smul, map_smul]
  rw [hdec]
  calc ‖h.re • a + h.im • b‖ ≤ |h.re| * ‖a‖ + |h.im| * ‖b‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        simp
    _ ≤ ‖h‖ * ‖a‖ + ‖h‖ * ‖b‖ := by
        gcongr <;> [exact Complex.abs_re_le_norm h; exact Complex.abs_im_le_norm h]
    _ ≤ _ := by nlinarith [norm_nonneg h]

/-- **The Calderón–Zygmund estimate** on the plane: for `2 ≤ p < ∞` the derivative of a test
function is bounded in `L^p` by `f_x + i f_y`. -/
theorem exists_eLpNorm_fderiv_le {p : ℝ≥0∞} (hp : 2 ≤ p) (hp' : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ f : ℂ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
      eLpNorm (fderiv ℝ f) p volume ≤
        C * eLpNorm (fun z => fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I) p volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_conjQuotient_testFunction_le hp hp'
  refine ⟨1 + C, fun f hf hc => ?_⟩
  set F := fun z => fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I
  set G := fun z => fderiv ℝ f z 1 - Complex.I * fderiv ℝ f z Complex.I
  have hd : ∀ v : ℂ, ContDiff ℝ ∞ fun z => fderiv ℝ f z v := fun v =>
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have hFd : ContDiff ℝ ∞ F := (hd 1).add (contDiff_const.mul (hd _))
  have hFc : HasCompactSupport F :=
    (hc.fderiv_apply (𝕜 := ℝ) 1).add (hc.fderiv_apply (𝕜 := ℝ) Complex.I).mul_left
  have hGc : Continuous G :=
    (hd 1).continuous.sub (continuous_const.mul (hd Complex.I).continuous)
  have hG : eLpNorm G p volume ≤ C * eLpNorm F p volume := by
    refine le_of_eq_of_le (congrArg (eLpNorm · p volume) ?_) (hC F hFd hFc)
    exact (funext fun z => conjQuotient_dbar_eq (hc.toSchwartzMap hf) z).symm
  calc eLpNorm (fderiv ℝ f) p volume
      ≤ eLpNorm (fun z => ‖F z‖ + ‖G z‖) p volume :=
        eLpNorm_mono_real fun z => norm_fderiv_le_add_cr f z
    _ ≤ eLpNorm (fun z => ‖F z‖) p volume + eLpNorm (fun z => ‖G z‖) p volume :=
        eLpNorm_add_le hFd.continuous.aestronglyMeasurable.norm hGc.aestronglyMeasurable.norm
          (one_le_two.trans hp)
    _ ≤ (1 + C : ℝ≥0) * eLpNorm F p volume := by
        rw [eLpNorm_norm, eLpNorm_norm, ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul]
        gcongr

/-- The estimate on `ℝ × ℝ` for maps into `ℂ^d`. -/
theorem exists_eLpNorm_fderiv_le_prod {p : ℝ≥0∞} (hp : 2 ≤ p) (hp' : p ≠ ⊤) (d : ℕ) :
    ∃ C : ℝ≥0, ∀ f : ℝ × ℝ → Fin d → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
      eLpNorm (fderiv ℝ f) p volume ≤
        C * eLpNorm (fun x => fderiv ℝ f x (1, 0) + Complex.I • fderiv ℝ f x (0, 1)) p volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_fderiv_le hp hp'
  set e : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM with he
  have hmp : MeasurePreserving e (volume : Measure ℂ) volume :=
    Complex.volume_preserving_equiv_real_prod
  set K : ℝ≥0 := ‖(e.symm : ℝ × ℝ →L[ℝ] ℂ)‖₊ with hK
  refine ⟨d * (K * C), fun f hf hc => ?_⟩
  set π' : Fin d → (Fin d → ℂ) →L[ℝ] ℂ := fun j => ContinuousLinearMap.proj j
  set g : Fin d → ℂ → ℂ := fun j z => f (e z) j with hg
  set F := fun x => fderiv ℝ f x (1, 0) + Complex.I • fderiv ℝ f x (0, 1) with hF
  have hfd : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hFc : Continuous F :=
    (hfd.clm_apply continuous_const).add ((hfd.clm_apply continuous_const).const_smul Complex.I)
  have hgd : ∀ j z, fderiv ℝ (g j) z = (π' j).comp ((fderiv ℝ f (e z)).comp (e : ℂ →L[ℝ] ℝ × ℝ)) := fun j z =>
    (((π' j).hasFDerivAt).comp z ((hf.differentiable (by simp) (e z)).hasFDerivAt.comp z
      e.hasFDerivAt)).fderiv
  have hgF : ∀ j, (fun z => fderiv ℝ (g j) z 1 + Complex.I * fderiv ℝ (g j) z Complex.I) =
      fun z => π' j (F (e z)) := fun j => by
    ext z
    simp [hgd, hF, he, π', Complex.equivRealProdCLM_apply]
  have hj : ∀ j, eLpNorm (fun x => ‖(π' j).comp (fderiv ℝ f x)‖) p volume ≤
      (K * C : ℝ≥0) * eLpNorm F p volume := fun j => by
    have hgs : ContDiff ℝ ∞ (g j) := (π' j).contDiff.comp (hf.comp e.contDiff)
    have hgc : HasCompactSupport (g j) :=
      ((hc.comp_homeomorph e.toHomeomorph).comp_left (g := π' j) (map_zero _))
    have hm : Continuous fun x => ‖(π' j).comp (fderiv ℝ f x)‖ :=
      ((continuous_const (y := π' j)).clm_comp hfd).norm
    rw [← eLpNorm_comp_measurePreserving hm.aestronglyMeasurable hmp]
    calc eLpNorm ((fun x => ‖(π' j).comp (fderiv ℝ f x)‖) ∘ e) p volume
        ≤ K • eLpNorm (fderiv ℝ (g j)) p volume := by
          refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (.of_forall fun z => ?_) p
          rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_mul, hK, coe_nnnorm, coe_nnnorm, hgd,
            Function.comp_apply, norm_norm]
          refine le_trans (le_of_eq ?_) ((ContinuousLinearMap.opNorm_comp_le
            ((π' j).comp ((fderiv ℝ f (e z)).comp (e : ℂ →L[ℝ] ℝ × ℝ)))
            (e.symm : ℝ × ℝ →L[ℝ] ℂ)).trans (mul_comm _ _).le)
          congr 1
      _ ≤ K • (C * eLpNorm F p volume) := by
          gcongr
          refine (hC (g j) hgs hgc).trans ?_
          gcongr
          rw [hgF, ← eLpNorm_comp_measurePreserving hFc.aestronglyMeasurable hmp]
          exact eLpNorm_mono fun z => norm_le_pi_norm (F (e z)) j
      _ = _ := by rw [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul, mul_assoc]
  calc eLpNorm (fderiv ℝ f) p volume
      ≤ eLpNorm (∑ j, fun x => ‖(π' j).comp (fderiv ℝ f x)‖) p volume := by
        refine eLpNorm_mono_real fun x => ContinuousLinearMap.opNorm_le_bound _ ?_ fun h => ?_
        · rw [Finset.sum_apply]
          positivity
        rw [Finset.sum_apply, Finset.sum_mul]
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
        refine le_trans ?_ (Finset.single_le_sum (fun i _ => by positivity) (Finset.mem_univ j))
        exact ((π' j).comp (fderiv ℝ f x)).le_opNorm h
    _ ≤ ∑ j, eLpNorm (fun x => ‖(π' j).comp (fderiv ℝ f x)‖) p volume :=
        eLpNorm_sum_le (fun j _ =>
          (((continuous_const (y := π' j)).clm_comp hfd).norm).aestronglyMeasurable)
          (one_le_two.trans hp)
    _ ≤ ∑ _j : Fin d, ((K * C : ℝ≥0) : ℝ≥0∞) * eLpNorm F p volume := by gcongr with j; exact hj j
    _ = _ := by simp [mul_assoc]

end FloerAnalysis.LP
