/-
Model terms of order zero on the punctured strip, made by the weight.
-/
import Canon.Lemmas.FloerAnalysis.CR.ModelTerm
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedOperator
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedTest
import Canon.Lemmas.FloerAnalysis.TRI.PunctureWeights

/-!
# The model terms of the punctured strip

Conjugating `∂/∂s + i ∂/∂t + i κ` by the weight `puncturePower a C` adds multiples of the rate
`(∂/∂s + i ∂/∂t) log (puncturePower a C)`.  In the coordinate at a puncture the rate is `i a`, so
`scale C • (i κ + σ rate)` has chart terms that tend to `i κ` at the two ends of the strip and to
`i σ a` at every puncture.

## Main definitions

* `FloerAnalysis.Punctured.weightRate`: the rate.
* `FloerAnalysis.Punctured.modelTerm`, `modelMain`, `modelCorner`: the term and its chart terms.

## Main results

* `FloerAnalysis.Punctured.isChartCoeff_model`: they are compatible.
* `FloerAnalysis.Punctured.exists_modelMain_eq`, `exists_modelCorner_sub_le`: the ends.
-/

open MeasureTheory Set Filter Topology HeegaardFloer Complex
open scoped Real ContDiff ENNReal NNReal ComplexConjugate

noncomputable section

namespace FloerAnalysis.Punctured

variable {d : ℕ} {C : Finset ℝ} {σ κ a : ℝ}

/-- `∂/∂s + i ∂/∂t` of the logarithm of the weight. -/
def weightRate (a : ℝ) (C : Finset ℝ) (x : ℝ × ℝ) : ℂ :=
  ((fderiv ℝ (puncturePower a C) x (1, 0) : ℂ) +
    (fderiv ℝ (puncturePower a C) x (0, 1) : ℂ) * I) / (puncturePower a C x : ℂ)

/-- The derivative of the inverse coordinate at a puncture, on the closed strip. -/
def cornerRate (y : ℝ × ℝ) : ℂ :=
  cexp (-(π * I * equivRealProdCLM.symm y)) / (1 - cexp (-(π * I * equivRealProdCLM.symm y)))

/-- The term of order zero of the models: the one of the strip with `i κ`, conjugated by the
weight for `σ = 1` and by its inverse for `σ = -1`. -/
def modelTerm (d : ℕ) (σ κ a : ℝ) (C : Finset ℝ) (x : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  ((scale C x : ℂ) * (κ * I + σ * weightRate a C x)) • ContinuousLinearMap.id ℝ (Fin d → ℂ)

/-- The profile of the cutoff of the model on the strip. -/
def core₀ : ℝ → ℝ := profile (1 / 512) (1 / 256)

/-- The chart term of the models on the strip. -/
def modelMain (d : ℕ) (σ κ a : ℝ) (C : Finset ℝ) (x : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (κ * I + σ * ((mainCut core₀ C x : ℂ) * weightRate a C x)) •
    ContinuousLinearMap.id ℝ (Fin d → ℂ)

/-- The chart term of the models at a puncture. -/
def modelCorner (d : ℕ) (σ κ a : ℝ) (y : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  ((endCut wide y : ℂ) * conj (cornerRate y) * (κ * I) + σ * (a * I)) •
    ContinuousLinearMap.id ℝ (Fin d → ℂ)

/-- On the open strip the rate of the coordinate is its derivative. -/
theorem deriv_cornerInv_eq_cornerRate {c : ℝ} {y : ℝ × ℝ} (hy : y ∈ interior strip) :
    deriv (cornerInv c) (equivRealProdCLM.symm y) = cornerRate y :=
  (hasDerivAt_cornerInv (mem_interior_strip_iff.1 hy)).deriv

/-- The modulus of the exponential of the coordinate. -/
theorem norm_cexp_neg (y : ℝ × ℝ) :
    ‖cexp (-(π * I * equivRealProdCLM.symm y))‖ = Real.exp (π * y.2) := by
  simp [norm_exp, equivRealProdCLM_symm_apply]

/-- Below height zero the rate of the coordinate decays. -/
theorem norm_cornerRate_le {y : ℝ × ℝ} (hy : Real.exp (2 * π * y.2) ≤ 2 / 25) :
    ‖cornerRate y‖ ≤ 2 * Real.exp (π * y.2) ∧ Real.exp (π * y.2) ≤ 1 / 2 := by
  have hh : Real.exp (π * y.2) ≤ 1 / 2 := by
    have hsq : Real.exp (π * y.2) * Real.exp (π * y.2) = Real.exp (2 * π * y.2) := by
      rw [← Real.exp_add]; ring_nf
    nlinarith [Real.exp_pos (π * y.2)]
  refine ⟨?_, hh⟩
  set e := cexp (-(π * I * equivRealProdCLM.symm y)) with he
  have hn : ‖e‖ = Real.exp (π * y.2) := norm_cexp_neg y
  have hden : 1 / 2 ≤ ‖1 - e‖ := by
    have := norm_sub_norm_le (1 : ℂ) e
    rw [norm_one, hn] at this
    linarith
  rw [cornerRate, ← he, norm_div, hn, div_le_iff₀ (by linarith)]
  nlinarith [Real.exp_pos (π * y.2)]

/-- The weight is one near points where all moduli are at least `15/64`. -/
theorem weightRate_eq_zero {x : ℝ × ℝ}
    (hx : ∀ c ∈ C, 2 / 25 < cornerSize c (equivRealProdCLM.symm x)) : weightRate a C x = 0 := by
  have h : puncturePower a C =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [C.eventually_all.2 fun c hc =>
      (isOpen_lt continuous_const (contDiff_cornerSize c).continuous).mem_nhds (hx c hc)] with y hy
    exact Finset.prod_eq_one fun c hc => weightFactor_eq_one _ (le_of_lt (hy c hc))
  simp [weightRate, h.fderiv_eq]

/-- The rate is continuous where no modulus vanishes. -/
theorem continuousAt_weightRate {x : ℝ × ℝ}
    (hx : ∀ c ∈ C, cornerSize c (equivRealProdCLM.symm x) ≠ 0) :
    ContinuousAt (weightRate a C) x := by
  have h := contDiffAt_puncturePower (a := a) hx
  have hd : ContinuousAt (fderiv ℝ (puncturePower a C)) x :=
    (h.fderiv_right (m := ∞) (by simp)).continuousAt
  refine ContinuousAt.div₀ ?_ (continuous_ofReal.continuousAt.comp h.continuousAt)
    (ofReal_ne_zero.2 (puncturePower_pos_of_ne hx).ne')
  exact (continuous_ofReal.continuousAt.comp (hd.clm_apply continuousAt_const)).add
    ((continuous_ofReal.continuousAt.comp (hd.clm_apply continuousAt_const)).mul
      continuousAt_const)

/-- In the coordinate at a puncture the rate is `i a`. -/
theorem conj_cornerRate_mul_weightRate (hC : IsSpaced C) {c : ℝ} (hc : c ∈ C) {y : ℝ × ℝ}
    (hy : y ∈ interior strip) (h : Real.exp (2 * π * y.2) ≤ 5 / 64) :
    conj (cornerRate y) * weightRate a C (holoMap (cornerInv c) y) = a * I := by
  set T := holoMap (cornerInv c)
  set k := cornerRate y
  have hzy := mem_interior_strip_iff.1 hy
  have hTd : HasFDerivAt T (planeMul k) y := hasFDerivAt_holoMap (hasDerivAt_cornerInv hzy)
  have hx : T y ∈ interior strip := mem_interior_strip_iff.2 (by
    simp only [T, holoMap, ContinuousLinearEquiv.symm_apply_apply]
    exact mapsTo_cornerInv (c := c) hzy)
  have hρ : DifferentiableAt ℝ (puncturePower a C) (T y) :=
    (contDiffAt_puncturePower fun c _ => cornerSize_ne_zero_of_mem hx).differentiableAt (by simp)
  have heq : ∀ z ∈ interior strip, z.2 ≤ y.2 →
      puncturePower a C (T z) = Real.exp (a * z.2) := fun z hz hle => by
    have hs : cornerSize c (equivRealProdCLM.symm (T z)) = Real.exp (2 * π * z.2) :=
      cornerSize_holoMap_cornerInv hz
    rw [puncturePower_eq hC hc (hs.trans_le (le_trans (Real.exp_le_exp.2 (by
      nlinarith [Real.pi_pos])) h)), hs, ← Real.exp_mul]
    congr 1
    field_simp
  have hexp : HasFDerivAt (fun z : ℝ × ℝ => Real.exp (a * z.2))
      ((Real.exp (a * y.2) * a) • ContinuousLinearMap.snd ℝ ℝ ℝ) y := by
    have h1 : HasDerivAt (fun t => Real.exp (a * t)) (Real.exp (a * y.2) * a) y.2 := by
      simpa using ((hasDerivAt_id y.2).const_mul a).exp
    exact h1.comp_hasFDerivAt y (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  set s : Set (ℝ × ℝ) := univ ×ˢ Iic y.2
  have hu : UniqueDiffWithinAt ℝ s y :=
    (uniqueDiffOn_univ.prod (uniqueDiffOn_Iic y.2)) y ⟨trivial, le_refl y.2⟩
  have hcomp : HasFDerivWithinAt (fun z => Real.exp (a * z.2))
      ((fderiv ℝ (puncturePower a C) (T y)).comp (planeMul k)) s y := by
    refine (hρ.hasFDerivAt.comp y hTd).hasFDerivWithinAt.congr_of_eventuallyEq ?_
      (heq y hy le_rfl).symm
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds hy),
      self_mem_nhdsWithin] with z hz hz'
    exact (heq z hz hz'.2).symm
  have hL := hu.eq hcomp hexp.hasFDerivWithinAt
  have e1 := DFunLike.congr_fun hL (1, 0)
  have e2 := DFunLike.congr_fun hL (0, 1)
  set L := fderiv ℝ (puncturePower a C) (T y) with hLdef
  have hlin : ∀ u v : ℝ, L (u, v) = u * L (1, 0) + v * L (0, 1) := fun u v => by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
    simp
  have hk1 : planeMul k (1, 0) = (k.re, k.im) := by simp
  have hk2 : planeMul k (0, 1) = (-k.im, k.re) := by simp
  simp only [ContinuousLinearMap.comp_apply, hk1, hk2, smul_apply,
    ContinuousLinearMap.coe_snd', smul_eq_mul, mul_zero, mul_one] at e1 e2
  rw [hlin] at e1 e2
  have hpos := puncturePower_pos (a := a) (C := C) hx
  rw [← heq y hy le_rfl] at e2
  rw [weightRate, mul_div_assoc', div_eq_iff (ofReal_ne_zero.2 hpos.ne')]
  apply Complex.ext
  · simp
    linarith
  · simp
    linarith

/-- The cutoff rate on the strip is continuous and bounded. -/
theorem exists_mainRate_bound (hC : IsSpaced C) :
    (Continuous fun x => (mainCut core₀ C x : ℂ) * weightRate a C x) ∧
      (∃ M, ∀ x ∈ strip, ‖(mainCut core₀ C x : ℂ) * weightRate a C x‖ ≤ M) ∧
      ∃ R, ∀ x ∈ strip, R ≤ |x.2| → (mainCut core₀ C x : ℂ) * weightRate a C x = 0 := by
  obtain ⟨R, hR⟩ := (C.finite_toSet.image fun c => |c|).bddAbove
  have hfar : ∀ x ∈ strip, R + 1 ≤ |x.2| → (mainCut core₀ C x : ℂ) * weightRate a C x = 0 :=
    fun x _ hx => by
    refine mul_eq_zero_of_right _ (weightRate_eq_zero fun c hc => ?_)
    refine lt_of_lt_of_le (by norm_num) (not_lt.1 fun hlt => ?_ :
      (1 / 12 : ℝ) ≤ cornerSize c (equivRealProdCLM.symm x))
    have h1 := abs_lt.1 (abs_sub_lt_of_cornerSize_lt (hlt.trans (by norm_num)))
    have h2 := abs_le.1 (hR ⟨c, hc, rfl⟩)
    simp [equivRealProdCLM_symm_apply] at h1
    rcases le_abs'.1 hx with h | h <;> linarith
  have hcont : Continuous fun x => (mainCut core₀ C x : ℂ) * weightRate a C x := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases h : ∀ c ∈ C, cornerSize c (equivRealProdCLM.symm x) ≠ 0
    · exact (continuous_ofReal.comp (contDiff_mainCut (contDiff_profile _ _) C).continuous
        ).continuousAt.mul (continuousAt_weightRate h)
    · push Not at h
      obtain ⟨c, hc, h0⟩ := h
      refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [mainCut_eventually_eq_zero hC (a := 1 / 512) (b := 1 / 256) (by norm_num)
        (by norm_num) hc (h0.trans_lt (by norm_num))] with y hy
      simp only [core₀, hy, ofReal_zero, zero_mul]
  refine ⟨hcont, exists_bound_of_eq_zero_off_band hcont (a := -(R + 1)) (b := R + 1)
    fun x hx hb => hfar x hx ?_, R + 1, hfar⟩
  by_contra hlt
  exact hb (abs_le.1 (not_le.1 hlt).le)

/-- The cutoff is one where all moduli are at least `1/256`. -/
theorem mainCut_core₀ {x : ℝ × ℝ}
    (hx : ∀ c ∈ C, 1 / 256 ≤ cornerSize c (equivRealProdCLM.symm x)) : mainCut core₀ C x = 1 := by
  rw [mainCut, Finset.sum_eq_zero fun c hc => show punctureCut core₀ c x = 0 from
    profile_of_ge (by norm_num) (hx c hc), sub_zero]

/-- The norm of a difference of multiples of the identity. -/
theorem norm_smul_id_sub_le (u w : ℂ) :
    ‖u • ContinuousLinearMap.id ℝ (Fin d → ℂ) - w • ContinuousLinearMap.id ℝ (Fin d → ℂ)‖ ≤
      ‖u - w‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => by
    simp [← sub_smul, norm_smul]

/-- The norm of a multiple of the identity. -/
theorem norm_smul_id_le (w : ℂ) : ‖w • ContinuousLinearMap.id ℝ (Fin d → ℂ)‖ ≤ ‖w‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => by simp [norm_smul]

/-- The scale times the derivative of a coordinate at a puncture is at most one. -/
theorem scale_mul_norm_cornerDeriv_le {c : ℝ} (hc : c ∈ C) (x : ℝ × ℝ) :
    scale C x * ‖cornerDeriv c (equivRealProdCLM.symm x)‖ ≤ 1 := by
  rw [scale, inv_mul_le_one₀ (show 0 < unscale C x from zero_lt_one.trans_le
    (Real.one_le_sqrt.2 (one_le_puncturedDensity C x))), unscale]
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_of_le zero_le_one
    (Finset.single_le_sum (f := fun d => ‖cornerDeriv d (equivRealProdCLM.symm x)‖ ^ 2)
      (fun d _ => sq_nonneg _) hc))

/-- The model term is a term of order zero. -/
theorem isPuncturedTerm_model (hC : IsSpaced C) : IsPuncturedTerm (modelTerm d σ κ a C) := by
  constructor
  · have hd : ContinuousOn (scale C) (interior strip) := by
      refine ((Real.continuous_sqrt.comp_continuousOn (continuousOn_puncturedDensity.mono
        (interior_strip_subset (C := C)))).inv₀ fun x _ => ?_)
      exact (zero_lt_one.trans_le (Real.one_le_sqrt.2 (one_le_puncturedDensity C x))).ne'
    exact (((continuous_ofReal.comp_continuousOn hd).mul (continuousOn_const.add
      (continuousOn_const.mul fun x hx => (continuousAt_weightRate fun c _ =>
        cornerSize_ne_zero_of_mem hx).continuousWithinAt))).smul continuousOn_const)
  obtain ⟨-, ⟨M, hM⟩, -⟩ := exists_mainRate_bound (a := a) hC
  refine ⟨|κ| + |σ| * max M |a|, fun x hx => (norm_smul_id_le _).trans ?_⟩
  obtain ⟨hs, hs1, -⟩ := scale_spec C x
  have hW : scale C x * ‖weightRate a C x‖ ≤ max M |a| := by
    by_cases hfar : ∀ c ∈ C, 1 / 256 ≤ cornerSize c (equivRealProdCLM.symm x)
    · have := hM x (interior_subset hx)
      rw [mainCut_core₀ hfar, ofReal_one, one_mul] at this
      exact (mul_le_of_le_one_left (norm_nonneg _) hs1).trans (this.trans (le_max_left _ _))
    · push Not at hfar
      obtain ⟨c, hc, hlt⟩ := hfar
      refine le_trans ?_ (le_max_right _ _)
      have hy := mapsTo_cornerMap (c := c) (mem_interior_strip_iff.1 hx)
      set y := holoMap (cornerMap c) x with hydef
      have hyi : y ∈ interior strip := mem_interior_strip_iff.2 (by
        simp only [y, holoMap, ContinuousLinearEquiv.symm_apply_apply]
        exact hy)
      have he := conj_cornerRate_mul_weightRate (a := a) hC hc hyi
        (by rw [hydef, exp_holoMap_cornerMap hx]; linarith)
      rw [hydef, holoMap_cornerInv_cornerMap hx, ← hydef] at he
      have hinv : cornerRate y * cornerDeriv c (equivRealProdCLM.symm x) = 1 := by
        rw [← deriv_cornerInv_eq_cornerRate (c := c) hyi, hydef]
        exact deriv_cornerInv_holoMap_mul hx
      have hW : weightRate a C x =
          conj (cornerDeriv c (equivRealProdCLM.symm x)) * (a * I) := by
        have h1 := congrArg conj hinv
        rw [map_mul, map_one] at h1
        rw [← he]
        linear_combination (-weightRate a C x) * h1
      rw [hW, norm_mul, RCLike.norm_conj, norm_mul, norm_real, norm_I, mul_one, Real.norm_eq_abs,
        ← mul_assoc]
      exact mul_le_of_le_one_left (abs_nonneg _) (scale_mul_norm_cornerDeriv_le hc x)
  rw [norm_mul, norm_real, Real.norm_of_nonneg hs.le]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hs.le).trans ?_
  rw [norm_mul, norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_add]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hs1)
    ((mul_left_comm _ _ _).trans_le (mul_le_mul_of_nonneg_left hW (abs_nonneg _)))

/-- The chart term at a puncture is continuous. -/
theorem continuous_modelCorner : Continuous (modelCorner d σ κ a) := by
  refine continuous_clm_apply.2 fun v => ?_
  simp only [modelCorner, smul_apply, ContinuousLinearMap.id_apply]
  refine Continuous.smul (M := ℂ) ?_ (continuous_const (y := v))
  refine Continuous.add (Continuous.mul ?_ continuous_const) continuous_const
  refine (continuous_iff_continuousAt (X := ℝ × ℝ)).2 fun y => ?_
  have hcut : Continuous fun y : ℝ × ℝ => (endCut wide y : ℂ) :=
    continuous_ofReal.comp (contDiff_endCut (contDiff_profile _ _)).continuous
  by_cases h : 2 / 25 < Real.exp (2 * π * y.2)
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [endCut_eventually_eq_zero (a := 5 / 64) (b := 2 / 25) (by norm_num) h]
      with z hz
    simp [wide, hz]
  · obtain ⟨-, hle⟩ := norm_cornerRate_le (not_lt.1 h)
    have hne : (1 : ℂ) - cexp (-(π * I * equivRealProdCLM.symm y)) ≠ 0 :=
      sub_ne_zero.2 fun e => by
        have := congrArg norm e
        rw [norm_one, norm_cexp_neg] at this
        linarith
    refine hcut.continuousAt.mul (continuous_conj.continuousAt.comp ?_)
    unfold cornerRate
    exact ContinuousAt.div₀ (by fun_prop) (by fun_prop) hne

/-- The chart term at a puncture is bounded and differs from its end value by a cutoff multiple
of the rate of the coordinate. -/
theorem norm_modelCorner_sub_le (y : ℝ × ℝ) :
    ‖modelCorner d σ κ a y - (σ * (a * I) : ℂ) • ContinuousLinearMap.id ℝ (Fin d → ℂ)‖ ≤
        endCut wide y * (2 * Real.exp (π * y.2) * |κ|) ∧
      endCut wide y * (2 * Real.exp (π * y.2) * |κ|) ≤ |κ| := by
  obtain ⟨h0, h1⟩ := profile_mem_Icc (5 / 64) (2 / 25) (Real.exp (2 * π * y.2))
  rw [modelCorner]
  by_cases h : 2 / 25 ≤ Real.exp (2 * π * y.2)
  · have : endCut wide y = 0 := profile_of_ge (by norm_num) h
    simp [this]
  · obtain ⟨hr, hh⟩ := norm_cornerRate_le (not_le.1 h).le
    refine ⟨(norm_smul_id_sub_le _ _).trans ?_, ?_⟩
    · rw [add_sub_cancel_right, norm_mul, norm_mul, norm_mul, norm_real, norm_real, norm_I,
        mul_one, RCLike.norm_conj,
        Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc,
        show |endCut wide y| = endCut wide y from abs_of_nonneg h0]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr (abs_nonneg _)) h0
    · exact (mul_le_of_le_one_left (by positivity) h1).trans
        (mul_le_of_le_one_left (abs_nonneg _) (by linarith))

/-- The model terms are compatible terms in the charts. -/
theorem isChartCoeff_model (hC : IsSpaced C) :
    IsChartCoeff C (modelTerm d σ κ a C) (modelMain d σ κ a C)
      (fun _ => modelCorner d σ κ a) where
  term := isPuncturedTerm_model hC
  continuousOn_main := ((continuous_const.add (continuous_const.mul
    (exists_mainRate_bound hC).1)).smul continuous_const).continuousOn
  bounded_main := by
    obtain ⟨-, ⟨M, hM⟩, -⟩ := exists_mainRate_bound (a := a) hC
    refine ⟨|κ| + |σ| * M, fun x hx => (norm_smul_id_le _).trans ((norm_add_le _ _).trans ?_)⟩
    rw [norm_mul, norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hM x hx) (abs_nonneg _))
  continuousOn_corner _ := continuous_modelCorner.continuousOn
  bounded_corner _ := by
    refine ⟨|κ| + ‖(σ * (a * I) : ℂ)‖, fun y _ => ?_⟩
    refine (norm_le_norm_sub_add _
      ((σ * (a * I) : ℂ) • ContinuousLinearMap.id ℝ (Fin d → ℂ))).trans ?_
    exact add_le_add (le_trans (norm_modelCorner_sub_le y).1
      (norm_modelCorner_sub_le (d := d) (σ := σ) (a := a) y).2)
      (norm_smul_id_le _)
  main_eq x _ hfar := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [modelMain, modelTerm, mainCut_core₀ hfar, ofReal_one, one_mul, smul_apply,
      ContinuousLinearMap.id_apply, ← Complex.coe_smul, smul_smul]
    congr 1
    have hs : (scale C x : ℂ) * unscale C x = 1 := by exact_mod_cast (scale_spec C x).2.2
    linear_combination (-((κ : ℂ) * I + σ * weightRate a C x)) * hs
  corner_eq c y hy h := by
    have he := conj_cornerRate_mul_weightRate (a := a) hC c.2 hy h
    have hcut : endCut wide y = 1 := profile_of_le (by norm_num) h
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [modelCorner, modelTerm, deriv_cornerInv_eq_cornerRate hy, hcut, ofReal_one,
      one_mul, smul_apply, ContinuousLinearMap.id_apply, smul_smul]
    congr 1
    have hs : (scale C (holoMap (cornerInv c) y) : ℂ) *
        unscale C (holoMap (cornerInv c) y) = 1 := by
      exact_mod_cast (scale_spec C _).2.2
    linear_combination (-(σ : ℂ)) * he - (conj (cornerRate y) *
      (κ * I + σ * weightRate a C (holoMap (cornerInv c) y))) * hs

/-- A multiple of the identity by an imaginary number is diagonal. -/
theorem smul_id_eq_diagTerm (r : ℝ) (x : ℝ × ℝ) :
    ((r : ℂ) * I) • ContinuousLinearMap.id ℝ (Fin d → ℂ) = CR.diagTerm (fun _ _ => r) x := by
  refine ContinuousLinearMap.ext fun v => funext fun k => ?_
  simp

/-- Far out in the strip the chart term is the constant `i κ`. -/
theorem exists_modelMain_eq (hC : IsSpaced C) (σ κ a : ℝ) :
    ∃ R, ∀ x ∈ strip, R ≤ |x.2| →
      modelMain d σ κ a C x = CR.diagTerm (fun _ _ => κ) x := by
  obtain ⟨-, -, R, hR⟩ := exists_mainRate_bound (a := a) hC
  refine ⟨R, fun x hx h => ?_⟩
  rw [modelMain, hR x hx h, mul_zero, add_zero, smul_id_eq_diagTerm]

/-- Far out in the coordinate at a puncture the chart term tends to `i σ a`. -/
theorem exists_modelCorner_sub_le (σ κ a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R, ∀ y : ℝ × ℝ, R ≤ |y.2| →
      ‖modelCorner d σ κ a y - CR.diagTerm (fun _ _ => σ * a) y‖ ≤ ε := by
  refine ⟨max 1 ((2 * |κ| + 1) / ε), fun y hy => ?_⟩
  rw [← smul_id_eq_diagTerm, show ((σ * a : ℝ) : ℂ) * I = σ * (a * I) by push_cast; ring]
  refine (norm_modelCorner_sub_le y).1.trans ?_
  rcases le_abs'.1 hy with h | h
  · refine (mul_le_of_le_one_left (by positivity) (profile_mem_Icc _ _ _).2).trans ?_
    have hε' : (2 * |κ| + 1) / ε ≤ -y.2 := by linarith [le_max_right (1 : ℝ) ((2 * |κ| + 1) / ε)]
    rw [div_le_iff₀ hε] at hε'
    have h1 : Real.exp (π * y.2) * (-y.2) ≤ 1 := by
      have h2 := Real.add_one_le_exp (-(π * y.2))
      have h3 : Real.exp (π * y.2) * Real.exp (-(π * y.2)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos (π * y.2), Real.pi_gt_three, le_max_left (1 : ℝ) ((2 * |κ| + 1) / ε)]
    nlinarith [abs_nonneg κ, Real.exp_pos (π * y.2)]
  · have h1 : (1 : ℝ) ≤ Real.exp (2 * π * y.2) := Real.one_le_exp (by
      have := le_max_left (1 : ℝ) ((2 * |κ| + 1) / ε); nlinarith [Real.pi_pos])
    rw [show endCut wide y = 0 from profile_of_ge (by norm_num) (by linarith), zero_mul]
    exact hε.le

end FloerAnalysis.Punctured
