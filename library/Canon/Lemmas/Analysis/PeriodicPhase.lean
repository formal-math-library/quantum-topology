/-
Phases of maps to the circle on convex sets and their periods.
-/
import Canon.Lemmas.Analysis.AveragedPoincare
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Phases on convex sets

A smooth map to the circle on an open convex set is `exp (i θ)` for a smooth `θ`, a primitive of
its angular form.  Under a translation which keeps the map, `θ` moves by a multiple of `2 π`,
which vanishes if the differential of `θ` is small in mean square on a bounded piece, and after
adding such a multiple `θ` is bounded in mean square by its differential.

## Main results

* `PeriodicPhase.exists_phase`: the phase.
* `PeriodicPhase.exists_period`: its periods.
* `PeriodicPhase.period_eq_zero`: small differentials have no periods.
* `PeriodicPhase.exists_shift_integral_sq_le`: the bound in mean square.
-/

open Set Filter MeasureTheory Module
open scoped Topology ContDiff ComplexConjugate

noncomputable section

set_option maxSynthPendingDepth 3

namespace PeriodicPhase

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A map to the circle has derivative orthogonal to itself. -/
theorem re_conj_mul_fderiv {U : Set E} (hU : IsOpen U) {h : E → ℂ} (hh : DifferentiableOn ℝ h U)
    (h1 : ∀ x ∈ U, ‖h x‖ = 1) {x : E} (hx : x ∈ U) (v : E) :
    (conj (h x) * fderiv ℝ h x v).re = 0 := by
  have hd := (hh.differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  have h2 := (hd.norm_sq).unique
    ((hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq (by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [h1 y hy, one_pow]))
  have h3 := congrArg (fun L : E →L[ℝ] ℝ => L v) h2
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    Complex.inner, zero_apply, nsmul_eq_mul, Nat.cast_ofNat, mul_eq_zero, OfNat.ofNat_ne_zero,
    false_or] at h3
  rw [mul_comm]
  exact h3

variable [FiniteDimensional ℝ E]

/-- **The phase** of a map to the circle on an open convex set. -/
theorem exists_phase {U : Set E} (hU : IsOpen U) (hUc : Convex ℝ U) {h : E → ℂ}
    (hh : ContDiffOn ℝ ∞ h U) (h1 : ∀ x ∈ U, ‖h x‖ = 1) :
    ∃ θ : E → ℝ, ContDiffOn ℝ ∞ θ U ∧ (∀ x ∈ U, h x = Complex.exp (θ x * Complex.I)) ∧
      ∀ x ∈ U, ∀ v, fderiv ℝ θ x v = (conj (h x) * fderiv ℝ h x v).im := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨fun _ => 0, contDiffOn_const, fun x hx => hx.elim, fun x hx => hx.elim⟩
  have hd : DifferentiableOn ℝ h U := hh.differentiableOn (by simp)
  set β : E → E →L[ℝ] ℝ := fun x =>
    Complex.imCLM ∘L ((ContinuousLinearMap.mul ℝ ℂ (conj (h x))) ∘L fderiv ℝ h x) with hβdef
  have hdh : ContDiffOn ℝ ∞ (fderiv ℝ h) U := hh.fderiv_of_isOpen hU (by simp)
  have hc : ContDiffOn ℝ ∞ (fun x => conj (h x)) U :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hh
  have hβ : ContDiffOn ℝ ∞ β U := contDiffOn_const.clm_comp
    (((ContinuousLinearMap.mul ℝ ℂ).contDiff.comp_contDiffOn hc).clm_comp hdh)
  have hperp : ∀ x ∈ U, ∀ v, fderiv ℝ h x v =
      ((conj (h x) * fderiv ℝ h x v).im : ℂ) * (h x * Complex.I) := fun x hx v => by
    have hu : h x * conj (h x) = 1 := by
      rw [Complex.mul_conj', h1 x hx]
      norm_num
    have hz : conj (h x) * fderiv ℝ h x v =
        ((conj (h x) * fderiv ℝ h x v).im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [re_conj_mul_fderiv hU hd h1 hx v]
    calc fderiv ℝ h x v = h x * (conj (h x) * fderiv ℝ h x v) := by
          rw [← mul_assoc, hu, one_mul]
      _ = _ := by rw [hz]; simp; ring
  have hcurl : ∀ x ∈ U, AveragedPoincare.curl β x = 0 := fun x hx => by
    have hd2 : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) x) x :=
      ((hdh.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
    have hd1 := (hd.differentiableAt (hU.mem_nhds hx)).hasFDerivAt
    have hsym := (hh.contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt
      (by
        rw [minSmoothness_of_isRCLikeNormedField]
        exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
    have hβd : ∀ v w, fderiv ℝ β x v w =
        (conj (fderiv ℝ h x v) * fderiv ℝ h x w +
          conj (h x) * fderiv ℝ (fderiv ℝ h) x v w).im := fun v w => by
      have hap : HasFDerivAt (fun y => β y w)
          ((fderiv ℝ β x).flip w) x := by
        have := ((hβ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
        simpa using this.clm_apply (hasFDerivAt_const w x)
      have hmul := Complex.imCLM.hasFDerivAt.comp x
        ((Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x hd1).mul
          (hd2.clm_apply (hasFDerivAt_const w x)))
      have := congrArg (fun L : E →L[ℝ] ℝ => L v) (hap.unique hmul)
      refine this.trans ?_
      simp
      ring
    ext v w
    simp only [AveragedPoincare.curl, sub_apply, ContinuousLinearMap.flip_apply, hβd, zero_apply]
    rw [hsym.eq v w, hperp x hx v, hperp x hx w]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.add_im, Complex.mul_im,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]
    ring
  set θ : E → ℝ := fun x => (h a).arg + AveragedPoincare.conePrimitive β a x
  have hθ : ContDiffOn ℝ ∞ θ U :=
    contDiffOn_const.add (AveragedPoincare.contDiffOn_conePrimitive hU hUc hβ ha)
  have hθd : ∀ x ∈ U, ∀ v, fderiv ℝ θ x v = β x v := fun x hx v => by
    have h' := AveragedPoincare.fderiv_conePrimitive_sub hU hUc hβ ha hx v
    simp only [θ, fderiv_const_add]
    rw [← sub_eq_zero, h']
    refine (intervalIntegral.integral_congr fun s hs => ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le zero_le_one] at hs
    simp [hcurl _ (AveragedPoincare.segment_mem hUc ha hx hs)]
  have hG : ∀ x ∈ U, HasFDerivWithinAt (fun y => h y * Complex.exp (-(θ y * Complex.I)))
      (0 : E →L[ℝ] ℂ) U x := fun x hx => by
    have h2 := ((Complex.ofRealCLM.hasFDerivAt.comp x
      ((hθ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)).hasFDerivAt).mul_const
        Complex.I).neg.cexp
    have h3 := (hd.differentiableAt (hU.mem_nhds hx)).hasFDerivAt.mul h2
    refine (h3.congr_fderiv ?_).hasFDerivWithinAt
    ext v
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, neg_apply,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul, zero_apply,
      Function.comp_apply]
    rw [hθd x hx v, hperp x hx v]
    simp [hβdef]
    ring
  refine ⟨θ, hθ, fun x hx => ?_, fun x hx v => (hθd x hx v).trans (by simp [hβdef])⟩
  have hconst := hUc.is_const_of_fderivWithin_eq_zero
    (fun y hy => (hG y hy).differentiableWithinAt)
    (fun y hy => (hG y hy).fderivWithin (hU.uniqueDiffWithinAt hy)) hx ha
  have haeq : h a = Complex.exp (θ a * Complex.I) := by
    have e : θ a = (h a).arg := by simp [θ, AveragedPoincare.conePrimitive]
    have := Complex.norm_mul_exp_arg_mul_I (h a)
    rw [h1 a ha, Complex.ofReal_one, one_mul] at this
    rw [e, this]
  rw [Complex.exp_neg, Complex.exp_neg, ← div_eq_mul_inv, ← div_eq_mul_inv, ← haeq,
    div_self (fun h0 => by simpa [h0] using h1 a ha), div_eq_one_iff_eq (Complex.exp_ne_zero _)]
    at hconst
  exact hconst

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- **The periods**: where a translation keeps `exp (i θ)` it moves `θ` by a multiple of `2 π`. -/
theorem exists_period {W : Set E} (hW : IsPreconnected W) {θ : E → ℝ} {l : E}
    (hc : ContinuousOn θ W) (hc' : ContinuousOn (fun x => θ (x + l)) W)
    (hexp : ∀ x ∈ W, Complex.exp (θ (x + l) * Complex.I) = Complex.exp (θ x * Complex.I)) :
    ∃ k : ℤ, ∀ x ∈ W, θ (x + l) = θ x + k * (2 * Real.pi) := by
  have hk : ∀ x ∈ W, ∃ k : ℤ, θ (x + l) - θ x = k * (2 * Real.pi) := fun x hx => by
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hexp x hx)
    refine ⟨k, ?_⟩
    have := congrArg Complex.im hk
    simp at this
    linarith
  rcases W.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨0, fun x hx => hx.elim⟩
  obtain ⟨k, hka⟩ := hk a ha
  refine ⟨k, fun x hx => ?_⟩
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have himg := hW.image (fun y => θ (y + l) - θ y) (hc'.sub hc)
  by_contra hne
  obtain ⟨m, hm⟩ := hk x hx
  have hmk : m ≠ k := fun e => hne (by rw [← e]; linarith)
  have key : ∀ p q : ℤ, p < q → (p : ℝ) * (2 * Real.pi) ∈ (fun y => θ (y + l) - θ y) '' W →
      (q : ℝ) * (2 * Real.pi) ∈ (fun y => θ (y + l) - θ y) '' W → False := fun p q hpq hp hq => by
    have hpq' : (p : ℝ) + 1 ≤ q := by exact_mod_cast hpq
    have := himg.Icc_subset hp hq (show ((p : ℝ) + 1 / 2) * (2 * Real.pi) ∈ _ from
      ⟨by nlinarith, by nlinarith⟩)
    obtain ⟨y, hy, he⟩ := this
    obtain ⟨n, hn⟩ := hk y hy
    have h2 : (n : ℝ) = p + 1 / 2 := mul_right_cancel₀ hpi.ne' (hn.symm.trans he)
    have h3 : ((2 * (n - p) : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_injective h3
    omega
  rcases lt_or_gt_of_ne hmk with h | h
  · exact key m k h ⟨x, hx, hm⟩ ⟨a, ha, hka⟩
  · exact key k m h ⟨a, ha, hka⟩ ⟨x, hx, hm⟩

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Small differentials have no periods.**  A period of `θ` is bounded by the mean square of
the differential on a convex piece which contains a set and its translate. -/
theorem period_eq_zero {V U W : Set E} (hV : IsOpen V) (hU : IsOpen U) (hne : U.Nonempty)
    (hb : Bornology.IsBounded U) (hUc : Convex ℝ U) (hUV : closure U ⊆ V) {R : ℝ}
    (hR : ∀ a ∈ U, ∀ x ∈ U, ‖x - a‖ ≤ R) (hW : MeasurableSet W) (hWU : W ⊆ U) {l : E}
    (hWl : ∀ x ∈ W, x + l ∈ U) {θ : E → ℝ} (hθ : ContDiffOn ℝ 1 θ V) {k : ℤ}
    (hk : ∀ x ∈ W, θ (x + l) = θ x + k * (2 * Real.pi))
    (hsmall : 4 * (R ^ 2 * 2 ^ finrank ℝ E * ∫ x in U, ‖fderiv ℝ θ x‖ ^ 2 ∂μ) <
      (2 * Real.pi) ^ 2 * (μ W).toReal) : k = 0 := by
  obtain ⟨c, hc⟩ := AveragedPoincare.exists_constant μ hV hU hne hb hUc hUV hR hθ
  by_contra hk0
  set g : E → ℝ := fun x => ‖θ x - c‖ ^ 2
  have hgi : IntegrableOn g U μ := ((((hθ.continuousOn.sub continuousOn_const).norm.pow 2).mono
    hUV).integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have hg0 : ∀ x, 0 ≤ g x := fun x => sq_nonneg _
  have himg : (fun x => x + l) '' W ⊆ U := image_subset_iff.2 hWl
  have hmp : MeasurePreserving (fun x : E => x + l) μ μ := measurePreserving_add_right μ l
  have hWl' : ∫ x in W, g (x + l) ∂μ = ∫ x in (fun x => x + l) '' W, g x ∂μ :=
    (hmp.setIntegral_image_emb (MeasurableEquiv.addRight l).measurableEmbedding g W).symm
  have hWli : IntegrableOn (fun x => g (x + l)) W μ :=
    (hmp.integrableOn_image (MeasurableEquiv.addRight l).measurableEmbedding).1
      (hgi.mono_set himg)
  have hfin : μ W ≠ ⊤ := ((measure_mono hWU).trans_lt hb.measure_lt_top).ne
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ k ^ 2 := by
      have := sq_pos_iff.2 hk0
      omega
    exact_mod_cast this
  have hpt : ∀ x ∈ W, (2 * Real.pi) ^ 2 ≤ 2 * g (x + l) + 2 * g x := fun x hx => by
    simp only [g, Real.norm_eq_abs, sq_abs]
    rw [hk x hx]
    nlinarith [sq_nonneg (θ x - c + (θ x + k * (2 * Real.pi) - c)),
      mul_le_mul_of_nonneg_right hk1 (sq_nonneg (2 * Real.pi))]
  have hint := setIntegral_mono_on (μ := μ) (f := fun _ => (2 * Real.pi) ^ 2)
    (integrableOn_const hfin) ((hWli.const_mul 2).add ((hgi.mono_set hWU).const_mul 2)) hW hpt
  rw [setIntegral_const, smul_eq_mul, measureReal_def,
    integral_add' (hWli.const_mul 2) ((hgi.mono_set hWU).const_mul 2), integral_const_mul,
    integral_const_mul, hWl'] at hint
  have e1 := setIntegral_mono_set hgi (ae_of_all _ hg0) (LE.le.eventuallyLE himg)
  have e2 := setIntegral_mono_set hgi (ae_of_all _ hg0) (LE.le.eventuallyLE hWU)
  linarith

/-- **The bound in mean square.**  After adding a multiple of `2 π` a phase is bounded in mean
square by its differential. -/
theorem exists_shift_integral_sq_le {V U : Set E} (hV : IsOpen V) (hU : IsOpen U)
    (hne : U.Nonempty) (hb : Bornology.IsBounded U) (hUc : Convex ℝ U) (hUV : closure U ⊆ V)
    {R : ℝ} (hR : ∀ a ∈ U, ∀ x ∈ U, ‖x - a‖ ≤ R) {θ : E → ℝ} (hθ : ContDiffOn ℝ 1 θ V) :
    ∃ k : ℤ, ∫ x in U, (θ x + k * (2 * Real.pi)) ^ 2 ∂μ ≤
      2 * (R ^ 2 * 2 ^ finrank ℝ E * ∫ x in U, ‖fderiv ℝ θ x‖ ^ 2 ∂μ) +
        2 * ((2 * Real.pi) ^ 2 * (μ U).toReal) := by
  obtain ⟨c, hc⟩ := AveragedPoincare.exists_constant μ hV hU hne hb hUc hUV hR hθ
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨-⌊c / (2 * Real.pi)⌋, ?_⟩
  set d := c + ((-⌊c / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi)
  have hd : d ^ 2 ≤ (2 * Real.pi) ^ 2 := by
    have h1 := (le_div_iff₀ hpi).1 (Int.floor_le (c / (2 * Real.pi)))
    have h2 := (div_lt_iff₀ hpi).1 (Int.lt_floor_add_one (c / (2 * Real.pi)))
    refine sq_le_sq' ?_ ?_ <;> simp only [d, Int.cast_neg] <;> linarith
  have hfin : μ U ≠ ⊤ := hb.measure_lt_top.ne
  have hgi : IntegrableOn (fun x => ‖θ x - c‖ ^ 2) U μ :=
    ((((hθ.continuousOn.sub continuousOn_const).norm.pow 2).mono
      hUV).integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have hli : IntegrableOn (fun x => (θ x + ((-⌊c / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi)) ^ 2)
      U μ := ((((hθ.continuousOn.add continuousOn_const).pow 2).mono
      hUV).integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  refine (setIntegral_mono_on hli ((hgi.const_mul 2).add
    (integrableOn_const (C := 2 * (2 * Real.pi) ^ 2) hfin)) hU.measurableSet fun x _ => ?_).trans ?_
  · rw [Pi.add_apply, Real.norm_eq_abs, sq_abs,
      show θ x + ((-⌊c / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi) = θ x - c + d by ring]
    nlinarith [sq_nonneg (θ x - c - d)]
  · rw [integral_add' (hgi.const_mul 2) (integrableOn_const hfin), integral_const_mul,
      setIntegral_const, smul_eq_mul, measureReal_def]
    linarith

end PeriodicPhase

end
