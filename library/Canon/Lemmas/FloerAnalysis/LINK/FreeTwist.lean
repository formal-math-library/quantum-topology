/-
The twist on the pairs of coordinates in the zone of a small free pair.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.ConjugateI
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The twist of two coordinates

Let `β` be a function of the norm of `a`.  Where it is constant the map
`(a, w) ↦ (a + β w, a w)` is holomorphic; the twist `M` is the difference from `1` of the inverse
of that linearisation composed with the true derivative.  The structure conjugated by `1 + M`
keeps `a + β(‖a‖) w` holomorphic, and every multiple of `M` keeps the product `a w` holomorphic.

## Main definitions

* `FloerAnalysis.Link.freeBeta`, `FloerAnalysis.Link.freeKappa`: the cut-offs of the two norms.
* `FloerAnalysis.Link.pairTwist`: the twist.

## Main results

* `FloerAnalysis.Link.norm_pairTwist_le`: it is small for `w` small against `a`.
* `FloerAnalysis.Link.fderiv_sum_conjI`, `FloerAnalysis.Link.product_conjI`: the two holomorphic
  functions of the conjugated structure.
-/

open Set Complex Real
open scoped ContDiff InnerProductSpace

noncomputable section

namespace FloerAnalysis.Link

open FloerAnalysis.Stab

/-! ### The cut-offs -/

/-- One below `t ^ 10` and zero above `2 t ^ 10`. -/
def freeBeta (t r : ℝ) : ℝ := Real.smoothTransition (2 - r / t ^ 10)

/-- One on `[t ^ 31, t ^ 29]` and zero off `(t ^ 32, t ^ 28)`. -/
def freeKappa (t r : ℝ) : ℝ :=
  Real.smoothTransition ((r - t ^ 32) / (t ^ 31 - t ^ 32)) *
    Real.smoothTransition ((t ^ 28 - r) / (t ^ 28 - t ^ 29))

variable {t r : ℝ}

/-- The cut-off of `‖a‖` is smooth. -/
theorem contDiff_freeBeta (t : ℝ) : ContDiff ℝ ∞ (freeBeta t) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const _))

/-- It lies between zero and one. -/
theorem freeBeta_mem (t r : ℝ) : freeBeta t r ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- It is one below `t ^ 10`. -/
theorem freeBeta_eq_one (ht : 0 < t) (hr : r ≤ t ^ 10) : freeBeta t r = 1 :=
  Real.smoothTransition.one_of_one_le (by
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (pow_pos ht 10)]
    linarith)

/-- It is zero above `2 t ^ 10`. -/
theorem freeBeta_eq_zero (ht : 0 < t) (hr : 2 * t ^ 10 ≤ r) : freeBeta t r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by
    rw [sub_nonpos, le_div_iff₀ (pow_pos ht 10)]
    linarith)

/-- Its derivative vanishes outside `[t ^ 10, 2 t ^ 10]`. -/
theorem deriv_freeBeta_eq_zero (ht : 0 < t) (hr : r ∉ Icc (t ^ 10) (2 * t ^ 10)) :
    deriv (freeBeta t) r = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hr
  rcases hr with h | h
  · refine ((hasDerivAt_const r (1 : ℝ)).congr_of_eventuallyEq ?_).deriv
    filter_upwards [Iio_mem_nhds h] with x hx using freeBeta_eq_one ht (le_of_lt hx)
  · refine ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_).deriv
    filter_upwards [Ioi_mem_nhds h] with x hx using freeBeta_eq_zero ht (le_of_lt hx)

/-- Its derivative is at most a fixed multiple of `t ^ (-10)`. -/
theorem exists_deriv_freeBeta_le :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 < t → ∀ r, |deriv (freeBeta t) r| ≤ B / t ^ 10 := by
  have hd : ∀ x : ℝ, DifferentiableAt ℝ Real.smoothTransition x := fun x =>
    Real.smoothTransition.contDiffAt.differentiableAt (n := 1) (by simp)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image
    (f := fun x => |deriv Real.smoothTransition x|)
    ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).abs.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun t ht r => ?_⟩
  by_cases hr : r ∈ Icc (t ^ 10) (2 * t ^ 10)
  swap
  · rw [deriv_freeBeta_eq_zero ht hr, abs_zero]
    exact div_nonneg (le_max_right _ _) (pow_nonneg ht.le 10)
  have h : HasDerivAt (freeBeta t)
      (deriv Real.smoothTransition (2 - r / t ^ 10) * -(1 / t ^ 10)) r :=
    (hd _).hasDerivAt.comp r (((hasDerivAt_id r).div_const _).const_sub 2)
  rw [h.deriv, abs_mul, abs_neg, abs_of_pos (one_div_pos.2 (pow_pos ht 10)), mul_one_div]
  refine div_le_div_of_nonneg_right ((hB ⟨_, ⟨?_, ?_⟩, rfl⟩).trans (le_max_left _ _))
    (pow_nonneg ht.le 10)
  · rw [sub_nonneg, div_le_iff₀ (pow_pos ht 10)]
    exact hr.2
  · rw [sub_le_iff_le_add', ← sub_le_iff_le_add, le_div_iff₀ (pow_pos ht 10)]
    linarith [hr.1]

/-- The cut-off of `‖w‖` is smooth. -/
theorem contDiff_freeKappa (t : ℝ) : ContDiff ℝ ∞ (freeKappa t) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))

/-- It lies between zero and one. -/
theorem freeKappa_mem (t r : ℝ) : freeKappa t r ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

/-- It is one on `[t ^ 31, t ^ 29]`. -/
theorem freeKappa_eq_one (ht : 0 < t) (ht1 : t < 1) (hr : r ∈ Icc (t ^ 31) (t ^ 29)) :
    freeKappa t r = 1 := by
  have h1 := pow_lt_pow_right_of_lt_one₀ ht ht1 (show 31 < 32 by norm_num)
  have h2 := pow_lt_pow_right_of_lt_one₀ ht ht1 (show 28 < 29 by norm_num)
  rw [freeKappa, Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le,
    one_mul]
  · rw [le_div_iff₀ (sub_pos.2 h2)]
    linarith [hr.2]
  · rw [le_div_iff₀ (sub_pos.2 h1)]
    linarith [hr.1]

/-- It is zero outside `(t ^ 32, t ^ 28)`. -/
theorem freeKappa_eq_zero (ht : 0 < t) (ht1 : t < 1) (hr : r ∉ Ioo (t ^ 32) (t ^ 28)) :
    freeKappa t r = 0 := by
  have h1 := pow_lt_pow_right_of_lt_one₀ ht ht1 (show 31 < 32 by norm_num)
  have h2 := pow_lt_pow_right_of_lt_one₀ ht ht1 (show 28 < 29 by norm_num)
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hr
  rcases hr with h | h
  · rw [freeKappa, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (sub_pos.2 h1).le), zero_mul]
  · rw [freeKappa, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (sub_pos.2 h2).le), mul_zero]

/-! ### The twist -/

variable (β : ℝ → ℝ)

/-- The twist of two coordinates for a function `β` of the norm of the first. -/
def pairTwist (q : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
  ((deriv β ‖q.1‖ * ‖q.1‖⁻¹) • (innerSL ℝ q.1).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).smulRight
    ((q.2 / (q.1 - (β ‖q.1‖ : ℂ) * q.2)) • ((q.1, -q.2) : ℂ × ℂ))

/-- The value of the twist. -/
theorem pairTwist_apply (q v : ℂ × ℂ) : pairTwist β q v =
    (deriv β ‖q.1‖ * ‖q.1‖⁻¹ * ⟪q.1, v.1⟫_ℝ) •
      ((q.2 / (q.1 - (β ‖q.1‖ : ℂ) * q.2)) • ((q.1, -q.2) : ℂ × ℂ)) :=
  rfl

/-- The twist is in the kernel of the differential of the product. -/
theorem mul_pairTwist (q v : ℂ × ℂ) :
    q.1 * (pairTwist β q v).2 + q.2 * (pairTwist β q v).1 = 0 := by
  simp only [pairTwist_apply, Prod.smul_fst, Prod.smul_snd, Complex.real_smul, smul_eq_mul]
  ring

variable {β} {q : ℂ × ℂ}

/-- The denominator does not vanish, for `w` small against `a`. -/
theorem norm_le_two_mul_denom (hβ : β ‖q.1‖ ∈ Icc (0 : ℝ) 1) (hw : 2 * ‖q.2‖ ≤ ‖q.1‖) :
    ‖q.1‖ ≤ 2 * ‖q.1 - (β ‖q.1‖ : ℂ) * q.2‖ := by
  have h := norm_sub_norm_le q.1 ((β ‖q.1‖ : ℂ) * q.2)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.1] at h
  nlinarith [mul_le_of_le_one_left (norm_nonneg q.2) hβ.2]

/-- The denominator is not zero. -/
theorem denom_ne_zero (hβ : β ‖q.1‖ ∈ Icc (0 : ℝ) 1) (hw : 2 * ‖q.2‖ ≤ ‖q.1‖) (ha : q.1 ≠ 0) :
    q.1 - (β ‖q.1‖ : ℂ) * q.2 ≠ 0 := fun h => by
  have := norm_le_two_mul_denom hβ hw
  rw [h, norm_zero, mul_zero] at this
  exact ha (norm_le_zero_iff.1 this)

/-- **The twist is small** for `w` small against `a`. -/
theorem norm_pairTwist_le (hβ : β ‖q.1‖ ∈ Icc (0 : ℝ) 1) (hw : 2 * ‖q.2‖ ≤ ‖q.1‖) (ha : q.1 ≠ 0) :
    ‖pairTwist β q‖ ≤ 2 * |deriv β ‖q.1‖| * ‖q.2‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hn := norm_pos_iff.2 ha
  have hd := norm_le_two_mul_denom hβ hw
  have hd0 := norm_pos_iff.2 (denom_ne_zero hβ hw ha)
  have hpair : ‖((q.1, -q.2) : ℂ × ℂ)‖ ≤ ‖q.1‖ := by
    rw [Prod.norm_def, norm_neg]
    exact max_le le_rfl (by linarith [norm_nonneg q.2])
  have h2 : ‖(q.2 / (q.1 - (β ‖q.1‖ : ℂ) * q.2)) • ((q.1, -q.2) : ℂ × ℂ)‖ ≤ 2 * ‖q.2‖ := by
    rw [norm_smul, norm_div, div_mul_eq_mul_div, div_le_iff₀ hd0]
    calc ‖q.2‖ * ‖((q.1, -q.2) : ℂ × ℂ)‖ ≤ ‖q.2‖ * ‖q.1‖ :=
          mul_le_mul_of_nonneg_left hpair (norm_nonneg _)
      _ ≤ ‖q.2‖ * (2 * ‖q.1 - (β ‖q.1‖ : ℂ) * q.2‖) :=
          mul_le_mul_of_nonneg_left hd (norm_nonneg _)
      _ = 2 * ‖q.2‖ * ‖q.1 - (β ‖q.1‖ : ℂ) * q.2‖ := by ring
  have h1 : ‖deriv β ‖q.1‖ * ‖q.1‖⁻¹ * ⟪q.1, v.1⟫_ℝ‖ ≤ |deriv β ‖q.1‖| * ‖v‖ := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hn), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [inv_mul_le_iff₀ hn]
    exact (abs_real_inner_le_norm q.1 v.1).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le v) hn.le)
  rw [pairTwist_apply, norm_smul]
  calc _ ≤ |deriv β ‖q.1‖| * ‖v‖ * (2 * ‖q.2‖) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- The twist is smooth where `w` is small against `a`. -/
theorem contDiffAt_pairTwist (hβc : ContDiff ℝ ∞ β) (hβ : β ‖q.1‖ ∈ Icc (0 : ℝ) 1)
    (hw : 2 * ‖q.2‖ ≤ ‖q.1‖) (ha : q.1 ≠ 0) : ContDiffAt ℝ ∞ (pairTwist β) q := by
  have hn : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => ‖p.1‖) q := contDiffAt_fst.norm ℝ ha
  have hd : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => deriv β ‖p.1‖) q :=
    (contDiff_infty_iff_deriv.1 hβc).2.contDiffAt.comp q hn
  have hb : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => (β ‖p.1‖ : ℂ)) q :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp q (hβc.contDiffAt.comp q hn)
  have hi : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => ‖p.1‖⁻¹) q := hn.inv (norm_ne_zero_iff.2 ha)
  have hs : ContDiffAt ℝ ∞
      (fun p : ℂ × ℂ => (innerSL ℝ p.1).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) q :=
    ((innerSL ℝ (E := ℂ)).contDiff.contDiffAt.comp q contDiffAt_fst).clm_comp contDiffAt_const
  refine ((hd.mul hi).smul hs).smulRight ?_
  simp only [div_eq_mul_inv]
  exact ((contDiffAt_snd (𝕜 := ℝ)).mul
    (((contDiffAt_fst.sub (hb.mul contDiffAt_snd))).inv (denom_ne_zero hβ hw ha))).smul
    (contDiffAt_fst.prodMk contDiffAt_snd.neg)

/-- The derivative of `a + β(‖a‖) w`. -/
theorem hasFDerivAt_sum (hβc : ContDiff ℝ ∞ β) (ha : q.1 ≠ 0) :
    HasFDerivAt (fun p : ℂ × ℂ => p.1 + (β ‖p.1‖ : ℂ) * p.2)
      (ContinuousLinearMap.fst ℝ ℂ ℂ + ((β ‖q.1‖ : ℂ) • ContinuousLinearMap.snd ℝ ℂ ℂ +
        q.2 • Complex.ofRealCLM.comp ((deriv β ‖q.1‖ * ‖q.1‖⁻¹) •
          (innerSL ℝ q.1).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)))) q := by
  have hn : HasFDerivAt (fun a : ℂ => ‖a‖) (‖q.1‖⁻¹ • innerSL ℝ q.1) q.1 := by
    have h := (hasStrictFDerivAt_norm_sq q.1).hasFDerivAt.sqrt
      (pow_ne_zero 2 (norm_ne_zero_iff.2 ha))
    rw [Real.sqrt_sq (norm_nonneg _)] at h
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun a => (Real.sqrt_sq (norm_nonneg a)).symm)
    ext v
    simp
    field_simp
  have hb : HasFDerivAt (fun p : ℂ × ℂ => β ‖p.1‖)
      ((deriv β ‖q.1‖ * ‖q.1‖⁻¹) • (innerSL ℝ q.1).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) q := by
    have h := (hβc.differentiable (by simp) ‖q.1‖).hasDerivAt.comp_hasFDerivAt q
      (hn.comp q hasFDerivAt_fst)
    refine h.congr_fderiv ?_
    rw [ContinuousLinearMap.smul_comp, smul_smul]
  exact hasFDerivAt_fst.add ((Complex.ofRealCLM.hasFDerivAt.comp q hb).mul hasFDerivAt_snd)

/-- **Where the twist is whole, `a + β(‖a‖) w` is holomorphic** for the conjugated structure. -/
theorem fderiv_sum_conjI (hβc : ContDiff ℝ ∞ β) (hβ : β ‖q.1‖ ∈ Icc (0 : ℝ) 1)
    (hw : 2 * ‖q.2‖ ≤ ‖q.1‖) (ha : q.1 ≠ 0) (hu : IsUnit (1 + pairTwist β q)) (v : ℂ × ℂ) :
    fderiv ℝ (fun p : ℂ × ℂ => p.1 + (β ‖p.1‖ : ℂ) * p.2) q (conjI (pairTwist β q) v) =
      Complex.I * fderiv ℝ (fun p : ℂ × ℂ => p.1 + (β ‖p.1‖ : ℂ) * p.2) q v := by
  have key : ∀ u : ℂ × ℂ, fderiv ℝ (fun p : ℂ × ℂ => p.1 + (β ‖p.1‖ : ℂ) * p.2) q u =
      ((1 + pairTwist β q) u).1 + (β ‖q.1‖ : ℂ) * ((1 + pairTwist β q) u).2 := fun u => by
    have hd := denom_ne_zero hβ hw ha
    rw [(hasFDerivAt_sum hβc ha).fderiv]
    simp only [add_apply, one_apply_eq_self, pairTwist_apply, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, Complex.real_smul, smul_eq_mul, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Complex.ofRealCLM_apply, innerSL_apply_apply, Complex.ofReal_mul]
    field_simp
    ring
  rw [key, key, show (1 + pairTwist β q) (conjI (pairTwist β q) v) =
    Scaling.mulI (ℂ × ℂ) ((1 + pairTwist β q) v) from
    ContinuousLinearMap.ext_iff.1 (one_add_mul_conjI hu) v]
  rw [show ∀ z : ℂ × ℂ, Scaling.mulI (ℂ × ℂ) z = Complex.I • z from fun _ => rfl,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul]
  ring

/-- **The product is holomorphic** for the structure conjugated by any multiple of the twist. -/
theorem product_conjI (ρ : ℝ) (hu : IsUnit (1 + ρ • pairTwist β q)) (v : ℂ × ℂ) :
    q.1 * (conjI (ρ • pairTwist β q) v).2 + q.2 * (conjI (ρ • pairTwist β q) v).1 =
      Complex.I * (q.1 * v.2 + q.2 * v.1) := by
  have hP : ∀ u : ℂ × ℂ, q.1 * ((1 + ρ • pairTwist β q) u).2 +
      q.2 * ((1 + ρ • pairTwist β q) u).1 = q.1 * u.2 + q.2 * u.1 := fun u => by
    have h := mul_pairTwist β q u
    simp only [add_apply, one_apply_eq_self, smul_apply, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, Complex.real_smul]
    linear_combination (ρ : ℂ) * h
  rw [← hP, show (1 + ρ • pairTwist β q) (conjI (ρ • pairTwist β q) v) =
    Scaling.mulI (ℂ × ℂ) ((1 + ρ • pairTwist β q) v) from
    ContinuousLinearMap.ext_iff.1 (one_add_mul_conjI hu) v]
  rw [show ∀ z : ℂ × ℂ, Scaling.mulI (ℂ × ℂ) z = Complex.I • z from fun _ => rfl,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, ← hP v]
  ring

end FloerAnalysis.Link

end
