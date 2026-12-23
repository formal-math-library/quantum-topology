/-
Weighted transfers between the coordinates of the strip and of a puncture on its edge.
-/
import Canon.Lemmas.FloerAnalysis.LP.Embedding
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedSpace
import Canon.Lemmas.FloerAnalysis.TRI.WeightedSubstitution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Weights at a puncture

Let `c i` be a puncture on the left edge of the strip and `w = cornerMap c z` its coordinate, in
which the puncture is the end `Im → -∞`.  A section of class `W^{1,p}`, `2 < p`, of the strip
becomes one in the coordinate after multiplication by `ψ (exp (2π t)) exp (ε t)`, `0 < ε`, with
`t = Im w`; a section in the coordinate becomes one of the strip after multiplication by
`ψ |e - 1|^{a / π}` for `π (1 - 2 / p) ≤ a`.

## Main definitions

* `FloerAnalysis.endWeight`, `FloerAnalysis.cornerWeight`: the two weights.

## Main results

* `FloerAnalysis.exists_endWeight_transfer`: from the strip to the coordinate.
* `FloerAnalysis.exists_cornerWeight_transfer`: from the coordinate to the strip.
-/

open MeasureTheory Set Filter Topology HeegaardFloer Complex
open scoped Real ContDiff ENNReal NNReal ComplexConjugate

noncomputable section

namespace FloerAnalysis

/-- The weight in the coordinate at a puncture. -/
def endWeight (ψ : ℝ → ℝ) (ε : ℝ) (x : ℝ × ℝ) : ℝ :=
  endCut ψ x * Real.exp (ε * x.2)

/-- The weight at the puncture `c i` of the strip. -/
def cornerWeight (ψ : ℝ → ℝ) (c q : ℝ) (x : ℝ × ℝ) : ℝ :=
  punctureCut ψ c x * cornerSize c (equivRealProdCLM.symm x) ^ q

variable {ψ : ℝ → ℝ} {δ ε c q : ℝ}

/-- Where a differentiable function vanishes from `δ` on, so does its derivative. -/
theorem deriv_eq_zero_of_eq_zero_above (hψ : Differentiable ℝ ψ) (hψ0 : ∀ r, δ ≤ r → ψ r = 0)
    {r : ℝ} (hr : δ ≤ r) : deriv ψ r = 0 :=
  (uniqueDiffWithinAt_Ici r).eq_deriv _ (hψ r).hasDerivAt.hasDerivWithinAt
    ((hasDerivWithinAt_const r (Ici r) (0 : ℝ)).congr (fun s hs => hψ0 s (hr.trans hs)) (hψ0 r hr))

/-- A smooth function and its derivative are bounded on `[0, 1]`. -/
theorem exists_bound_cutoff (hψ : ContDiff ℝ ∞ ψ) :
    ∃ B, 0 ≤ B ∧ ∀ r ∈ Icc (0 : ℝ) 1, |ψ r| ≤ B ∧ |deriv ψ r| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hψ.continuous.prodMk (hψ.continuous_deriv (by simp))).continuousOn
  refine ⟨B, (norm_nonneg _).trans (hB 0 (left_mem_Icc.2 zero_le_one)), fun r hr => ?_⟩
  exact ⟨(norm_fst_le _).trans (hB r hr), (norm_snd_le _).trans (hB r hr)⟩

section End

/-- The weight in the coordinate is smooth. -/
theorem contDiff_endWeight (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (endWeight ψ ε) :=
  (contDiff_endCut hψ).mul (contDiff_const.mul contDiff_snd).exp

/-- The derivative of the weight in the coordinate depends on the height alone. -/
theorem hasFDerivAt_endWeight (hψ : Differentiable ℝ ψ) (x : ℝ × ℝ) :
    HasFDerivAt (endWeight ψ ε) (((2 * π * Real.exp (2 * π * x.2) *
      deriv ψ (Real.exp (2 * π * x.2)) + ε * ψ (Real.exp (2 * π * x.2))) * Real.exp (ε * x.2)) •
        ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
  have h : HasDerivAt (fun t : ℝ => ψ (Real.exp (2 * π * t)) * Real.exp (ε * t))
      ((2 * π * Real.exp (2 * π * x.2) * deriv ψ (Real.exp (2 * π * x.2)) +
        ε * ψ (Real.exp (2 * π * x.2))) * Real.exp (ε * x.2)) x.2 := by
    refine (((hψ _).hasDerivAt.comp x.2 ((hasDerivAt_id x.2).const_mul (2 * π)).exp).mul
      ((hasDerivAt_id x.2).const_mul ε).exp).congr_deriv ?_
    simp only [id_eq, mul_one, Function.comp_apply]
    ring
  exact h.comp_hasFDerivAt x (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt

/-- The weight in the coordinate and its derivative vanish at the height of the cutoff and
above. -/
theorem endWeight_eq_zero (hψ : Differentiable ℝ ψ) (hψ0 : ∀ r, δ ≤ r → ψ r = 0) {x : ℝ × ℝ}
    (hx : δ ≤ Real.exp (2 * π * x.2)) :
    endWeight ψ ε x = 0 ∧ fderiv ℝ (endWeight ψ ε) x = 0 := by
  rw [(hasFDerivAt_endWeight hψ x).fderiv, deriv_eq_zero_of_eq_zero_above hψ hψ0 hx]
  simp [endWeight, endCut, hψ0 _ hx]

/-- The weight in the coordinate decays with its derivative. -/
theorem exists_bound_endWeight (hψ : ContDiff ℝ ∞ ψ) (hε : 0 ≤ ε) :
    ∃ B, 0 ≤ B ∧ ∀ x : ℝ × ℝ, x.2 ≤ 0 → |endWeight ψ ε x| ≤ B * Real.exp (ε * x.2) ∧
      ‖fderiv ℝ (endWeight ψ ε) x‖ ≤ B * Real.exp (ε * x.2) := by
  obtain ⟨B, hB0, hB⟩ := exists_bound_cutoff hψ
  refine ⟨(1 + 2 * π + ε) * B, by positivity, fun x hx => ?_⟩
  set r := Real.exp (2 * π * x.2) with hr
  have hr1 : r ∈ Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])⟩
  obtain ⟨h1, h2⟩ := hB r hr1
  have he := (Real.exp_pos (ε * x.2)).le
  constructor
  · rw [endWeight, endCut, abs_mul, abs_of_nonneg he, ← hr]
    refine mul_le_mul_of_nonneg_right ?_ he
    nlinarith [Real.pi_pos]
  · rw [(hasFDerivAt_endWeight (hψ.differentiable (by simp)) x).fderiv, norm_smul, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg he, ← hr]
    refine (mul_le_of_le_one_right (by positivity) (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ)).trans ?_
    refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) he
    simp only [abs_mul, abs_two, abs_of_nonneg Real.pi_pos.le, abs_of_nonneg hr1.1,
      abs_of_nonneg hε]
    calc 2 * π * r * |deriv ψ r| + ε * |ψ r| ≤ 2 * π * 1 * B + ε * B := by
          have := hr1.2
          gcongr
      _ ≤ _ := by nlinarith

end End

section Puncture

/-- A point of the open strip has positive modulus. -/
theorem cornerSize_pos {z : ℂ} (hz : z ∈ complexStrip) : 0 < cornerSize c z :=
  exp_im_cornerMap hz ▸ Real.exp_pos _

/-- The weight at a puncture is continuous. -/
theorem continuous_cornerWeight (hψ : ContDiff ℝ ∞ ψ) (hq : 0 ≤ q) :
    Continuous (cornerWeight ψ c q) :=
  (contDiff_punctureCut hψ c).continuous.mul
    ((contDiff_cornerSize c).continuous.rpow_const fun _ => Or.inr hq)

/-- The weight at a puncture is smooth inside the strip. -/
theorem contDiffOn_cornerWeight (hψ : ContDiff ℝ ∞ ψ) :
    ContDiffOn ℝ ∞ (cornerWeight ψ c q) (interior strip) := fun _ hx =>
  ((contDiff_punctureCut hψ c).contDiffAt.mul ((contDiff_cornerSize c).contDiffAt.rpow_const_of_ne
    (cornerSize_pos (mem_interior_strip_iff.1 hx)).ne')).contDiffWithinAt

/-- Near the puncture the derivative of its coordinate is the inverse distance up to a bounded
factor. -/
theorem norm_cornerDeriv_mem_Icc {z : ℂ} (hz : z ∈ complexStrip) (h : cornerSize c z < 1 / 4) :
    ‖cornerExp c z‖ ≤ 2 ∧
      ‖cornerDeriv c z‖ ∈ Icc (1 / (2 * √(cornerSize c z))) (2 / √(cornerSize c z)) := by
  have hpos := cornerSize_pos (c := c) hz
  have hs : √(cornerSize c z) = ‖cornerExp c z - 1‖ := by
    rw [cornerSize, normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hd : ‖cornerExp c z - 1‖ < 1 / 2 := by
    rw [cornerSize, normSq_eq_norm_sq] at h
    nlinarith [norm_nonneg (cornerExp c z - 1)]
  have h1 := abs_le.1 (abs_norm_sub_norm_le (cornerExp c z) 1)
  rw [norm_one] at h1
  have h0 : 0 < ‖cornerExp c z - 1‖ := hs ▸ Real.sqrt_pos.2 hpos
  refine ⟨by linarith [h1.2], ?_, ?_⟩
  · rw [cornerDeriv, norm_div, norm_sub_rev, hs, div_le_div_iff₀ (by positivity) h0]
    nlinarith [h1.1]
  · rw [cornerDeriv, norm_div, norm_sub_rev, hs]
    gcongr
    linarith [h1.2]

/-- The differential of the modulus is at most a multiple of its square root. -/
theorem exists_hasFDerivAt_cornerSize (c : ℝ) (x : ℝ × ℝ) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ,
      HasFDerivAt (fun x => cornerSize c (equivRealProdCLM.symm x)) L x ∧
      ‖L‖ ≤ 4 * π * ‖cornerExp c (equivRealProdCLM.symm x)‖ *
        √(cornerSize c (equivRealProdCLM.symm x)) := by
  set z := equivRealProdCLM.symm x
  have h : HasDerivAt (fun z => cornerExp c z - 1) (cornerExp c z * (π * I)) z := by
    simpa [cornerExp] using!
      (((hasDerivAt_id z).sub_const (c * I : ℂ)).const_mul (π * I : ℂ)).cexp.sub_const 1
  set f' := ((ContinuousLinearMap.toSpanSingleton ℂ
    (cornerExp c z * (π * I))).restrictScalars ℝ).comp
    equivRealProdCLM.symm.toContinuousLinearMap
  have hf : HasFDerivAt (fun x => cornerExp c (equivRealProdCLM.symm x) - 1) f' x :=
    (h.hasFDerivAt.restrictScalars ℝ).comp x equivRealProdCLM.symm.hasFDerivAt
  refine ⟨(2 : ℕ) • (innerSL ℝ (cornerExp c z - 1)).comp f', ?_, ?_⟩
  · simpa [cornerSize, normSq_eq_norm_sq, z] using! hf.norm_sq
  have hs : √(cornerSize c z) = ‖cornerExp c z - 1‖ := by
    rw [cornerSize, normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hf' : ‖f'‖ ≤ 2 * π * ‖cornerExp c z‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hv : ‖equivRealProdCLM.symm v‖ ≤ 2 * ‖v‖ := by
      refine (norm_le_abs_re_add_abs_im _).trans ?_
      simp only [equivRealProdCLM_symm_apply, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
        I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
      exact (add_le_add (norm_fst_le v) (norm_snd_le v)).trans_eq (two_mul _).symm
    simp only [f', ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, norm_mul, norm_real, norm_I, mul_one,
      Real.norm_of_nonneg Real.pi_pos.le, ContinuousLinearEquiv.coe_coe]
    calc ‖equivRealProdCLM.symm v‖ * (‖cornerExp c z‖ * π)
        ≤ 2 * ‖v‖ * (‖cornerExp c z‖ * π) := mul_le_mul_of_nonneg_right hv (by positivity)
      _ = _ := by ring
  refine norm_nsmul_le.trans ?_
  rw [Nat.cast_ofNat, hs]
  refine (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (innerSL_apply_norm ℝ _).le hf' (norm_nonneg _) (norm_nonneg _))) zero_le_two).trans
    (le_of_eq ?_)
  ring

/-- Inside the strip away from the puncture the weight vanishes with its derivative. -/
theorem cornerWeight_eq_zero (hψ : Differentiable ℝ ψ) (hψ0 : ∀ r, δ ≤ r → ψ r = 0)
    {x : ℝ × ℝ} (hx : x ∈ interior strip) (h : δ ≤ cornerSize c (equivRealProdCLM.symm x)) :
    cornerWeight ψ c q x = 0 ∧ fderiv ℝ (cornerWeight ψ c q) x = 0 := by
  obtain ⟨L, hL, -⟩ := exists_hasFDerivAt_cornerSize c x
  have hd := ((hψ _).hasDerivAt.mul (Real.hasDerivAt_rpow_const (p := q)
    (Or.inl (cornerSize_pos (mem_interior_strip_iff.1 hx)).ne'))).comp_hasFDerivAt x hL
  refine ⟨by simp [cornerWeight, punctureCut, hψ0 _ h], ?_⟩
  rw [show fderiv ℝ (cornerWeight ψ c q) x = _ from hd.fderiv,
    deriv_eq_zero_of_eq_zero_above hψ hψ0 h, hψ0 _ h]
  simp

/-- **Size of the weight at a puncture.**  If `1/2 - 1/p ≤ q` the power `p` of the weight, of its
product with the derivative of the coordinate and of its differential are bounded by the
Jacobian. -/
theorem exists_bound_cornerWeight (hψ : ContDiff ℝ ∞ ψ) (hq0 : 0 < q) {p : ℝ} (hp : 0 < p)
    (hq : 1 / 2 - 1 / p ≤ q) (c : ℝ) :
    ∃ K, ∀ x ∈ punctureRegion c,
      (|cornerWeight ψ c q x| * (1 + 2 * ‖cornerDeriv c (equivRealProdCLM.symm x)‖) +
        ‖fderiv ℝ (cornerWeight ψ c q) x‖) ^ p ≤
      K * |(planeMul (cornerDeriv c (equivRealProdCLM.symm x))).det| := by
  obtain ⟨B, hB0, hB⟩ := exists_bound_cutoff hψ
  set K := B * 5 + 8 * π * B * (1 + q)
  refine ⟨4 * K ^ p, fun x hx => ?_⟩
  have hz := mem_interior_strip_iff.1 hx.1
  obtain ⟨he, hlo, hhi⟩ := norm_cornerDeriv_mem_Icc hz (hx.2.trans (by norm_num))
  have hr0 := cornerSize_pos (c := c) hz
  obtain ⟨L, hL, hLn⟩ := exists_hasFDerivAt_cornerSize c x
  set r := cornerSize c (equivRealProdCLM.symm x) with hr
  have hr1 : r ≤ 1 := (hx.2.trans (by norm_num)).le
  obtain ⟨hψ1, hψ2⟩ := hB r ⟨hr0.le, hr1⟩
  have hd := ((hψ.differentiable (by simp) _).hasDerivAt.mul (Real.hasDerivAt_rpow_const (p := q)
    (Or.inl hr0.ne'))).comp_hasFDerivAt x hL
  set u := r ^ (q - 1 / 2) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg hr0.le _
  have hs : √r = r ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow r
  have h1 : r ^ q ≤ u := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by linarith)
  have h2 : r ^ q / √r = u := by rw [hs, ← Real.rpow_sub hr0]
  have h3 : r ^ (q - 1) * √r = u := by
    rw [hs, ← Real.rpow_add hr0, hu]
    ring_nf
  have h4 : r ^ q * √r ≤ u :=
    (mul_le_of_le_one_right (Real.rpow_nonneg hr0.le _) (Real.sqrt_le_one.2 hr1)).trans h1
  have hHle : |cornerWeight ψ c q x| ≤ B * r ^ q := by
    rw [cornerWeight, punctureCut, ← hr, abs_mul, abs_of_nonneg (Real.rpow_nonneg hr0.le _)]
    exact mul_le_mul_of_nonneg_right hψ1 (Real.rpow_nonneg hr0.le _)
  have hDle : ‖fderiv ℝ (cornerWeight ψ c q) x‖ ≤ 8 * π * B * (1 + q) * u := by
    rw [show fderiv ℝ (cornerWeight ψ c q) x = _ from hd.fderiv, norm_smul, Real.norm_eq_abs]
    calc |deriv ψ r * r ^ q + ψ r * (q * r ^ (q - 1))| * ‖L‖
        ≤ (B * r ^ q + B * (q * r ^ (q - 1))) * (8 * π * √r) := by
          refine mul_le_mul ((abs_add_le _ _).trans ?_) (hLn.trans ?_) (norm_nonneg _)
            (by positivity)
          · simp only [abs_mul, abs_of_nonneg hq0.le, abs_of_nonneg (Real.rpow_nonneg hr0.le _)]
            gcongr
          · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity))
              (Real.sqrt_nonneg _)).trans_eq (by ring)
      _ = 8 * π * B * (r ^ q * √r + q * (r ^ (q - 1) * √r)) := by ring
      _ ≤ 8 * π * B * (u + q * u) := by rw [h3]; gcongr
      _ = _ := by ring
  have hsum : |cornerWeight ψ c q x| * (1 + 2 * ‖cornerDeriv c (equivRealProdCLM.symm x)‖) +
      ‖fderiv ℝ (cornerWeight ψ c q) x‖ ≤ K * u := by
    calc _ ≤ B * r ^ q * (1 + 2 * (2 / √r)) + 8 * π * B * (1 + q) * u := by gcongr
      _ = B * (r ^ q + 4 * (r ^ q / √r)) + 8 * π * B * (1 + q) * u := by ring
      _ ≤ B * (u + 4 * u) + 8 * π * B * (1 + q) * u := by rw [h2]; gcongr
      _ = _ := by ring
  have hup : u ^ p ≤ r⁻¹ := by
    rw [hu, ← Real.rpow_mul hr0.le, ← Real.rpow_neg_one]
    refine Real.rpow_le_rpow_of_exponent_ge hr0 hr1 ?_
    have := mul_le_mul_of_nonneg_right hq hp.le
    rw [sub_mul, div_mul_cancel₀ _ hp.ne'] at this
    linarith
  refine (Real.rpow_le_rpow (by positivity) hsum hp.le).trans ?_
  rw [Real.mul_rpow (by positivity) hu0, det_planeMul, abs_of_nonneg (sq_nonneg _)]
  have hlo2 : r⁻¹ ≤ 4 * ‖cornerDeriv c (equivRealProdCLM.symm x)‖ ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hlo 2
    rw [div_pow, mul_pow, Real.sq_sqrt hr0.le, one_pow, one_div, mul_inv] at h
    norm_num at h ⊢
    linarith
  calc K ^ p * u ^ p ≤ K ^ p * (4 * ‖cornerDeriv c (equivRealProdCLM.symm x)‖ ^ 2) := by
        gcongr
        exact hup.trans hlo2
    _ = _ := by ring

end Puncture

section Maps

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The action on jets without its part on values is bounded by the size of the change of
variable. -/
theorem norm_jetPull_sub_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (h : ℝ)
    (L : ℝ × ℝ →L[ℝ] ℝ) (k : ℂ) :
    ‖jetPull (V := V) h L k - jetPull h L 0‖ ≤ 2 * (|h| * ‖k‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun j => ?_
  have ha : ‖j.2.1‖ ≤ ‖j‖ := (norm_fst_le j.2).trans (norm_snd_le j)
  have hb : ‖j.2.2‖ ≤ ‖j‖ := (norm_snd_le j.2).trans (norm_snd_le j)
  have hre := Complex.abs_re_le_norm k
  have him := Complex.abs_im_le_norm k
  simp only [sub_apply, jetPull_apply, zero_re, zero_im, mul_zero, neg_zero, zero_smul, zero_add,
    Prod.mk_sub_mk, sub_self, add_sub_cancel_right]
  refine max_le (by rw [norm_zero]; positivity) (max_le ?_ ?_)
  · refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, Real.norm_eq_abs, abs_mul]
    calc |h| * |k.re| * ‖j.2.1‖ + |h| * |k.im| * ‖j.2.2‖
        ≤ |h| * ‖k‖ * ‖j‖ + |h| * ‖k‖ * ‖j‖ := by gcongr
      _ = _ := by ring
  · refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg]
    calc |h| * |k.im| * ‖j.2.1‖ + |h| * |k.re| * ‖j.2.2‖
        ≤ |h| * ‖k‖ * ‖j‖ + |h| * ‖k‖ * ‖j‖ := by gcongr
      _ = _ := by ring

/-- An exponential of positive rate is of class `L^p` on the lower half of the strip. -/
theorem memLp_exp_indicator (hp : p ≠ ⊤) (hε : 0 < ε) :
    MemLp ({x : ℝ × ℝ | x.2 ≤ 0}.indicator fun x => Real.exp (ε * x.2)) p
      (volume.restrict strip) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hS : MeasurableSet {x : ℝ × ℝ | x.2 ≤ 0} := measurableSet_le measurable_snd measurable_const
  have hm : AEStronglyMeasurable ({x : ℝ × ℝ | x.2 ≤ 0}.indicator fun x => Real.exp (ε * x.2))
      (volume.restrict strip) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).stronglyMeasurable.indicator
      hS).aestronglyMeasurable
  rw [← integrable_norm_rpow_iff hm hp0 hp, strip, Measure.volume_eq_prod, ← Measure.prod_restrict,
    Measure.restrict_univ]
  have hi : Integrable (fun t : ℝ => (Iic (0 : ℝ)).indicator
      (fun t => Real.exp (p.toReal * ε * t)) t) volume :=
    (integrable_indicator_iff measurableSet_Iic).2 (integrableOn_exp_mul_Iic (by positivity) 0)
  have hc : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Icc (0 : ℝ) 1)) :=
    integrableOn_const (by simp)
  refine (hc.mul_prod hi).congr (.of_forall fun x => ?_)
  by_cases hx : x.2 ≤ 0
  · simp only [indicator_of_mem (show x.2 ∈ Iic (0 : ℝ) from hx),
      indicator_of_mem (show x ∈ {x : ℝ × ℝ | x.2 ≤ 0} from hx), one_mul,
      Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_mul]
    ring_nf
  · simp [hx, Real.zero_rpow hp'.ne']

variable {R : Submodule ℝ (Fin d → ℂ)}

/-- The jet of a section of the strip, as a class for the measure of the strip. -/
abbrev chartJet (ξ : Punctured.chartSpace R p) :
    Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict strip) :=
  ξ

/-- Below a puncture the derivative of the inverse coordinate has modulus at most one and is not
zero, and the height is negative. -/
theorem norm_deriv_cornerInv_le_one (c : ℝ) {x : ℝ × ℝ} (hx : x ∈ endRegion) :
    0 < ‖deriv (cornerInv c) (equivRealProdCLM.symm x)‖ ∧
      ‖deriv (cornerInv c) (equivRealProdCLM.symm x)‖ ≤ 1 ∧ x.2 ≤ 0 := by
  have h2 := hx.2
  rw [show 2 * π * x.2 = π * x.2 + π * x.2 by ring, Real.exp_add] at h2
  have h3 : Real.exp (π * x.2) < 1 / 2 := by nlinarith [Real.exp_pos (π * x.2)]
  have h0 : x.2 ≤ 0 := by
    have := Real.add_one_le_exp (π * x.2)
    nlinarith [Real.pi_pos]
  have hw := mem_interior_strip_iff.1 hx.1
  have hn : ‖cexp (-(π * I * equivRealProdCLM.symm x))‖ = Real.exp (π * x.2) := by
    rw [norm_exp]
    simp [equivRealProdCLM_symm_apply]
  have hne : (1 : ℂ) - cexp (-(π * I * equivRealProdCLM.symm x)) ≠ 0 :=
    sub_ne_zero.2 (Ne.symm (exp_neg_ne_one hw))
  rw [(hasDerivAt_cornerInv (c := c) hw).deriv, norm_div, hn]
  refine ⟨div_pos (Real.exp_pos _) (norm_pos_iff.2 hne),
    (div_le_one (norm_pos_iff.2 hne)).2 ?_, h0⟩
  have h1 := norm_sub_norm_le (1 : ℂ) (cexp (-(π * I * equivRealProdCLM.symm x)))
  rw [norm_one, hn] at h1
  linarith

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- A field bounded by the derivative of the inverse coordinate gives a bounded substitution from
the strip to the part below a puncture. -/
theorem exists_substitution_endRegion (hp : 2 < p) (hp' : p ≠ ⊤) (c : ℝ)
    {m : ℝ × ℝ → F →L[ℝ] G} (hm : StronglyMeasurable m) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x ∈ endRegion, ‖m x‖ ≤ B * ‖deriv (cornerInv c) (equivRealProdCLM.symm x)‖) :
    ∃ T : Lp F p (volume.restrict strip) →L[ℝ] Lp G p (volume.restrict strip),
      ∀ f, T f =ᵐ[volume.restrict strip]
        endRegion.indicator fun x => m x (f (holoMap (cornerInv c) x)) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have hp2 : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp.le
  refine exists_substitution_of_pow_le_det
    (τ' := fun x => planeMul (deriv (cornerInv c) (equivRealProdCLM.symm x))) hp'
    (measurableSet_regions c).1 (fun x hx => interior_subset hx.1)
    (fun x hx => (hasFDerivAt_holoMap
      (hasDerivAt_cornerInv (mem_interior_strip_iff.1 hx.1)).differentiableAt.hasDerivAt
      ).hasFDerivWithinAt)
    (fun x hx y hy he => ?_) (fun x hx => interior_subset ((mapsTo_regions c).2 hx).1)
    (fun x hx => ?_) hm.aestronglyMeasurable (C := B ^ p.toReal) fun x hx => ?_
  · have := congrArg (fun z => cornerMap c (equivRealProdCLM.symm z)) he
    simp only [holoMap, ContinuousLinearEquiv.symm_apply_apply,
      cornerMap_cornerInv (mem_interior_strip_iff.1 hx.1),
      cornerMap_cornerInv (mem_interior_strip_iff.1 hy.1)] at this
    exact equivRealProdCLM.symm.injective this
  · rw [det_planeMul]
    exact (pow_pos (norm_deriv_cornerInv_le_one c hx).1 2).ne'
  · obtain ⟨h0, h1, -⟩ := norm_deriv_cornerInv_le_one c hx
    refine (Real.rpow_le_rpow (norm_nonneg _) (hb x hx) (by linarith)).trans ?_
    rw [Real.mul_rpow hB (norm_nonneg _), det_planeMul, abs_of_nonneg (sq_nonneg _),
      ← Real.rpow_two]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge h0 h1 hp2) (by positivity)

/-- The values of a weighted section in the coordinate, with the part of the derivatives that they
give, as an operator: they decay as the weight does, since sections are bounded. -/
theorem exists_endWeight_values (hp : 2 < p) (hp' : p ≠ ⊤) (c : ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hε : 0 < ε) :
    ∃ N : Punctured.chartSpace R p →L[ℝ]
        Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict strip),
      ∀ ξ, N ξ =ᵐ[volume.restrict strip] endRegion.indicator fun x =>
        (endWeight ψ ε x • CR.rep ξ (holoMap (cornerInv c) x),
          fderiv ℝ (endWeight ψ ε) x (1, 0) • CR.rep ξ (holoMap (cornerInv c) x),
          fderiv ℝ (endWeight ψ ε) x (0, 1) • CR.rep ξ (holoMap (cornerInv c) x)) := by
  set h := endWeight ψ ε
  obtain ⟨B, hB0, hB⟩ := exists_bound_endWeight (ψ := ψ) hψ hε.le
  have hhs : ContDiff ℝ ∞ h := contDiff_endWeight hψ
  have hA := (measurableSet_regions c).1
  have hmaps : MapsTo (holoMap (cornerInv c)) endRegion strip := fun x hx =>
    interior_subset ((mapsTo_regions c).2 hx).1
  have hτ : ContinuousOn (holoMap (cornerInv c)) endRegion := fun x hx =>
    (hasFDerivAt_holoMap (hasDerivAt_cornerInv
      (mem_interior_strip_iff.1 hx.1))).continuousAt.continuousWithinAt
  obtain ⟨C, hC0, hC⟩ := LP.exists_bound_of_mem_sobolevSpace (V := Fin d → ℂ) hp hp'
  set g := {x : ℝ × ℝ | x.2 ≤ 0}.indicator fun x => Real.exp (ε * x.2)
  have hg : MemLp g p (volume.restrict strip) := memLp_exp_indicator hp' hε
  refine exists_continuousLinearMap_toLp _ (fun ξ η => .of_forall fun x => ?_)
    (fun r ξ => .of_forall fun x => ?_)
    (C := 2 * B * C * (eLpNorm g p (volume.restrict strip)).toReal) (by positivity) (fun ξ => ?_)
    fun ξ => ?_
  · by_cases hx : x ∈ endRegion
    · simp [hx, show CR.rep (ξ + η) = CR.rep ξ + CR.rep η from map_add _ ξ η]
    · simp [hx]
  · by_cases hx : x ∈ endRegion
    · simp [hx, show CR.rep (r • ξ) = r • CR.rep ξ from map_smul _ r ξ, smul_comm r]
    · simp [hx]
  · refine (aestronglyMeasurable_indicator_iff hA).2 ?_
    rw [Measure.restrict_restrict_of_subset fun x hx => interior_subset hx.1]
    have hcont : ContinuousOn (fun x => CR.rep ξ (holoMap (cornerInv c) x)) endRegion :=
      (CR.continuousOn_rep ξ).comp hτ hmaps
    have hdh : ∀ v, Continuous fun x => fderiv ℝ h x v := fun v =>
      (hhs.continuous_fderiv (by simp)).clm_apply continuous_const
    exact ((hhs.continuous.continuousOn.smul hcont).prodMk (((hdh _).continuousOn.smul hcont).prodMk
      ((hdh _).continuousOn.smul hcont))).aestronglyMeasurable hA
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := g) (c := 2 * B * C * ‖ξ‖)
    (.of_forall fun x => ?_) p).trans_eq ?_
  · by_cases hx : x ∈ endRegion
    · have hx0 := (norm_deriv_cornerInv_le_one c hx).2.2
      obtain ⟨h1, h2⟩ := hB x hx0
      have hu := (hC (CR.jet ξ) ξ.2.1 (CR.rep ξ) (CR.continuousOn_rep ξ) (CR.rep_ae_eq ξ)).1 _
        (hmaps hx)
      rw [indicator_of_mem hx, show g x = Real.exp (ε * x.2) from
        indicator_of_mem (show x ∈ {x : ℝ × ℝ | x.2 ≤ 0} from hx0) _,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have hdv : ∀ v : ℝ × ℝ, ‖v‖ ≤ 1 → |fderiv ℝ h x v| ≤ B * Real.exp (ε * x.2) := fun v hv =>
        ((fderiv ℝ h x).unit_le_opNorm v hv).trans h2
      have key : ∀ {r : ℝ}, |r| ≤ B * Real.exp (ε * x.2) →
          ‖r • CR.rep ξ (holoMap (cornerInv c) x)‖ ≤ 2 * B * C * ‖ξ‖ * Real.exp (ε * x.2) := by
        intro r hr
        rw [norm_smul, Real.norm_eq_abs]
        refine (mul_le_mul hr hu (norm_nonneg _) (by positivity)).trans ?_
        refine le_of_eq_of_le (show _ = 1 * (B * C * ‖ξ‖ * Real.exp (ε * x.2)) from ?_)
          ((mul_le_mul_of_nonneg_right one_le_two (by positivity)).trans_eq (by ring))
        show B * Real.exp (ε * x.2) * (C * ‖CR.jet ξ‖) = _
        rw [show ‖CR.jet ξ‖ = ‖ξ‖ from rfl]
        ring
      exact max_le (key h1) (max_le (key (hdv _ (by simp [Prod.norm_def])))
        (key (hdv _ (by simp [Prod.norm_def]))))
    · rw [indicator_of_notMem hx, norm_zero]
      positivity
  · rw [← ENNReal.ofReal_toReal hg.2.ne, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal hg.2.ne]
    ring_nf

/-- **From the strip to the coordinate at a puncture.**  After multiplication by the weight
`ψ (exp (2π t)) exp (ε t)` sections of the strip are sections in the coordinate. -/
theorem exists_endWeight_transfer (hp : 2 < p) (hp' : p ≠ ⊤) (c : ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hδ : δ ≤ 1 / 12) (hψ0 : ∀ r, δ ≤ r → ψ r = 0) (hε : 0 < ε) :
    ∃ M : Punctured.chartSpace R p →L[ℝ] Punctured.chartSpace R p,
      ∀ ξ, ∀ᵐ x ∂volume.restrict strip, chartJet (M ξ) x =
        jetPull (endWeight ψ ε x) (fderiv ℝ (endWeight ψ ε) x)
          (deriv (cornerInv c) (equivRealProdCLM.symm x))
          (chartJet ξ (holoMap (cornerInv c) x)) := by
  have hψd := hψ.differentiable (by simp)
  set h := endWeight ψ ε
  set k : ℝ × ℝ → ℂ := fun x => deriv (cornerInv c) (equivRealProdCLM.symm x)
  have hhs : ContDiff ℝ ∞ h := contDiff_endWeight hψ
  obtain ⟨B, hB0, hB⟩ := exists_bound_endWeight (ψ := ψ) hψ hε.le
  have hbk : ∀ x ∈ endRegion, |h x| * ‖k x‖ ≤ B * ‖k x‖ := fun x hx => by
    have hx0 := (norm_deriv_cornerInv_le_one c hx).2.2
    refine mul_le_mul_of_nonneg_right ((hB x hx0).1.trans ?_) (norm_nonneg _)
    exact mul_le_of_le_one_right hB0 (Real.exp_le_one_iff.2 (by nlinarith))
  have hmh : Measurable h := hhs.continuous.measurable
  have hmd : ∀ v, Measurable fun x => fderiv ℝ h x v := fun v =>
    ((hhs.continuous_fderiv (by simp)).clm_apply continuous_const).measurable
  have hmk : Measurable k :=
    (measurable_deriv _).comp equivRealProdCLM.symm.continuous.measurable
  obtain ⟨T, hT⟩ := exists_substitution_endRegion (p := p) hp hp' c
    ((stronglyMeasurable_jetPull (V := Fin d → ℂ) hmh hmd hmk).sub
      (stronglyMeasurable_jetPull hmh hmd measurable_const)) (B := 2 * B) (by positivity)
    fun x hx => (norm_jetPull_sub_le (h x) (fderiv ℝ h x) (k x)).trans (by linarith [hbk x hx])
  set W := Punctured.chartSpace R p
  obtain ⟨N, hN⟩ := exists_endWeight_values (R := R) hp hp' c hψ hε
  have hoff : ∀ x ∈ interior strip, x ∉ endRegion → h x = 0 ∧ fderiv ℝ h x = 0 := fun x hx hn =>
    endWeight_eq_zero hψd hψ0 (hδ.trans (not_lt.1 fun hlt => hn ⟨hx, hlt⟩))
  have hS : DifferentiableOn ℂ (cornerMap c) complexStrip := fun z hz =>
    (hasDerivAt_cornerMap hz).differentiableAt.differentiableWithinAt
  have hT' : DifferentiableOn ℂ (cornerInv c) complexStrip := fun z hz =>
    (hasDerivAt_cornerInv hz).differentiableAt.differentiableWithinAt
  have he : ∀ ξ : W, ∀ᵐ x ∂volume.restrict strip, (T.comp W.subtypeL + N) ξ x =
      jetPull (h x) (fderiv ℝ h x) (k x) (CR.jet ξ (holoMap (cornerInv c) x)) := fun ξ => by
    filter_upwards [Lp.coeFn_add (T (CR.jet ξ)) (N ξ), hT (CR.jet ξ), hN ξ,
      ae_comp_holoMap hS mapsTo_cornerInv cornerMap_cornerInv (CR.rep_ae_eq ξ),
      ae_restrict_mem_interior] with x h1 h2 h3 h4 hx
    change (T (CR.jet ξ) + N ξ) x = _
    rw [h1, Pi.add_apply, h2, h3]
    by_cases hxA : x ∈ endRegion
    · simp only [indicator_of_mem hxA, ← h4]
      simp [k, h]
      exact ⟨rfl, rfl⟩
    · simp only [indicator_of_notMem hxA, add_zero, (hoff x hx hxA).1, (hoff x hx hxA).2,
        Punctured.jetPull_zero, zero_apply]
  have hO : IsOpen {x : ℝ × ℝ | x.2 < 0} := isOpen_lt continuous_snd continuous_const
  have hre : ∀ {x : ℝ × ℝ}, x ∈ strip → (equivRealProdCLM.symm x).re ∈ Icc (0 : ℝ) 1 :=
    fun hx => by simpa [equivRealProdCLM_symm_apply] using hx.1
  have hmem : ∀ ξ : W, (T.comp W.subtypeL + N) ξ ∈ W := fun ξ => by
    refine mem_stripBoundarySpace_transfer ξ.2 hT' hS mapsTo_cornerInv mapsTo_cornerMap
      cornerMap_cornerInv cornerInv_cornerMap hO ?_ ?_ ?_ hhs ?_ (he ξ)
    · refine equivRealProdCLM.continuous.comp_continuousOn
        (continuousOn_cornerInv.comp equivRealProdCLM.symm.continuous.continuousOn fun x hx => ?_)
      refine ⟨hre hx.2, fun heq => ?_⟩
      have hn := congrArg norm heq
      rw [norm_exp, norm_one, Real.exp_eq_one_iff] at hn
      simp [equivRealProdCLM_symm_apply, Real.pi_ne_zero] at hn
      exact hx.1.ne hn
    · exact fun x hx => ⟨(re_cornerInv (hre hx.2)).1, trivial⟩
    · exact fun x hx hx' => (re_cornerInv (hre hx.2)).2
        (by simpa [equivRealProdCLM_symm_apply] using hx')
    · have hsub : tsupport h ⊆ {x : ℝ × ℝ | Real.exp (2 * π * x.2) ≤ 1 / 12} :=
        closure_minimal (fun x hx => not_lt.1 fun hlt =>
          hx (endWeight_eq_zero hψd hψ0 (hδ.trans hlt.le)).1)
          (isClosed_le (by fun_prop) continuous_const)
      intro x hx
      have h0 : Real.exp (2 * π * x.2) < 1 := lt_of_le_of_lt (hsub hx.1) (by norm_num)
      rw [Real.exp_lt_one_iff] at h0
      exact show x.2 < 0 by nlinarith [Real.pi_pos]
  exact ⟨(T.comp W.subtypeL + N).codRestrict W hmem, fun ξ => he ξ⟩

/-- **From the coordinate at a puncture to the strip.**  For `π (1 - 2 / p) ≤ a` sections
in the coordinate become, after multiplication by the weight `ψ |e - 1|^{a / π}`, sections of the
strip. -/
theorem exists_cornerWeight_transfer (hp : 2 < p) (hp' : p ≠ ⊤) (c : ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hδ : δ ≤ 1 / 12) (hψ0 : ∀ r, δ ≤ r → ψ r = 0) {a : ℝ} (ha : π * (1 - 2 / p.toReal) ≤ a) :
    ∃ M : Punctured.chartSpace R p →L[ℝ] Punctured.chartSpace R p,
      ∀ η, ∀ᵐ x ∂volume.restrict strip, chartJet (M η) x =
        jetPull (cornerWeight ψ c (a / (2 * π)) x)
          (fderiv ℝ (cornerWeight ψ c (a / (2 * π))) x)
          (cornerDeriv c (equivRealProdCLM.symm x))
          (chartJet η (holoMap (cornerMap c) x)) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have hψd := hψ.differentiable (by simp)
  have hp2 : 2 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hp').2 hp
  set q := a / (2 * π) with hqdef
  have hq : 1 / 2 - 1 / p.toReal ≤ q := by
    rw [hqdef, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) ha
    field_simp
  have hq0 : 0 < q := lt_of_lt_of_le (by
    rw [sub_pos, div_lt_div_iff₀ (by linarith) two_pos]; linarith) hq
  set h := cornerWeight ψ c q
  set τ := holoMap (cornerMap c)
  set k : ℝ × ℝ → ℂ := fun x => cornerDeriv c (equivRealProdCLM.symm x)
  obtain ⟨K, hK⟩ := exists_bound_cornerWeight hψ hq0 (by linarith : 0 < p.toReal) hq c
  have hA := (measurableSet_regions c).2
  have hAS : punctureRegion c ⊆ strip := fun x hx => interior_subset hx.1
  have hd : ∀ x ∈ punctureRegion c, HasFDerivWithinAt τ (planeMul (k x)) (punctureRegion c) x :=
    fun x hx => (hasFDerivAt_holoMap
      (hasDerivAt_cornerMap (mem_interior_strip_iff.1 hx.1))).hasFDerivWithinAt
  have hinj : InjOn τ (punctureRegion c) := fun x hx y hy he => by
    have := congrArg (fun z => cornerInv c (equivRealProdCLM.symm z)) he
    simp only [τ, holoMap, ContinuousLinearEquiv.symm_apply_apply,
      cornerInv_cornerMap (mem_interior_strip_iff.1 hx.1),
      cornerInv_cornerMap (mem_interior_strip_iff.1 hy.1)] at this
    exact equivRealProdCLM.symm.injective this
  have hmaps : MapsTo τ (punctureRegion c) strip := fun x hx =>
    interior_subset ((mapsTo_regions c).1 hx).1
  have hdet : ∀ x ∈ punctureRegion c, (planeMul (k x)).det ≠ 0 := fun x hx => by
    have hz := mem_interior_strip_iff.1 hx.1
    have hlo := (norm_cornerDeriv_mem_Icc hz (hx.2.trans (by norm_num))).2.1
    have hpos := cornerSize_pos (c := c) hz
    rw [det_planeMul]
    exact (pow_pos (lt_of_lt_of_le (by positivity) hlo) 2).ne'
  have hhc : Continuous h := continuous_cornerWeight hψ hq0.le
  have hmd : ∀ v, Measurable fun x => fderiv ℝ h x v := fun v =>
    measurable_fderiv_apply_const ℝ h v
  have he' : Measurable fun z : ℂ => cornerExp c z :=
    (show Continuous fun z : ℂ => cornerExp c z by simp only [cornerExp]; fun_prop).measurable
  have hmk : Measurable k :=
    ((he'.div (measurable_const.sub he')) : Measurable (cornerDeriv c)).comp
      equivRealProdCLM.symm.continuous.measurable
  obtain ⟨T, hT⟩ := exists_substitution_of_pow_le_det (μ := volume) (p := p) (S := strip)
    (B := strip) (τ' := fun x => planeMul (k x)) hp' hA hAS hd hinj hmaps hdet
    (M := fun x => jetPull (V := Fin d → ℂ) (h x) (fderiv ℝ h x) (k x))
    (stronglyMeasurable_jetPull hhc.measurable hmd hmk).aestronglyMeasurable (C := K)
    fun x hx => (Real.rpow_le_rpow (norm_nonneg _) ((norm_jetPull_le _ _ _).trans
      (le_of_eq (by ring))) (by linarith)).trans (hK x hx)
  have hoff : ∀ x ∈ interior strip, x ∉ punctureRegion c → h x = 0 ∧ fderiv ℝ h x = 0 :=
    fun x hx hn => cornerWeight_eq_zero hψd hψ0 hx
      (hδ.trans (not_lt.1 fun hlt => hn ⟨hx, hlt⟩))
  set W := Punctured.chartSpace R p
  have he : ∀ η : W, ∀ᵐ x ∂volume.restrict strip, T (CR.jet η) x =
      jetPull (h x) (fderiv ℝ h x) (k x) (CR.jet η (τ x)) := fun η => by
    filter_upwards [hT (CR.jet η), ae_restrict_mem_interior] with x hx hxi
    rw [hx]
    by_cases hxA : x ∈ punctureRegion c
    · simp only [indicator_of_mem hxA]
      rfl
    · rw [indicator_of_notMem hxA, (hoff x hxi hxA).1, (hoff x hxi hxA).2, Punctured.jetPull_zero,
        zero_apply]
  have hS : DifferentiableOn ℂ (cornerInv c) complexStrip := fun z hz =>
    (hasDerivAt_cornerInv hz).differentiableAt.differentiableWithinAt
  have hT' : DifferentiableOn ℂ (cornerMap c) complexStrip := fun z hz =>
    (hasDerivAt_cornerMap hz).differentiableAt.differentiableWithinAt
  have hre : ∀ {x : ℝ × ℝ}, x ∈ strip → (equivRealProdCLM.symm x).re ∈ Icc (0 : ℝ) 1 :=
    fun hx => by simpa [equivRealProdCLM_symm_apply] using hx.1
  have hst : MapsTo τ strip strip := fun x hx => ⟨re_cornerMap_mem (hre hx), trivial⟩
  have hh0 : ∀ {x : ℝ × ℝ}, cornerSize c (equivRealProdCLM.symm x) = 0 → h x = 0 := fun hx => by
    simp [h, cornerWeight, hx, Real.zero_rpow hq0.ne']
  have hu : ∀ η : W, ContinuousOn (fun x => h x • CR.rep η (τ x)) strip := fun η x hx => by
    by_cases h0 : cornerSize c (equivRealProdCLM.symm x) = 0
    · obtain ⟨C, -, hC⟩ := LP.exists_bound_of_mem_sobolevSpace (V := Fin d → ℂ) hp hp'
      have hb := (hC (CR.jet η) η.2.1 (CR.rep η) (CR.continuousOn_rep η) (CR.rep_ae_eq η)).1
      have hlim : Tendsto (fun y => |h y| * (C * ‖η‖)) (𝓝[strip] x) (𝓝 0) := by
        have := (hhc.abs.tendsto x).mono_left (nhdsWithin_le_nhds (s := strip))
        rw [hh0 h0, abs_zero] at this
        simpa using this.mul_const (C * ‖η‖)
      rw [ContinuousWithinAt, hh0 h0, zero_smul]
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hb _ (hst hy)) (abs_nonneg _)
    · have hU : {y : ℝ × ℝ | cornerSize c (equivRealProdCLM.symm y) ≠ 0} ∩ strip ∈ 𝓝[strip] x :=
        inter_mem (nhdsWithin_le_nhds ((isOpen_ne_fun (contDiff_cornerSize c).continuous
          continuous_const).mem_nhds h0)) self_mem_nhdsWithin
      have hτ : ContinuousWithinAt τ strip x := by
        have hm : MapsTo equivRealProdCLM.symm
            ({y : ℝ × ℝ | cornerSize c (equivRealProdCLM.symm y) ≠ 0} ∩ strip)
            {z | z.re ∈ Icc (0 : ℝ) 1 ∧ cornerSize c z ≠ 0} := fun y hy => ⟨hre hy.2, hy.1⟩
        exact ((equivRealProdCLM.continuous.comp_continuousOn (continuousOn_cornerMap.comp
          equivRealProdCLM.symm.continuous.continuousOn hm)) x ⟨h0, hx⟩).mono_of_mem_nhdsWithin hU
      exact hhc.continuousWithinAt.smul (((CR.continuousOn_rep η) _ (hst hx)).comp hτ hst)
  have hue : ∀ η : W, (fun x => (T (CR.jet η) x).1) =ᵐ[volume.restrict strip]
      fun x => h x • CR.rep η (τ x) := fun η => by
    filter_upwards [he η, ae_comp_holoMap hS mapsTo_cornerMap cornerInv_cornerMap
      (CR.rep_ae_eq η)] with x hx hr
    rw [hx, jetPull_apply, ← hr]
  have hmem : ∀ η : W, T (CR.jet η) ∈ W := fun η =>
    ⟨mem_sobolevSpace_transfer η.2.1 hT' hS mapsTo_cornerMap mapsTo_cornerInv cornerInv_cornerMap
      cornerMap_cornerInv (contDiffOn_cornerWeight (c := c) (q := q) hψ)
      ((ae_restrict_mem_interior.and (he η)).mono
        fun x hx => by
          rw [hx.2, (hasDerivAt_cornerMap (mem_interior_strip_iff.1 hx.1)).deriv]
          rfl),
      fun x => h x • CR.rep η (τ x), hu η, hue η, fun t => by
        have hedge : ∀ b : ℝ, b = 0 ∨ b = 1 → h (b, t) • CR.rep η (τ (b, t)) ∈ R := fun b hb => by
          refine R.smul_mem _ ?_
          rcases re_cornerMap_eq_zero_or_one (c := c) (z := equivRealProdCLM.symm (b, t))
            (by simpa [equivRealProdCLM_symm_apply] using hb) with h1 | h1
          · rw [show τ (b, t) = (0, (τ (b, t)).2) from Prod.ext h1 rfl]
            exact CR.rep_mem_left η _
          · rw [show τ (b, t) = (1, (τ (b, t)).2) from Prod.ext h1 rfl]
            exact CR.rep_mem_right η _
        exact ⟨hedge 0 (Or.inl rfl), hedge 1 (Or.inr rfl)⟩⟩
  exact ⟨(T.comp W.subtypeL).codRestrict W hmem, fun η => he η⟩

end Maps

end FloerAnalysis
