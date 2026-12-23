/-
Scalar fields on the strip for the regularity of the discs of a bigon and of a square.
-/
import Canon.Lemmas.FloerAnalysis.NICE.CauchyTransform
import Canon.Lemmas.FloerAnalysis.NICE.ModelPolygon
import Canon.Lemmas.HeegaardFloer.StripMap
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The one-variable model of regularity at a disc of a nice diagram

The points of the strip are `ζ = s + t i`, and `w = exp (π i ζ)` is the coordinate of the half
plane; the end `t → +∞` is `w = 0`.

* Test functions on the open strip have preimages under the Cauchy-Riemann operator that are real
  on the edges and bounded by a multiple of `1 / (1 + exp (-π t))`.
* The disc of a bigon, read on the strip, is `P ζ = c * blaschke a (stripMap ζ)`; its derivative
  vanishes nowhere and its direction along an edge is that of the circle.
* For a square with centre `A` the field `(b + conj b * P, 0)` in the coordinates (sum, product)
  is, in the slot of a point `z`, the multiple `slotFactor` of the velocity of that point.  The
  factor is real on the edges and grows at most like `1 + exp (-π t)`.
-/

open Complex Metric Set Filter Topology
open HeegaardFloer HeegaardFloer.ModelDisk
open scoped Real ComplexConjugate ContDiff

noncomputable section

namespace FloerAnalysis

namespace NICE

/-- The half plane coordinate of a point of the strip has modulus `exp (-π t)`. -/
theorem norm_exp_pi_I_mul (ζ : ℂ) : ‖cexp (π * I * ζ)‖ = Real.exp (-(π * ζ.im)) := by
  rw [norm_exp]
  simp

/-- **Preimages of test functions**: a smooth function with compact support in the open strip is
`∂M/∂s + i ∂M/∂t` on the strip for a smooth `M` that is real on the two edges and decays like
`1 / (1 + exp (-π t))`. -/
theorem exists_strip_dbar_eq {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F)
    (hs : tsupport F ⊆ Ioo 0 1 ×ˢ univ) :
    ∃ M : ℝ × ℝ → ℂ, ContDiff ℝ ∞ M ∧
      (∀ q : ℝ × ℝ, q.1 ∈ Icc (0 : ℝ) 1 → fderiv ℝ M q (1, 0) + I * fderiv ℝ M q (0, 1) = F q) ∧
      (∀ t : ℝ, (M (0, t)).im = 0 ∧ (M (1, t)).im = 0) ∧
      ∃ C : ℝ, ∀ q : ℝ × ℝ, ‖M q‖ * (1 + Real.exp (-(π * q.2))) ≤ C := by
  classical
  set L : ℝ × ℝ →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap with hL
  have hLq : ∀ q : ℝ × ℝ, L q = q.1 + q.2 * I := fun q => Complex.equivRealProd_symm_apply q
  set w : ℝ × ℝ → ℂ := fun q => cexp (π * I * L q) with hw
  have hwi : ∀ q : ℝ × ℝ, q.1 ∈ Ioo (0 : ℝ) 1 → 0 < (w q).im := fun q hq => by
    rw [hw, im_exp_pi_I_mul, hLq]
    refine mul_pos (Real.exp_pos _) ?_
    rw [show ((q.1 : ℂ) + q.2 * I).re = q.1 by simp]
    exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hq.1) (by nlinarith [Real.pi_pos, hq.2])
  -- the coordinates of a point of the upper half plane
  set Q : ℂ → ℝ × ℝ := fun v => Complex.equivRealProdCLM (log v / (π * I)) with hQ
  have hpi : (π : ℂ) * I ≠ 0 := by simp [Real.pi_ne_zero]
  have hwQ : ∀ v : ℂ, v ≠ 0 → w (Q v) = v := fun v hv => by
    rw [hw, hQ, hL]
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
    rw [mul_div_cancel₀ _ hpi, exp_log hv]
  have hQw : ∀ q : ℝ × ℝ, q.1 ∈ Ioc (-1 : ℝ) 1 → Q (w q) = q := fun q hq => by
    have him : (π * I * L q).im = π * q.1 := by rw [hLq]; simp
    rw [hQ]
    simp only [hw]
    rw [Complex.log_exp (by rw [him]; nlinarith [Real.pi_pos, hq.1])
      (by rw [him]; nlinarith [Real.pi_pos, hq.2]), mul_div_cancel_left₀ _ hpi, hL]
    simp
  set φ : ℂ → ℂ := fun v => if 0 < v.im then F (Q v) / (-(I * π * conj v)) else 0 with hφ
  set K := w '' tsupport F with hK
  have hwc : ContDiff ℝ ∞ w := by
    have h1 : ContDiff ℝ ∞ (fun z : ℂ => cexp (π * I * z)) :=
      ((contDiff_exp (𝕜 := ℂ) (n := ∞)).comp
        ((contDiff_const (c := (π : ℂ) * I)).mul contDiff_id)).restrict_scalars ℝ
    exact h1.comp L.contDiff
  have hKc : IsCompact K := hc.image hwc.continuous
  have hKi : K ⊆ {v | 0 < v.im} := by
    rintro _ ⟨q, hq, rfl⟩
    exact hwi q (hs hq).1
  have hout : ∀ v, v ∉ K → φ v = 0 := fun v hv => by
    by_cases hvi : 0 < v.im
    · have hne : v ≠ 0 := fun h => by rw [h] at hvi; simp at hvi
      rw [hφ]
      simp only [if_pos hvi]
      rw [image_eq_zero_of_notMem_tsupport fun h => hv ⟨Q v, h, hwQ v hne⟩, zero_div]
    · simp [hφ, if_neg hvi]
  have hφts : tsupport φ ⊆ K :=
    closure_minimal (fun v hv => by_contra fun h => hv (hout v h)) hKc.isClosed
  have hφs : ContDiff ℝ ∞ φ := by
    refine contDiff_iff_contDiffAt.2 fun v => ?_
    by_cases hvK : v ∈ K
    · have hvi : 0 < v.im := hKi hvK
      have hne : v ≠ 0 := fun h => by rw [h] at hvi; simp at hvi
      have hlog : ContDiffAt ℝ ∞ (fun v => log v / (π * I)) v :=
        ((contDiffAt_log (mem_slitPlane_iff.2 (Or.inr hvi.ne'))).div_const _).restrict_scalars ℝ
      have hnum : ContDiffAt ℝ ∞ (fun v => F (Q v)) v :=
        hF.contDiffAt.comp v (Complex.equivRealProdCLM.contDiff.contDiffAt.comp v hlog)
      have hden : ContDiffAt ℝ ∞ (fun v => -(I * π * conj v)) v :=
        ((contDiff_const.mul conjCLE.contDiff).neg).contDiffAt
      refine (hnum.mul (hden.inv (by simp [hne, Real.pi_ne_zero]))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds hvi] with u hu
      simp [hφ, if_pos (show 0 < u.im from hu), div_eq_mul_inv]
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hKc.isClosed.isOpen_compl.mem_nhds hvK) fun u hu => hout u hu)
  have hφc : HasCompactSupport φ := hKc.of_isClosed_subset (isClosed_tsupport φ) hφts
  obtain ⟨M, hM, hMeq, hMr, C, hC⟩ := exists_dbar_eq_real hφs hφc (hφts.trans hKi)
  refine ⟨M ∘ w, hM.comp hwc, fun q hq => ?_, fun t => ?_, C, fun q => ?_⟩
  · have hexp : HasFDerivAt (fun z : ℂ => cexp (π * I * z))
        ((π * I * w q) • (1 : ℂ →L[ℝ] ℂ)) (L q) := by
      have h1 : HasDerivAt (fun z : ℂ => cexp (π * I * z)) (π * I * w q) (L q) := by
        simpa [hw, mul_comm] using ((hasDerivAt_id' (L q)).const_mul ((π : ℂ) * I)).cexp
      exact h1.complexToReal_fderiv
    have hd := ((hM.differentiable (by simp) (w q)).hasFDerivAt.comp q
      (hexp.comp q L.hasFDerivAt)).fderiv
    set D := fderiv ℝ M (w q) with hD
    have hlin : ∀ v : ℂ, D v = (v.re : ℂ) * D 1 + (v.im : ℂ) * D I := fun v => by
      conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • I by simp [re_add_im]]
      rw [map_add, map_smul, map_smul, real_smul, real_smul]
    have hwim : 0 ≤ (w q).im := by
      rw [hw, im_exp_pi_I_mul, hLq]
      refine mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_)
      · simp; exact mul_nonneg Real.pi_pos.le hq.1
      · simp; nlinarith [Real.pi_pos, hq.2]
    have hsum : fderiv ℝ (M ∘ w) q (1, 0) + I * fderiv ℝ (M ∘ w) q (0, 1) =
        φ (w q) * conj (π * I * w q) := by
      rw [← hMeq (w q) hwim, ← hD]
      erw [hd]
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, smul_apply,
        one_apply_eq_self, smul_eq_mul, hLq]
      simp only [ofReal_one, ofReal_zero, zero_mul, add_zero, one_mul, zero_add, mul_one]
      rw [hlin (π * I * w q), hlin (π * I * w q * I)]
      apply Complex.ext <;> simp <;> ring
    rw [hsum]
    by_cases hqi : q.1 ∈ Ioo (0 : ℝ) 1
    · have hne : w q ≠ 0 := exp_ne_zero _
      rw [hφ]
      simp only [if_pos (hwi q hqi), hQw q ⟨by linarith [hqi.1], hqi.2.le⟩, map_mul, conj_ofReal,
        conj_I]
      field_simp [Real.pi_ne_zero]
      rw [mul_div_assoc, div_self (by simpa using hne), mul_one]
    · have hFq : F q = 0 := image_eq_zero_of_notMem_tsupport fun h => hqi (hs h).1
      have hwq : ¬ 0 < (w q).im := by
        rw [hw, im_exp_pi_I_mul, hLq]
        rcases eq_or_lt_of_le hq.1 with h | h
        · simp [← h]
        · have : q.1 = 1 := le_antisymm hq.2 (not_lt.1 fun h2 => hqi ⟨h, h2⟩)
          simp [this]
      simp [hφ, if_neg hwq, hFq]
  · constructor <;> refine hMr _ ?_ <;> rw [hw, im_exp_pi_I_mul, hLq] <;> simp
  · have := hC (w q)
    rwa [hw, norm_exp_pi_I_mul, hLq,
      show ((q.1 : ℂ) + q.2 * I).im = q.2 by simp] at this

/-- Bookkeeping for this folder: an automorphism of the disc read on the strip. -/
def stripAutomorphism (a c ζ : ℂ) : ℂ := c * blaschke a (stripMap ζ)

variable {a c ζ : ℂ}

/-- A disc of a bigon, read on the strip, is an automorphism read on the strip. -/
theorem IsDiscMap.exists_eq_stripAutomorphism {φ₀ φ₁ : ℝ} {f : ℂ → ℂ}
    (hf : IsDiscMap φ₀ φ₁ f) (h01 : φ₀ < φ₁) (h10 : φ₁ < φ₀ + 2 * π) :
    ∃ a c : ℂ, ‖a‖ < 1 ∧ ‖c‖ = 1 ∧
      (∀ ζ : ℂ, 0 ≤ ζ.re → ζ.re ≤ 1 → f (stripMap ζ) = stripAutomorphism a c ζ) ∧
      c * blaschke a I = circlePoint φ₁ := by
  obtain ⟨a, c, ha, hc, he⟩ := hf.exists_eq_blaschke h01 h10
  exact ⟨a, c, ha, hc,
    fun ζ h0 h1 => he _ (mem_closedBall_zero_iff.2 (norm_stripMap_le h0 h1)),
    (he I (by simp)).symm.trans hf.apply_I⟩

/-- The complex derivative on the closed strip. -/
theorem hasDerivAt_stripAutomorphism (ha : ‖a‖ < 1) (h0 : 0 ≤ ζ.re) (h1 : ζ.re ≤ 1) :
    HasDerivAt (stripAutomorphism a c)
      (c * ((1 - conj a * a) / (1 - conj a * stripMap ζ) ^ 2) *
        (2 * π * I * cexp (π * I * ζ) / (cexp (π * I * ζ) + I) ^ 2)) ζ := by
  set z := stripMap ζ
  have hne := one_sub_conj_mul_ne_zero ha (norm_stripMap_le h0 h1)
  have hb : HasDerivAt (blaschke a) ((1 - conj a * a) / (1 - conj a * z) ^ 2) z := by
    have hd : HasDerivAt (fun z => 1 - conj a * z) (-conj a) z := by
      simpa using ((hasDerivAt_id' z).const_mul (conj a)).const_sub 1
    refine ((((hasDerivAt_id' z).sub_const a).div hd hne).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun y => rfl)
    ring
  exact ((hb.comp ζ (hasDerivAt_stripMap (exp_pi_I_mul_add_I_ne_zero h0 h1))).const_mul c
    ).congr_deriv (mul_assoc _ _ _).symm

/-- The derivative does not vanish on the closed strip. -/
theorem deriv_stripAutomorphism_ne_zero (ha : ‖a‖ < 1) (hc : ‖c‖ = 1) (h0 : 0 ≤ ζ.re)
    (h1 : ζ.re ≤ 1) : deriv (stripAutomorphism a c) ζ ≠ 0 := by
  rw [(hasDerivAt_stripAutomorphism ha h0 h1).deriv]
  exact mul_ne_zero (mul_ne_zero (norm_ne_zero_iff.1 (by rw [hc]; norm_num))
    (div_ne_zero (one_sub_conj_mul_ne_zero ha ha.le)
      (pow_ne_zero 2 (one_sub_conj_mul_ne_zero ha (norm_stripMap_le h0 h1)))))
    (deriv_stripMap_ne_zero (exp_pi_I_mul_add_I_ne_zero h0 h1))

/-- It is analytic near every point of the closed strip. -/
theorem analyticAt_stripAutomorphism (ha : ‖a‖ < 1) (h0 : 0 ≤ ζ.re) (h1 : ζ.re ≤ 1) :
    AnalyticAt ℂ (stripAutomorphism a c) ζ := by
  have hexp : AnalyticAt ℂ (fun w : ℂ => cexp (π * I * w)) ζ :=
    (analyticAt_const.mul analyticAt_id).cexp
  have hm : AnalyticAt ℂ stripMap ζ :=
    (analyticAt_const.mul (hexp.sub analyticAt_const)).div (hexp.add analyticAt_const)
      (exp_pi_I_mul_add_I_ne_zero h0 h1)
  exact analyticAt_const.mul ((hm.sub analyticAt_const).div
    (analyticAt_const.sub (analyticAt_const.mul hm))
    (one_sub_conj_mul_ne_zero ha (norm_stripMap_le h0 h1)))

/-- On the edges it lies on the circle, and its derivative divided by it is real. -/
theorem edge_stripAutomorphism (ha : ‖a‖ < 1) (hc : ‖c‖ = 1) (hζ : ζ.re = 0 ∨ ζ.re = 1) :
    ‖stripAutomorphism a c ζ‖ = 1 ∧
      (deriv (stripAutomorphism a c) ζ / stripAutomorphism a c ζ).im = 0 := by
  have hnorm : ∀ η : ℂ, (η.re = 0 ∨ η.re = 1) → ‖stripAutomorphism a c η‖ = 1 := fun η hη => by
    rw [stripAutomorphism, norm_mul, hc, one_mul]
    exact norm_blaschke_of_norm_eq_one ha
      (hη.elim norm_stripMap_of_re_eq_zero norm_stripMap_of_re_eq_one)
  have h0 : 0 ≤ ζ.re := by rcases hζ with h | h <;> simp [h]
  have h1 : ζ.re ≤ 1 := by rcases hζ with h | h <;> simp [h]
  refine ⟨hnorm ζ hζ, ?_⟩
  set P := stripAutomorphism a c
  have hd : HasDerivAt P (deriv P ζ) (ζ + ((0 : ℝ) : ℂ) * I) := by
    simpa using (analyticAt_stripAutomorphism (c := c) ha h0 h1).differentiableAt.hasDerivAt
  have hline : HasDerivAt (fun t : ℝ => P (ζ + t * I)) (deriv P ζ * I) 0 := by
    have hinner : HasDerivAt (fun t : ℝ => ζ + (t : ℂ) * I) I 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I).const_add ζ
    exact HasDerivAt.comp (h₂ := P) (h := fun t : ℝ => ζ + t * I) (0 : ℝ) hd hinner
  have hsq := hline.norm_sq
  have hconst : (fun t : ℝ => ‖P (ζ + t * I)‖ ^ 2) = fun _ => (1 : ℝ) := by
    funext t
    rw [hnorm _ (by simpa using hζ), one_pow]
  rw [hconst] at hsq
  have h := hsq.unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
  simp [Complex.inner] at h
  rw [div_im]
  linarith [show (deriv P ζ).im * (P ζ).re / normSq (P ζ) -
    (deriv P ζ).re * (P ζ).im / normSq (P ζ) = 0 by rw [← sub_div, div_eq_zero_iff]; left; linarith]

/-- Bookkeeping for this folder: the factor that turns the velocity of the point `z` of a pair
with centre `A`, product `p` and velocity `v` of the product into the slot of the field
`(b + conj b * p, 0)`. -/
def slotFactor (A b p v z : ℂ) : ℂ :=
  (b + conj b * p) * z / (v * (conj A * z - 1))

/-- A field `b + conj b * p` that vanishes at a given point of the circle and nowhere in the open
disc. -/
theorem exists_field_vanishing (φ : ℝ) :
    ∃ b : ℂ, ‖b‖ = 1 ∧ b + conj b * circlePoint φ = 0 ∧
      ∀ p : ℂ, ‖p‖ < 1 → b + conj b * p ≠ 0 := by
  refine ⟨I * circlePoint (φ / 2), by rw [norm_mul, norm_I, norm_circlePoint, one_mul], ?_,
    fun p hp h => ?_⟩
  · have h2 : circlePoint φ = circlePoint (φ / 2) * circlePoint (φ / 2) := by
      rw [← circlePoint_add, add_halves]
    have h3 : conj (circlePoint (φ / 2)) * circlePoint (φ / 2) = 1 := by
      rw [mul_comm, Complex.mul_conj, normSq_eq_norm_sq, norm_circlePoint]; simp
    rw [h2, map_mul, conj_I]
    linear_combination -I * circlePoint (φ / 2) * h3
  · have h2 := congrArg norm (eq_neg_of_add_eq_zero_left h)
    rw [norm_mul, norm_I, norm_circlePoint, norm_neg, norm_mul, Complex.norm_conj, norm_mul,
      norm_I, norm_circlePoint] at h2
    linarith

/-- The factor is real where the product is on the circle, moves along it, and the point is on
the circle. -/
theorem im_slotFactor_eq_zero {A b p v z : ℂ} (hA : ‖A‖ < 1) (hp : ‖p‖ = 1)
    (hv : (v / (I * p)).im = 0) (hz : ‖z‖ = 1) (hroot : z ^ 2 - (A + conj A * p) * z + p = 0) :
    (slotFactor A b p v z).im = 0 := by
  have hp0 : p ≠ 0 := norm_ne_zero_iff.1 (by rw [hp]; norm_num)
  have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by rw [hz]; norm_num)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, v = I * p * r := ⟨(v / (I * p)).re, by
    have : ((v / (I * p)).re : ℂ) = v / (I * p) := Complex.ext rfl (by simpa using hv.symm)
    rw [this, mul_div_cancel₀ _ (mul_ne_zero I_ne_zero hp0)]⟩
  rcases eq_or_ne r 0 with h0 | h0
  · simp [slotFactor, hr, h0]
  have hrel : p * (conj A * z - 1) = z * (z - A) := by linear_combination -hroot
  have hzA : z - A ≠ 0 := fun h => by
    rw [sub_eq_zero.1 h] at hz
    linarith
  have e : slotFactor A b p v z = (b + conj b * p) / (I * r * (z - A)) := by
    have hpA : conj A * z - 1 ≠ 0 := fun h => by
      rw [h, mul_zero] at hrel
      exact mul_ne_zero hz0 hzA hrel.symm
    have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 h0
    rw [slotFactor, hr, div_eq_div_iff (mul_ne_zero
      (mul_ne_zero (mul_ne_zero I_ne_zero hp0) hr0) hpA)
      (mul_ne_zero (mul_ne_zero I_ne_zero hr0) hzA)]
    linear_combination -(b + conj b * p) * I * r * hrel
  rw [e, ← Complex.conj_eq_iff_im, map_div₀, map_mul, map_mul, map_sub, conj_I, conj_ofReal,
    map_add, map_mul, conj_conj, ← inv_eq_conj hp, ← inv_eq_conj hz]
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 h0
  have hzA' : z⁻¹ - conj A ≠ 0 := fun h => by
    have := congrArg norm (sub_eq_zero.1 h)
    rw [norm_inv, hz, Complex.norm_conj] at this
    linarith
  rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 I_ne_zero) hr0) hzA')
    (mul_ne_zero (mul_ne_zero I_ne_zero hr0) hzA)]
  field_simp
  linear_combination -(b + conj b * p) * hrel

/-- **The bound of the factor**: along an automorphism read on the strip, with the field
vanishing at its limit for `t → +∞`, the factor grows at most like `1 + exp (-π t)`. -/
theorem exists_norm_slotFactor_le {A b : ℂ} (hA : ‖A‖ < 1) (ha : ‖a‖ < 1) (hc : ‖c‖ = 1)
    (hb : b + conj b * (c * blaschke a I) = 0) :
    ∃ C : ℝ, ∀ ζ : ℂ, 0 ≤ ζ.re → ζ.re ≤ 1 → ∀ z : ℂ, ‖z‖ ≤ 1 →
      ‖slotFactor A b (stripAutomorphism a c ζ) (I * deriv (stripAutomorphism a c) ζ) z‖ ≤
        C * (1 + Real.exp (-(π * ζ.im))) := by
  refine ⟨2 * ‖b‖ / (π * (1 - ‖a‖) * (1 - ‖A‖)), fun ζ h0 h1 z hz => ?_⟩
  have hE := exp_pi_I_mul_add_I_ne_zero h0 h1
  have hu := norm_stripMap_le h0 h1
  have hD := one_sub_conj_mul_ne_zero ha hu
  have hDI := one_sub_conj_mul_ne_zero ha (z := I) (by simp)
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by rw [hc]; norm_num)
  have ha0 : 1 - conj a * a ≠ 0 := one_sub_conj_mul_ne_zero ha ha.le
  have hw0 : cexp (π * I * ζ) ≠ 0 := exp_ne_zero _
  set w := cexp (π * I * ζ) with hw
  set u := stripMap ζ with hudef
  have hu' : u - I = -(2 * I * w) / (w + I) := by
    rw [hudef, stripMap, ← hw, eq_div_iff hE, sub_mul, div_mul_cancel₀ _ hE]
    ring
  have hfield : b + conj b * stripAutomorphism a c ζ =
      conj b * c * ((1 - conj a * a) * (-(2 * I * w) / (w + I))) /
        ((1 - conj a * u) * (1 - conj a * I)) := by
    rw [← hu', eq_div_iff (mul_ne_zero hD hDI)]
    have e1 : blaschke a u * (1 - conj a * u) = u - a := by rw [blaschke, div_mul_cancel₀ _ hD]
    have e2 : blaschke a I * (1 - conj a * I) = I - a := by rw [blaschke, div_mul_cancel₀ _ hDI]
    rw [stripAutomorphism, ← hudef]
    linear_combination (1 - conj a * u) * (1 - conj a * I) * hb +
      conj b * c * (1 - conj a * I) * e1 - conj b * c * (1 - conj a * u) * e2
  have heq : slotFactor A b (stripAutomorphism a c ζ) (I * deriv (stripAutomorphism a c) ζ) z =
      -(conj b) * z * (1 - conj a * u) * (w + I) /
        (I * π * (1 - conj a * I) * (conj A * z - 1)) := by
    have hAz : conj A * z - 1 ≠ 0 := by
      rw [← neg_sub]; exact neg_ne_zero.2 (one_sub_conj_mul_ne_zero hA hz)
    rw [slotFactor, hfield, (hasDerivAt_stripAutomorphism ha h0 h1).deriv, ← hw, ← hudef]
    field_simp [Real.pi_ne_zero]
  have hlow : ∀ {x y : ℂ}, ‖x‖ < 1 → ‖y‖ ≤ 1 → 1 - ‖x‖ ≤ ‖1 - conj x * y‖ := by
    intro x y hx hy
    have := norm_sub_norm_le (1 : ℂ) (conj x * y)
    rw [norm_one, norm_mul, Complex.norm_conj] at this
    nlinarith [norm_nonneg x]
  rw [heq, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, norm_I,
    one_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    ← norm_neg (conj A * z - 1), neg_sub, div_mul_eq_mul_div]
  have hpos : 0 < π * (1 - ‖a‖) * (1 - ‖A‖) :=
    mul_pos (mul_pos Real.pi_pos (by linarith)) (by linarith)
  have hnum : ‖b‖ * ‖z‖ * ‖1 - conj a * u‖ * ‖w + I‖ ≤
      2 * ‖b‖ * (1 + Real.exp (-(π * ζ.im))) := by
    have e1 : ‖1 - conj a * u‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_mul, Complex.norm_conj]
      nlinarith [norm_nonneg a, norm_nonneg u]
    have e2 : ‖w + I‖ ≤ 1 + Real.exp (-(π * ζ.im)) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_I, hw, norm_exp_pi_I_mul, add_comm]
    calc ‖b‖ * ‖z‖ * ‖1 - conj a * u‖ * ‖w + I‖
        ≤ ‖b‖ * 1 * 2 * (1 + Real.exp (-(π * ζ.im))) := by gcongr
      _ = _ := by ring
  exact div_le_div₀ (by positivity) hnum hpos
    (mul_le_mul (mul_le_mul_of_nonneg_left (hlow ha (by simp)) Real.pi_pos.le) (hlow hA hz)
      (by linarith) (by positivity))

/-- The constant slots: the exponential with angle in `[0, π]` grows at most like
`1 + exp (-π t)`. -/
theorem norm_exp_angle_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π) (ζ : ℂ) :
    ‖cexp (I * θ * ζ)‖ ≤ 1 + Real.exp (-(π * ζ.im)) := by
  rw [norm_exp, show (I * θ * ζ).re = -(θ * ζ.im) by simp]
  rcases le_total 0 ζ.im with h | h
  · have := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg h0 h))
    linarith [Real.exp_pos (-(π * ζ.im))]
  · have : Real.exp (-(θ * ζ.im)) ≤ Real.exp (-(π * ζ.im)) := Real.exp_le_exp.2 (by nlinarith)
    linarith

end NICE

end FloerAnalysis
