/-
The conformal barycentre of a distribution without atoms on the circle.
-/
import Canon.Lemmas.Port.Topology.Plane.RiemannMap
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The conformal barycentre

A probability measure carried to the unit circle without atoms has exactly one point `u` of the
disc such that the automorphism of the disc moving `u` to the centre moves the mean to the centre.
The point is the minimum of `∫ log |ξ - u|² - log (1 - |u|²)`, and it is unique because this
mean decreases strictly along every radius.  It depends continuously on the circle-valued map.

## Main definitions

* `BarycentricExtension.IsSpread`: a measurable map to the circle without atoms.
* `BarycentricExtension.IsBarycentre`, `BarycentricExtension.barycentre`: the barycentre.

## Main results

* `BarycentricExtension.IsSpread.existsUnique_isBarycentre`: existence and uniqueness.
* `BarycentricExtension.IsSpread.norm_integral_sq_lt_one`: the second moment.
* `BarycentricExtension.IsSpread.tendsto_barycentre`: continuity.
* `BarycentricExtension.tendsto_of_ae_eq_const`: convergence to a point mass.
-/

open Complex Filter MeasureTheory Metric Set Topology
open Port (discShift)
open scoped ComplexConjugate

noncomputable section

namespace BarycentricExtension

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {ξ : α → ℂ} {u v p x : ℂ}

/-- A measurable map to the unit circle which takes no value on a set of positive measure. -/
structure IsSpread (μ : Measure α) (ξ : α → ℂ) : Prop where
  /-- The map is measurable. -/
  measurable : Measurable ξ
  /-- Its values are on the circle. -/
  norm_eq : ∀ a, ‖ξ a‖ = 1
  /-- It has no atom. -/
  atomless : ∀ p, μ {a | ξ a = p} = 0

/-- `u` is a conformal barycentre: moved to the centre, it carries the mean to the centre. -/
def IsBarycentre (μ : Measure α) (ξ : α → ℂ) (u : ℂ) : Prop :=
  ‖u‖ < 1 ∧ ∫ a, discShift u (ξ a) ∂μ = 0

open scoped Classical in
/-- The conformal barycentre, where there is one. -/
def barycentre (μ : Measure α) (ξ : α → ℂ) : ℂ :=
  if h : ∃ u, IsBarycentre μ ξ u then h.choose else 0

/-! ### Automorphisms of the disc on the circle -/

/-- The denominator of a shift does not vanish on the closed disc. -/
theorem one_sub_conj_mul_ne_zero (hu : ‖u‖ < 1) (hx : ‖x‖ ≤ 1) : 1 - conj u * x ≠ 0 := fun h => by
  have h1 := congrArg norm (sub_eq_zero.1 h)
  rw [norm_one, norm_mul, norm_conj] at h1
  nlinarith [norm_nonneg u, norm_nonneg x]

/-- A shift keeps the circle. -/
theorem norm_discShift_eq_one (hu : ‖u‖ < 1) (hx : ‖x‖ = 1) : ‖discShift u x‖ = 1 := by
  have h0 := one_sub_conj_mul_ne_zero hu hx.le
  have h1 : x * conj x = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, hx]; norm_num
  have h2 : 1 - conj u * x = x * conj (x - u) := by
    rw [map_sub]; linear_combination -h1
  rw [discShift, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 h0), h2, norm_mul, hx, norm_conj,
    one_mul]

/-- The shift of `-u` undoes that of `u`. -/
theorem discShift_neg_discShift (hu : ‖u‖ < 1) (hx : ‖x‖ ≤ 1) :
    discShift (-u) (discShift u x) = x := by
  have h0 := one_sub_conj_mul_ne_zero hu hx
  have h1 := one_sub_conj_mul_ne_zero hu hu.le
  have h2 : 1 + conj u * ((x - u) / (1 - conj u * x)) = (1 - conj u * u) / (1 - conj u * x) := by
    field_simp
    ring
  simp only [discShift, map_neg, neg_mul, sub_neg_eq_add]
  rw [h2, div_add' _ _ _ h0, div_div_div_cancel_right₀ h0, div_eq_iff h1]
  ring

/-- Two shifts in turn are a rotation of one shift. -/
theorem discShift_discShift (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) (hx : ‖x‖ ≤ 1) :
    discShift (discShift u v) (discShift u x) =
      (1 - u * conj v) / (1 - conj u * v) * discShift v x := by
  have h0 := one_sub_conj_mul_ne_zero hu hx
  have h1 := one_sub_conj_mul_ne_zero hu hv.le
  have h2 := one_sub_conj_mul_ne_zero hu hu.le
  have h3 := one_sub_conj_mul_ne_zero hv hx
  have h1' : 1 - u * conj v ≠ 0 := by
    have := (starRingEnd ℂ).injective.ne h1
    simpa using this
  have n1 : discShift u x - discShift u v =
      (1 - conj u * u) * (x - v) / ((1 - conj u * x) * (1 - conj u * v)) := by
    rw [discShift, discShift, div_sub_div _ _ h0 h1]; ring
  have n2 : 1 - conj (discShift u v) * discShift u x =
      (1 - conj u * u) * (1 - conj v * x) / ((1 - u * conj v) * (1 - conj u * x)) := by
    simp only [discShift, map_div₀, map_sub, map_mul, map_one, conj_conj]
    rw [div_mul_div_comm, one_sub_div (mul_ne_zero h1' h0)]
    ring
  conv_lhs => rw [discShift, n1, n2]
  rw [discShift]
  field_simp

/-- On the circle a shift towards another point of the circle is constant. -/
theorem discShift_of_norm_eq_one (hv : ‖v‖ = 1) (hne : x ≠ v) : discShift v x = -v := by
  have h1 : v * conj v = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, hv]; norm_num
  have h0 : 1 - conj v * x ≠ 0 := fun h => hne (by linear_combination v * (-h) - x * h1)
  rw [discShift, div_eq_iff h0]
  linear_combination -x * h1

/-- A shift is measurable. -/
theorem measurable_discShift (u : ℂ) : Measurable (discShift u) :=
  ((measurable_id.sub_const u).div (measurable_const.sub (measurable_const.mul measurable_id)))

/-- A shift of a spread map is spread. -/
theorem IsSpread.discShift (h : IsSpread μ ξ) (hu : ‖u‖ < 1) :
    IsSpread μ fun a => Port.discShift u (ξ a) where
  measurable := (measurable_discShift u).comp h.measurable
  norm_eq a := norm_discShift_eq_one hu (h.norm_eq a)
  atomless p := measure_mono_null (fun a (ha : Port.discShift u (ξ a) = p) =>
    show ξ a = Port.discShift (-u) p by rw [← ha, discShift_neg_discShift hu (h.norm_eq a).le])
    (h.atomless _)

variable [IsProbabilityMeasure μ]

/-- A bounded measurable map is integrable. -/
private theorem integrable_of_norm_le {f : α → ℂ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ a, ‖f a‖ ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ hC)

/-! ### Uniqueness -/

/-- A spread map with mean zero has no other barycentre. -/
theorem IsSpread.eq_zero_of_integral_eq_zero (h : IsSpread μ ξ) (h0 : ∫ a, ξ a ∂μ = 0)
    (hv : IsBarycentre μ ξ v) : v = 0 := by
  by_contra hne
  set f : α → ℂ := fun a => conj v * (Port.discShift v (ξ a) - ξ a) with hf
  have hfi : Integrable f μ :=
    ((integrable_of_norm_le ((measurable_discShift v).comp h.measurable)
      (fun a => (norm_discShift_eq_one hv.1 (h.norm_eq a)).le)).sub
      (integrable_of_norm_le h.measurable fun a => (h.norm_eq a).le)).const_mul _
  have hval : ∀ a, (f a).re =
      -(2 * (conj v * ξ a).im ^ 2 / normSq (1 - conj v * ξ a)) := fun a => by
    have hd := one_sub_conj_mul_ne_zero hv.1 (h.norm_eq a).le
    set q := conj v * ξ a with hq
    have hnq : normSq q = normSq v := by
      rw [hq, map_mul, normSq_conj, normSq_eq_norm_sq (ξ a), h.norm_eq a]; ring
    have e : f a = (q ^ 2 - normSq v) / (1 - q) := by
      rw [eq_div_iff hd]
      show conj v * ((ξ a - v) / (1 - q) - ξ a) * (1 - q) = _
      rw [mul_assoc, sub_mul, div_mul_cancel₀ _ hd, normSq_eq_conj_mul_self, hq]
      ring
    have hd' : normSq (1 - q) ≠ 0 := fun h => hd (normSq_eq_zero.1 h)
    rw [e, div_re, ← hnq, ← add_div, ← neg_div, div_left_inj' hd']
    simp only [normSq_apply, sub_re, sub_im, one_re, one_im, ofReal_re, ofReal_im, pow_two,
      mul_re, mul_im]
    ring
  have hint : ∫ a, (f a).re ∂μ = 0 := by
    rw [show (fun a => (f a).re) = fun a => reCLM (f a) from rfl,
      reCLM.integral_comp_comm hfi, hf, integral_const_mul, integral_sub]
    · rw [hv.2, h0]; simp
    · exact integrable_of_norm_le ((measurable_discShift v).comp h.measurable)
        fun a => (norm_discShift_eq_one hv.1 (h.norm_eq a)).le
    · exact integrable_of_norm_le h.measurable fun a => (h.norm_eq a).le
  have hzero : (fun a => -(f a).re) =ᵐ[μ] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun a => ?_) hfi.re.neg).1
      (show ∫ a, -(f a).re ∂μ = 0 by rw [integral_neg, hint, neg_zero])
    show 0 ≤ -(f a).re
    rw [hval, neg_neg]
    exact div_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (normSq_nonneg _)
  have hnull : ∀ᵐ a ∂μ, ξ a ≠ (‖v‖ : ℂ) / conj v ∧ ξ a ≠ -((‖v‖ : ℂ) / conj v) := by
    rw [ae_iff]
    refine measure_mono_null (fun a ha => ?_)
      (measure_union_null (h.atomless ((‖v‖ : ℂ) / conj v))
        (h.atomless (-((‖v‖ : ℂ) / conj v))))
    simp only [mem_ofPred_eq, not_and_or, not_not] at ha
    exact ha
  obtain ⟨a, ha, hb1, hb2⟩ := (hzero.and hnull).exists
  have hd := one_sub_conj_mul_ne_zero hv.1 (h.norm_eq a).le
  have him : (conj v * ξ a).im = 0 := by
    have := hval a
    simp only [Pi.zero_apply, neg_eq_zero] at ha
    rw [ha, zero_eq_neg, div_eq_zero_iff] at this
    simpa [hd] using this
  have hcv : conj v ≠ 0 := by simpa using hne
  have hq : conj v * ξ a = ((conj v * ξ a).re : ℂ) := Complex.ext (by simp) (by simp [him])
  have habs : |(conj v * ξ a).re| = ‖v‖ := by
    rw [← Real.norm_eq_abs, ← norm_real, ← hq, norm_mul, norm_conj, h.norm_eq a, mul_one]
  rcases abs_choice (conj v * ξ a).re with h' | h'
  · refine hb1 ((eq_div_iff hcv).2 ?_)
    rw [mul_comm, hq, ← habs, h']
  · refine hb2 ?_
    rw [← neg_div, eq_div_iff hcv, mul_comm, hq, ← habs, h']
    push_cast
    ring

/-- The barycentre of a spread map is unique. -/
theorem IsSpread.isBarycentre_unique (h : IsSpread μ ξ) (hu : IsBarycentre μ ξ u)
    (hv : IsBarycentre μ ξ v) : u = v := by
  have hv' : IsBarycentre μ (fun a => Port.discShift u (ξ a)) (Port.discShift u v) := by
    refine ⟨Port.norm_discShift_lt_one hu.1 hv.1, ?_⟩
    rw [integral_congr_ae (ae_of_all _ fun a => discShift_discShift hu.1 hv.1 (h.norm_eq a).le),
      integral_const_mul, hv.2, mul_zero]
  have h1 := (h.discShift hu.1).eq_zero_of_integral_eq_zero hu.2 hv'
  rw [Port.discShift, div_eq_zero_iff, sub_eq_zero] at h1
  exact (h1.resolve_right (one_sub_conj_mul_ne_zero hu.1 hv.1.le)).symm

/-- The mean of the squares of a spread map is inside the disc. -/
theorem IsSpread.norm_integral_sq_lt_one (h : IsSpread μ ξ) : ‖∫ a, ξ a ^ 2 ∂μ‖ < 1 := by
  by_contra hle
  rw [not_lt] at hle
  set e := ∫ a, ξ a ^ 2 ∂μ with he
  set c := conj e / (‖e‖ : ℂ)
  have hn : 0 < ‖e‖ := lt_of_lt_of_le one_pos hle
  have hc : ‖c‖ = 1 := by simp [c, hn.ne']
  have hb : ∀ a, ‖c * ξ a ^ 2‖ = 1 := fun a => by simp [hc, h.norm_eq a]
  have hi : Integrable (fun a => c * ξ a ^ 2) μ :=
    integrable_of_norm_le (measurable_const.mul (h.measurable.pow_const 2)) fun a => (hb a).le
  have hre : ∀ a, (c * ξ a ^ 2).re ≤ 1 := fun a => (re_le_norm _).trans (hb a).le
  have hint : ∫ a, (1 - (c * ξ a ^ 2).re) ∂μ = 1 - ‖e‖ := by
    have hir : Integrable (fun a => (c * ξ a ^ 2).re) μ := hi.re
    rw [integral_sub (integrable_const _) hir,
      show (fun a => (c * ξ a ^ 2).re) = fun a => reCLM (c * ξ a ^ 2) from rfl,
      reCLM.integral_comp_comm hi, integral_const_mul, ← he]
    have : c * e = (‖e‖ : ℂ) := by
      rw [div_mul_eq_mul_div, conj_mul', div_eq_iff (ofReal_ne_zero.2 hn.ne')]
      ring
    simp [this]
  have h0 : 0 ≤ ∫ a, (1 - (c * ξ a ^ 2).re) ∂μ :=
    integral_nonneg fun a => sub_nonneg.2 (hre a)
  have hz := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun a => sub_nonneg.2 (hre a))
    ((integrable_const _).sub hi.re)).1 (le_antisymm (by rw [hint]; linarith) h0)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (1 / c) two_pos
  have hnull : ∀ᵐ a ∂μ, ξ a ≠ s ∧ ξ a ≠ -s := by
    rw [ae_iff]
    refine measure_mono_null (fun a ha => ?_) (measure_union_null (h.atomless s) (h.atomless (-s)))
    simp only [mem_ofPred_eq, not_and_or, not_not] at ha
    exact ha
  obtain ⟨a, ha, hb1, hb2⟩ := (hz.and hnull).exists
  have h1 : (c * ξ a ^ 2).re = 1 := by
    have := ha
    simp only [Pi.zero_apply, sub_eq_zero] at this
    linarith
  have h2 : c * ξ a ^ 2 = 1 := by
    refine Complex.ext h1 ?_
    have := Complex.sq_norm (c * ξ a ^ 2)
    rw [hb a, normSq_apply, h1] at this
    rw [one_im]
    nlinarith
  have hc0 : c ≠ 0 := by intro h; simp [h] at hc
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show ξ a ^ 2 = s ^ 2 by rw [hs, eq_div_iff hc0, mul_comm, h2])
    with h' | h'
  · exact hb1 h'
  · exact hb2 h'

/-! ### Existence -/

/-- The potential whose critical point is the barycentre. -/
private def potential (x u : ℂ) : ℝ := Real.log (normSq (x - u)) - Real.log (1 - normSq u)

private theorem sub_ne_zero_of_norm (hu : ‖u‖ < 1) (hx : ‖x‖ = 1) : x - u ≠ 0 := fun h => by
  rw [sub_eq_zero.1 h] at hx
  linarith

private theorem one_sub_normSq_pos (hu : ‖u‖ < 1) : 0 < 1 - normSq u := by
  rw [normSq_eq_norm_sq]
  nlinarith [norm_nonneg u]

private theorem hasFDerivAt_potential (hu : ‖u‖ < 1) (hx : ‖x‖ = 1) :
    HasFDerivAt (potential x)
      ((-2 / (1 - normSq u)) • innerSL ℝ (discShift u x)) u := by
  have h1 : normSq (x - u) ≠ 0 := fun h => sub_ne_zero_of_norm hu hx (normSq_eq_zero.1 h)
  have h2 := (one_sub_normSq_pos hu).ne'
  have d1 : HasFDerivAt (fun w => normSq (x - w))
      (2 • (innerSL ℝ (x - u)).comp (-ContinuousLinearMap.id ℝ ℂ)) u := by
    simp only [normSq_eq_norm_sq]
    exact ((hasFDerivAt_id u).const_sub x).norm_sq
  have d2 : HasFDerivAt (fun w => 1 - normSq w)
      (-(2 • (innerSL ℝ u).comp (ContinuousLinearMap.id ℝ ℂ))) u := by
    simp only [normSq_eq_norm_sq]
    exact ((hasFDerivAt_id u).norm_sq).const_sub 1
  refine ((d1.log h1).sub (d2.log h2)).congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  have hc : conj (x - u) ≠ 0 := (map_ne_zero _).2 (sub_ne_zero_of_norm hu hx)
  have hxx : conj x * x = 1 := by
    rw [← normSq_eq_conj_mul_self, normSq_eq_norm_sq, hx]; norm_num
  have hD := one_sub_conj_mul_ne_zero hu hx.le
  have hcD : conj (discShift u x) = (1 - conj u * x) / (x - u) := by
    rw [discShift, map_div₀, div_eq_div_iff (by simpa using (starRingEnd ℂ).injective.ne hD)
      (sub_ne_zero_of_norm hu hx)]
    simp only [map_sub, map_mul, map_one, conj_conj]
    linear_combination (1 - u * conj u) * hxx
  have key : (normSq (x - u) : ℂ)⁻¹ * (-(w * conj (x - u))) +
      ((1 - normSq u : ℝ) : ℂ)⁻¹ * (w * conj u) =
      -((1 - normSq u : ℝ) : ℂ)⁻¹ * (w * conj (discShift u x)) := by
    have h3 : ((1 - normSq u : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 h2
    rw [hcD, normSq_eq_conj_mul_self]
    field_simp [sub_ne_zero_of_norm hu hx]
    push_cast [normSq_eq_conj_mul_self]
    ring
  have key' := congrArg (2 * re ·) key
  simp only [sub_apply, smul_apply,
    neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, Complex.inner, smul_eq_mul, nsmul_eq_mul]
  simp only [← ofReal_inv, ← ofReal_neg, add_re, re_ofReal_mul, neg_re] at key'
  simp only [neg_mul, mul_neg, neg_re, div_eq_mul_inv]
  push_cast
  linear_combination key'

private theorem abs_potential_le {ρ : ℝ} (hρ : ρ < 1) (hu : ‖u‖ ≤ ρ) (hx : ‖x‖ = 1) :
    |potential x u| ≤ 2 * |Real.log (1 - ρ)| + 2 * Real.log 2 + |Real.log (1 - normSq u)| := by
  have h1 : 1 - ρ ≤ ‖x - u‖ := by linarith [norm_sub_norm_le x u]
  have h2 : ‖x - u‖ ≤ 2 := (norm_sub_le x u).trans (by linarith)
  have h3 : Real.log (normSq (x - u)) = 2 * Real.log ‖x - u‖ := by
    rw [normSq_eq_norm_sq, Real.log_pow]; norm_num
  have h4 := Real.log_le_log (sub_pos.2 hρ) h1
  have h5 := Real.log_le_log ((sub_pos.2 hρ).trans_le h1) h2
  have h6 := abs_le.1 (le_refl |Real.log (1 - ρ)|)
  have h7 := abs_le.1 (le_refl |Real.log (1 - normSq u)|)
  have h8 := Real.log_pos one_lt_two
  rw [potential, h3, abs_le]
  constructor <;> linarith [h6.1, h6.2, h7.1, h7.2]

private theorem integrable_potential (h : IsSpread μ ξ) (hu : ‖u‖ < 1) :
    Integrable (fun a => potential (ξ a) u) μ :=
  (integrable_const _).mono' ((Real.measurable_log.comp (continuous_normSq.measurable.comp
    (h.measurable.sub_const u))).sub_const _).aestronglyMeasurable
    (ae_of_all _ fun a => abs_potential_le hu le_rfl (h.norm_eq a))

private theorem hasFDerivAt_mean (h : IsSpread μ ξ) (hu : ‖u‖ < 1) :
    HasFDerivAt (fun w => ∫ a, potential (ξ a) w ∂μ)
      ((-2 / (1 - normSq u)) • innerSL ℝ (∫ a, Port.discShift u (ξ a) ∂μ)) u := by
  set ρ := (1 + ‖u‖) / 2
  have hρ : ρ < 1 := by simp only [ρ]; linarith
  have hball : ∀ w ∈ ball (0 : ℂ) ρ, ‖w‖ < 1 := fun w hw => (mem_ball_zero_iff.1 hw).trans hρ
  have hmeas : ∀ w : ℂ, Measurable fun a => Port.discShift w (ξ a) := fun w =>
    (measurable_discShift w).comp h.measurable
  have hDi : Integrable (fun a => Port.discShift u (ξ a)) μ :=
    integrable_of_norm_le (hmeas u) fun a => (norm_discShift_eq_one hu (h.norm_eq a)).le
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ)
    (F := fun w a => potential (ξ a) w)
    (F' := fun w a => (-2 / (1 - normSq w)) • innerSL ℝ (Port.discShift w (ξ a)))
    (bound := fun _ => 2 / (1 - ρ ^ 2)) (x₀ := u) (s := ball 0 ρ)
    (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; simp only [ρ]; linarith))
    ((isOpen_ball.mem_nhds (by simpa using hu : u ∈ ball (0 : ℂ) 1)) |> eventually_of_mem <|
      fun w hw => (integrable_potential h (mem_ball_zero_iff.1 hw)).aestronglyMeasurable)
    (integrable_potential h hu)
    (((innerSL ℝ (E := ℂ)).continuous.measurable.comp (hmeas u)).const_smul
      (-2 / (1 - normSq u))).aestronglyMeasurable
    (ae_of_all _ fun a w hw => by
      have hw1 := hball w hw
      have hw' := mem_ball_zero_iff.1 hw
      rw [norm_smul, innerSL_apply_norm, norm_discShift_eq_one hw1 (h.norm_eq a), mul_one,
        Real.norm_eq_abs, abs_div, abs_neg, abs_two, abs_of_pos (one_sub_normSq_pos hw1)]
      refine div_le_div_of_nonneg_left zero_le_two (by nlinarith [norm_nonneg w]) ?_
      rw [normSq_eq_norm_sq]
      nlinarith [norm_nonneg w])
    (integrable_const _)
    (ae_of_all _ fun a w hw => hasFDerivAt_potential (hball w hw) (h.norm_eq a))
  convert! key using 1
  rw [integral_smul, (innerSL ℝ (E := ℂ)).integral_comp_comm hDi]

/-- Every spread map has a barycentre. -/
theorem IsSpread.exists_isBarycentre (h : IsSpread μ ξ) : ∃ u, IsBarycentre μ ξ u := by
  obtain ⟨δ, hδ0, hδ1, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ q : ℂ, ‖q‖ = 1 → μ.real {a | ‖ξ a - q‖ < 2 * δ} ≤ 1 / 4 := by
    by_contra hcon
    push Not at hcon
    choose q hq hbig using fun n : ℕ => hcon (1 / (n + 2)) (by positivity)
      (by rw [div_lt_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)])
    obtain ⟨q₀, -, φ, hφ, hlim⟩ := (isCompact_sphere (0 : ℂ) 1).tendsto_subseq
      (x := q) fun n => by simpa using hq n
    set B : ℕ → Set α := fun m => {a | ‖ξ a - q₀‖ < 1 / (m + 1)}
    have hBm : ∀ m, NullMeasurableSet (B m) μ := fun m =>
      ((measurableSet_lt (h.measurable.sub_const q₀).norm measurable_const)).nullMeasurableSet
    have hanti : Antitone B := fun m n hmn a (ha : ‖ξ a - q₀‖ < 1 / (n + 1)) =>
      lt_of_lt_of_le ha (Nat.one_div_le_one_div hmn)
    have hto := tendsto_measure_iInter_atTop hBm hanti ⟨0, measure_ne_top _ _⟩
    have hinter : ⋂ m, B m = {a | ξ a = q₀} := by
      ext a
      simp only [mem_iInter, B, mem_ofPred_eq]
      refine ⟨fun ha => ?_, fun ha m => by simp [ha]; positivity⟩
      exact sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_tendsto_of_tendsto' tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat fun m => (ha m).le))
    rw [hinter, h.atomless q₀] at hto
    have hto' : Tendsto (fun m => μ.real (B m)) atTop (𝓝 0) :=
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hto
    obtain ⟨m, hm⟩ := (hto'.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).exists
    have h1 : ∀ᶠ n in atTop, ‖q (φ n) - q₀‖ < 1 / (2 * (m + 1)) :=
      (tendsto_iff_norm_sub_tendsto_zero.1 hlim).eventually (gt_mem_nhds (by positivity))
    have h2 : ∀ᶠ n in atTop, 2 * (1 / ((φ n : ℕ) + 2 : ℝ)) < 1 / (2 * (m + 1)) := by
      have : Tendsto (fun n => 2 * (1 / ((φ n : ℕ) + 2 : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          ((tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_add tendsto_const_nhds)
          |>.const_mul 2
      exact this.eventually (gt_mem_nhds (by positivity))
    obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
    have hsub : {a | ‖ξ a - q (φ n)‖ < 2 * (1 / ((φ n : ℕ) + 2 : ℝ))} ⊆ B m := fun a ha => by
      have := norm_sub_le_norm_sub_add_norm_sub (ξ a) (q (φ n)) q₀
      have ha' : ‖ξ a - q (φ n)‖ < 2 * (1 / ((φ n : ℕ) + 2 : ℝ)) := ha
      show ‖ξ a - q₀‖ < 1 / ((m : ℝ) + 1)
      have he : (1 : ℝ) / (2 * (m + 1)) + 1 / (2 * (m + 1)) = 1 / (m + 1) := by
        field_simp
        ring
      linarith
    exact absurd ((hbig (φ n)).trans_le (measureReal_mono hsub)) (not_lt.2 hm.le)
  set V : ℂ → ℝ := fun w => ∫ a, potential (ξ a) w ∂μ
  set ρ := 1 - δ ^ 4 / 4 with hρdef
  have hρ1 : ρ < 1 := by have := pow_pos hδ0 4; linarith
  have hρ0 : 0 ≤ ρ := by have := pow_le_one₀ (n := 4) hδ0.le hδ1.le; linarith
  have hV0 : V 0 = 0 := by
    simp [V, potential, normSq_eq_norm_sq, h.norm_eq]
  have hbig : ∀ w : ℂ, ρ < ‖w‖ → ‖w‖ < 1 → 0 < V w := by
    intro w hw hw1
    set r := ‖w‖
    have hr0 : 0 < r := hρ0.trans_lt hw
    have hδr : 1 - r < δ := by
      have : δ ^ 4 ≤ δ := pow_le_of_le_one hδ0.le hδ1.le (by norm_num)
      linarith
    set q := w / (r : ℂ)
    have hq : ‖q‖ = 1 := by simp [q, r, hr0.ne']
    have hwq : ‖w - q‖ = 1 - r := by
      have : w - q = ((r - 1 : ℝ) : ℂ) * q := by
        rw [sub_eq_iff_eq_add]
        simp only [q]
        push_cast
        rw [sub_one_mul, sub_add_cancel, mul_div_cancel₀ _ (ofReal_ne_zero.2 hr0.ne')]
      rw [this, norm_mul, hq, mul_one, norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
      ring
    set S := {a | ‖ξ a - q‖ < 2 * δ}
    have hSm : MeasurableSet S := measurableSet_lt (h.measurable.sub_const q).norm measurable_const
    have hlow : ∀ a, 2 * Real.log δ + S.indicator (fun _ => 2 * Real.log (1 - r)) a -
        Real.log (1 - normSq w) ≤ potential (ξ a) w := fun a => by
      have h3 : Real.log (normSq (ξ a - w)) = 2 * Real.log ‖ξ a - w‖ := by
        rw [normSq_eq_norm_sq, Real.log_pow]; norm_num
      have hlδ : Real.log δ ≤ 0 := Real.log_nonpos hδ0.le hδ1.le
      rw [potential, h3]
      by_cases ha : a ∈ S
      · rw [indicator_of_mem ha]
        have : 1 - r ≤ ‖ξ a - w‖ := by linarith [norm_sub_norm_le (ξ a) w, h.norm_eq a]
        linarith [Real.log_le_log (by linarith) this]
      · rw [indicator_of_notMem ha]
        have h4 : 2 * δ ≤ ‖ξ a - q‖ := not_lt.1 ha
        have : δ ≤ ‖ξ a - w‖ := by linarith [norm_sub_le_norm_sub_add_norm_sub (ξ a) w q]
        linarith [Real.log_le_log hδ0 this]
    have hint := integral_mono (((integrable_const _).add
      ((integrable_const _).indicator hSm)).sub (integrable_const _))
      (integrable_potential h hw1) hlow
    simp only [Pi.sub_apply] at hint
    rw [integral_sub (by exact (integrable_const _).add ((integrable_const _).indicator hSm))
        (integrable_const _), integral_add (integrable_const _)
        ((integrable_const _).indicator hSm), integral_indicator_const _ hSm] at hint
    simp only [integral_const, probReal_univ, smul_eq_mul] at hint
    have hfac : Real.log (1 - normSq w) = Real.log (1 - r) + Real.log (1 + r) := by
      rw [← Real.log_mul (by linarith) (by linarith), normSq_eq_norm_sq]
      ring_nf
      rfl
    have hl1 : Real.log (1 - r) < Real.log (δ ^ 4 / 4) :=
      Real.log_lt_log (by linarith) (by linarith)
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hl1
    push_cast at hl1
    have hl2 : Real.log (1 + r) ≤ Real.log 2 := Real.log_le_log (by linarith) (by linarith)
    have hl3 : Real.log (1 - r) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    have hS : μ.real S ≤ 1 / 4 := hδ q hq
    show 0 < V w
    nlinarith [hint]
  obtain ⟨w, hw, hmin⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_isMinOn
    ⟨0, by simpa using hρ0⟩ (f := V) fun w hw =>
      (hasFDerivAt_mean h ((mem_closedBall_zero_iff.1 hw).trans_lt hρ1)).continuousAt
        |>.continuousWithinAt
  have hw1 : ‖w‖ < 1 := (mem_closedBall_zero_iff.1 hw).trans_lt hρ1
  have hloc : IsLocalMin V w := by
    filter_upwards [isOpen_ball.mem_nhds (show w ∈ ball (0 : ℂ) 1 by simpa using hw1)] with y hy
    by_cases hy' : ‖y‖ ≤ ρ
    · exact hmin (mem_closedBall_zero_iff.2 hy')
    · calc V w ≤ V 0 := hmin (by simpa using hρ0)
        _ = 0 := hV0
        _ ≤ V y := (hbig y (not_le.1 hy') (mem_ball_zero_iff.1 hy)).le
  have hz := hloc.hasFDerivAt_eq_zero (hasFDerivAt_mean h hw1)
  refine ⟨w, hw1, ?_⟩
  have := congrArg (fun L : ℂ →L[ℝ] ℝ => L (∫ a, Port.discShift w (ξ a) ∂μ)) hz
  simpa [(one_sub_normSq_pos hw1).ne', innerSL_apply_apply] using this

/-- **Every spread map has exactly one barycentre.** -/
theorem IsSpread.existsUnique_isBarycentre (h : IsSpread μ ξ) : ∃! u, IsBarycentre μ ξ u := by
  obtain ⟨u, hu⟩ := h.exists_isBarycentre
  exact ⟨u, hu, fun v hv => h.isBarycentre_unique hv hu⟩

/-- The defining property of the barycentre. -/
theorem IsSpread.isBarycentre_barycentre (h : IsSpread μ ξ) :
    IsBarycentre μ ξ (barycentre μ ξ) := by
  rw [barycentre, dif_pos h.exists_isBarycentre]
  exact h.exists_isBarycentre.choose_spec

/-- A barycentre of a spread map is its barycentre. -/
theorem IsSpread.barycentre_eq (h : IsSpread μ ξ) (hu : IsBarycentre μ ξ u) :
    barycentre μ ξ = u :=
  h.isBarycentre_unique h.isBarycentre_barycentre hu

/-! ### Continuity -/

/-- What a limit of barycentres satisfies. -/
private theorem limit_cases {ξn : ℕ → α → ℂ} {un : ℕ → ℂ} (hmn : ∀ n, Measurable (ξn n))
    (hnn : ∀ n a, ‖ξn n a‖ = 1) (hm : Measurable ξ) (hn : ∀ a, ‖ξ a‖ = 1)
    (hlim : ∀ᵐ a ∂μ, Tendsto (fun n => ξn n a) atTop (𝓝 (ξ a)))
    (hb : ∀ n, IsBarycentre μ (ξn n) (un n)) (hu : Tendsto un atTop (𝓝 v)) :
    IsBarycentre μ ξ v ∨ (‖v‖ = 1 ∧ 1 / 2 ≤ μ.real {a | ξ a = v}) := by
  have hv : ‖v‖ ≤ 1 := le_of_tendsto' hu.norm fun n => (hb n).1.le
  set g : ℕ → α → ℂ := fun n a => Port.discShift (un n) (ξn n a)
  have hgm : ∀ n, Measurable (g n) := fun n => (measurable_discShift _).comp (hmn n)
  have hgb : ∀ n a, ‖g n a‖ ≤ 1 := fun n a => (norm_discShift_eq_one (hb n).1 (hnn n a)).le
  have hcont : ∀ a, 1 - conj v * ξ a ≠ 0 → Tendsto (fun n => ξn n a) atTop (𝓝 (ξ a)) →
      Tendsto (fun n => g n a) atTop (𝓝 (Port.discShift v (ξ a))) := fun a h0 ha =>
    (ha.sub hu).div (tendsto_const_nhds.sub (((continuous_conj.tendsto v).comp hu).mul ha)) h0
  rcases hv.lt_or_eq with hv1 | hv1
  · refine Or.inl ⟨hv1, tendsto_nhds_unique
      (tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun n => (hgm n).aestronglyMeasurable) (integrable_const _)
        (fun n => ae_of_all _ (hgb n))
        (hlim.mono fun a ha => hcont a (one_sub_conj_mul_ne_zero hv1 (hn a).le) ha)) ?_⟩
    simp only [fun n => (hb n).2, g]
    exact tendsto_const_nhds
  · refine Or.inr ⟨hv1, ?_⟩
    set A := {a | ξ a = v}
    have hA : MeasurableSet A := hm (measurableSet_singleton v)
    have hvv : conj v * v = 1 := by
      rw [← normSq_eq_conj_mul_self, normSq_eq_norm_sq, hv1]; norm_num
    have hto : Tendsto (fun n => ∫ a, Aᶜ.indicator (g n) a ∂μ) atTop
        (𝓝 (∫ a, Aᶜ.indicator (fun _ => -v) a ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun n => ((hgm n).indicator hA.compl).aestronglyMeasurable) (integrable_const _)
        (fun n => ae_of_all _ fun a => (norm_indicator_le_norm_self _ _).trans (hgb n a)) ?_
      filter_upwards [hlim] with a ha
      by_cases haA : a ∈ A
      · simp [indicator_of_notMem (show a ∉ Aᶜ from fun h => h haA)]
      · simp only [indicator_of_mem (show a ∈ Aᶜ from haA)]
        rw [← discShift_of_norm_eq_one hv1 haA]
        refine hcont a (fun h0 => haA (show ξ a = v from ?_)) ha
        linear_combination v * (-h0) - (ξ a) * hvv
    have hsmall : ∀ n, ‖∫ a, Aᶜ.indicator (g n) a ∂μ‖ ≤ μ.real A := fun n => by
      have hgi : Integrable (g n) μ := integrable_of_norm_le (hgm n) (hgb n)
      have h0 := integral_add_compl hA hgi
      rw [(hb n).2] at h0
      rw [integral_indicator hA.compl, eq_neg_of_add_eq_zero_right h0, norm_neg]
      exact (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun a _ => hgb n a).trans
        (one_mul _).le
    have := le_of_tendsto' hto.norm hsmall
    rw [integral_indicator_const _ hA.compl, norm_smul, norm_neg, hv1, mul_one,
      Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, probReal_compl_eq_one_sub hA] at this
    linarith

/-- **The barycentre depends continuously on the map.** -/
theorem IsSpread.tendsto_barycentre {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {ξi : ι → α → ℂ} {ui : ι → ℂ} (h : IsSpread μ ξ) (hmi : ∀ i, Measurable (ξi i))
    (hni : ∀ i a, ‖ξi i a‖ = 1) (hb : ∀ i, IsBarycentre μ (ξi i) (ui i))
    (hlim : ∀ᵐ a ∂μ, Tendsto (fun i => ξi i a) l (𝓝 (ξ a))) :
    Tendsto ui l (𝓝 (barycentre μ ξ)) := by
  refine tendsto_of_subseq_tendsto fun s hs => ?_
  obtain ⟨v, -, σ, hσ, hlim'⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq
    (x := fun n => ui (s n)) fun n => mem_closedBall_zero_iff.2 (hb (s n)).1.le
  refine ⟨σ, ?_⟩
  rcases limit_cases (fun n => hmi (s (σ n))) (fun n => hni (s (σ n))) h.measurable h.norm_eq
      (hlim.mono fun a ha => (ha.comp hs).comp hσ.tendsto_atTop) (fun n => hb _) hlim' with
    hv | ⟨-, hv⟩
  · rwa [h.barycentre_eq hv]
  · rw [measureReal_def, h.atomless v] at hv
    norm_num at hv

/-- **Maps converging to a constant have barycentres converging to it.** -/
theorem tendsto_of_ae_eq_const {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {ξi : ι → α → ℂ} {ui : ι → ℂ} (hp : ‖p‖ = 1) (hmi : ∀ i, Measurable (ξi i))
    (hni : ∀ i a, ‖ξi i a‖ = 1) (hb : ∀ i, IsBarycentre μ (ξi i) (ui i))
    (hlim : ∀ᵐ a ∂μ, Tendsto (fun i => ξi i a) l (𝓝 p)) : Tendsto ui l (𝓝 p) := by
  refine tendsto_of_subseq_tendsto fun s hs => ?_
  obtain ⟨v, -, σ, hσ, hlim'⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq
    (x := fun n => ui (s n)) fun n => mem_closedBall_zero_iff.2 (hb (s n)).1.le
  refine ⟨σ, ?_⟩
  rcases limit_cases (μ := μ) (ξ := fun _ => p) (fun n => hmi (s (σ n))) (fun n => hni (s (σ n)))
      measurable_const (fun _ => hp)
      (hlim.mono fun a ha => (ha.comp hs).comp hσ.tendsto_atTop) (fun n => hb _) hlim' with
    ⟨hv, hv0⟩ | ⟨-, hv⟩
  · simp only [integral_const, probReal_univ, one_smul] at hv0
    exact absurd (norm_discShift_eq_one hv hp) (by simp [hv0])
  · by_cases hpv : p = v
    · rwa [hpv]
    · norm_num [hpv] at hv

end BarycentricExtension
