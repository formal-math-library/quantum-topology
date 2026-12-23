/-
The neck of a connected sum of two sheets along a segment of a third.
-/
import Canon.Lemmas.DiscEmbedding.Grope.PairTube.Profile
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The neck of a connected sum along a segment

In coordinates `(z, w)` of a thickened sheet two other sheets are the planes over `-1` and `1`.
The neck is a map of the punctured plane, with a normal coordinate: far out it is the first plane,
near the puncture it is the second plane turned inside out, and in between it runs round the
segment.  Its core is embedded and it is regular along its core.

## Main results

* `DiscEmbedding.sumNeck`: the neck, with `sumNeck_of_lt` and `sumNeck_of_gt` at its two ends.
* `DiscEmbedding.injOn_sumNeck_zero`, `DiscEmbedding.bijective_fderiv_sumNeck`.
-/

open Set Filter Function Complex DiscEmbedding.PairTube
open scoped ContDiff Topology

noncomputable section

namespace DiscEmbedding

/-- The weight of the outer plane at the squared radius `t`. -/
def neckBlend (t : ℝ) : ℝ := (1 + step (4 * (t - 1))) / 2

/-- The factor by which the radius is changed. -/
def neckScale (t : ℝ) : ℝ := neckBlend t + (1 - neckBlend t) / t

/-- The derivative of the changed radius in the radius. -/
def neckSpeed (t : ℝ) : ℝ :=
  neckBlend t - (1 - neckBlend t) / t + 4 * deriv step (4 * (t - 1)) * (t - 1)

/-- The neck in the coordinates of the sheet along the segment. -/
def sumNeck (δ : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  let t := ‖p.1‖ ^ 2 / δ ^ 2
  (((-step (t - 1) + neckSpeed t * (neckBlend t + (1 - neckBlend t) * t) * p.2.re : ℝ) : ℂ) +
      (p.2.im : ℂ) * I,
    (neckScale t + deriv step (t - 1) * p.2.re) • p.1)

variable {δ t : ℝ}

theorem neckBlend_mem_Icc (t : ℝ) : neckBlend t ∈ Icc (0 : ℝ) 1 := by
  have := abs_le.1 (abs_step_le_one (4 * (t - 1)))
  rw [neckBlend, mem_Icc]
  constructor <;> linarith [this.1, this.2]

theorem neckScale_pos (ht : 0 < t) : 0 < neckScale t := by
  obtain ⟨h0, h1⟩ := neckBlend_mem_Icc t
  rcases h0.eq_or_lt with h | h
  · rw [neckScale, ← h]
    simp [ht]
  · exact add_pos_of_pos_of_nonneg h (div_nonneg (by linarith) ht.le)

theorem neckScale_le (t : ℝ) : neckScale t ≤ max 1 t⁻¹ := by
  obtain ⟨h0, h1⟩ := neckBlend_mem_Icc t
  rw [neckScale, div_eq_mul_inv]
  nlinarith [mul_nonneg h0 (sub_nonneg.2 (le_max_left 1 t⁻¹)),
    mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 (le_max_right 1 t⁻¹))]

theorem neckBlend_eq_one (ht : 19 / 16 ≤ t) : neckBlend t = 1 := by
  rw [neckBlend, step_eq_one (by linarith)]
  norm_num

theorem neckBlend_eq_zero (ht : t ≤ 13 / 16) : neckBlend t = 0 := by
  rw [neckBlend, step_eq_neg_one (by linarith)]
  norm_num

theorem neckSpeed_eq_one (ht : 19 / 16 < t) : neckSpeed t = 1 := by
  rw [neckSpeed, neckBlend_eq_one ht.le, deriv_step_eq_zero (lt_abs.2 (Or.inl (by linarith)))]
  simp

theorem neckSpeed_eq_neg_inv (ht : t < 13 / 16) : neckSpeed t = -t⁻¹ := by
  rw [neckSpeed, neckBlend_eq_zero ht.le, deriv_step_eq_zero (lt_abs.2 (Or.inr (by linarith)))]
  simp

/-- Far out the neck is the outer plane. -/
theorem sumNeck_of_gt {p : ℂ × ℂ} (hp : 7 / 4 < ‖p.1‖ ^ 2 / δ ^ 2) :
    sumNeck δ p = (-1 + p.2, p.1) := by
  set t := ‖p.1‖ ^ 2 / δ ^ 2 with ht
  simp only [sumNeck, neckScale, ← ht, neckBlend_eq_one (t := t) (by linarith),
    neckSpeed_eq_one (t := t) (by linarith), step_eq_one (h := t - 1) (by linarith),
    deriv_step_eq_zero (h := t - 1) (lt_abs.2 (Or.inl (by linarith)))]
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp

/-- Near the puncture the neck is the inner plane turned inside out. -/
theorem sumNeck_of_lt {p : ℂ × ℂ} (hp0 : 0 < ‖p.1‖ ^ 2 / δ ^ 2)
    (hp : ‖p.1‖ ^ 2 / δ ^ 2 < 1 / 4) :
    sumNeck δ p = (1 - (starRingEnd ℂ) p.2, (δ ^ 2 / ‖p.1‖ ^ 2) • p.1) := by
  set t := ‖p.1‖ ^ 2 / δ ^ 2 with ht
  simp only [sumNeck, neckScale, ← ht, neckBlend_eq_zero (t := t) (by linarith),
    neckSpeed_eq_neg_inv (t := t) (by linarith), step_eq_neg_one (h := t - 1) (by linarith),
    deriv_step_eq_zero (h := t - 1) (lt_abs.2 (Or.inr (by linarith)))]
  refine Prod.ext (Complex.ext ?_ ?_) ?_
  · simp [hp0.ne']
    ring
  · simp
  · simp [show δ ^ 2 / ‖p.1‖ ^ 2 = t⁻¹ by rw [ht, inv_div]]

/-- The core of the neck. -/
theorem sumNeck_zero (δ : ℝ) (x : ℂ) :
    sumNeck δ (x, 0) = (((-step (‖x‖ ^ 2 / δ ^ 2 - 1) : ℝ) : ℂ),
      neckScale (‖x‖ ^ 2 / δ ^ 2) • x) := by
  simp [sumNeck]

/-- The core of the neck is embedded. -/
theorem injOn_sumNeck_zero (hδ : δ ≠ 0) : InjOn (fun x : ℂ => sumNeck δ (x, 0)) {0}ᶜ := by
  -- the squared radius of the image decides the radius at each height
  have key : ∀ t t' : ℝ, 0 < t → 0 < t' → step (t - 1) = step (t' - 1) →
      t * neckScale t ^ 2 = t' * neckScale t' ^ 2 → t = t' := by
    have hlow : ∀ t : ℝ, 1 < t → t * neckScale t ^ 2 ≤ t := fun t ht => by
      have h := neckScale_le t
      rw [max_eq_left (inv_le_one_of_one_le₀ ht.le)] at h
      exact mul_le_of_le_one_right (by linarith)
        (pow_le_one₀ (neckScale_pos (zero_lt_one.trans ht)).le h)
    have hup : ∀ t : ℝ, 0 < t → t < 1 → t * neckScale t ^ 2 ≤ t⁻¹ := fun t ht0 ht => by
      have h := neckScale_le t
      rw [max_eq_right (one_le_inv_iff₀.2 ⟨ht0, ht.le⟩)] at h
      calc t * neckScale t ^ 2 ≤ t * t⁻¹ ^ 2 := by
            nlinarith [neckScale_pos ht0, mul_nonneg ht0.le (sub_nonneg.2 h)]
        _ = t⁻¹ := by field_simp
    have hout : ∀ t : ℝ, 5 / 4 < t → t * neckScale t ^ 2 = t := fun t ht => by
      rw [neckScale, neckBlend_eq_one (by linarith)]
      simp
    have hin : ∀ t : ℝ, 0 < t → t < 3 / 4 → t * neckScale t ^ 2 = t⁻¹ := fun t ht0 ht => by
      rw [neckScale, neckBlend_eq_zero (by linarith)]
      field_simp
      ring
    intro t t' ht ht' hs he
    rcases le_or_gt |t - 1| (1 / 4) with h | h <;> rcases le_or_gt |t' - 1| (1 / 4) with h' | h'
    · rw [step_eq_self h, step_eq_self h'] at hs
      linarith
    · rcases lt_abs.1 h' with h1 | h1
      · have := step_pos (show (0 : ℝ) < t' - 1 by linarith)
        rw [← hs, step_eq_self h] at this
        linarith [hlow t (by linarith), hout t' (by linarith), (abs_le.1 h).2]
      · have := step_neg (show t' - 1 < 0 by linarith)
        rw [← hs, step_eq_self h] at this
        have h2 := hup t ht (by linarith)
        rw [he, hin t' ht' (by linarith)] at h2
        linarith [(inv_le_inv₀ ht' ht).1 h2, (abs_le.1 h).1]
    · rcases lt_abs.1 h with h1 | h1
      · have := step_pos (show (0 : ℝ) < t - 1 by linarith)
        rw [hs, step_eq_self h'] at this
        linarith [hlow t' (by linarith), hout t (by linarith), (abs_le.1 h').2]
      · have := step_neg (show t - 1 < 0 by linarith)
        rw [hs, step_eq_self h'] at this
        have h2 := hup t' ht' (by linarith)
        rw [← he, hin t ht (by linarith)] at h2
        linarith [(inv_le_inv₀ ht ht').1 h2, (abs_le.1 h').1]
    · rcases lt_abs.1 h with h1 | h1 <;> rcases lt_abs.1 h' with h2 | h2
      · linarith [hout t (by linarith), hout t' (by linarith)]
      · linarith [step_pos (show (0 : ℝ) < t - 1 by linarith),
          step_neg (show t' - 1 < 0 by linarith)]
      · linarith [step_neg (show t - 1 < 0 by linarith),
          step_pos (show (0 : ℝ) < t' - 1 by linarith)]
      · rw [hin t ht (by linarith), hin t' ht' (by linarith)] at he
        exact inv_injective he
  intro x hx y hy h
  simp only [sumNeck_zero, Prod.mk.injEq, ofReal_inj, neg_inj] at h
  obtain ⟨hs, hw⟩ := h
  have hpos : ∀ z : ℂ, z ∈ ({0}ᶜ : Set ℂ) → 0 < ‖z‖ ^ 2 / δ ^ 2 := fun z hz => by
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
    positivity
  have he := congrArg (fun z : ℂ => ‖z‖ ^ 2 / δ ^ 2) hw
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_div_assoc] at he
  have ht := key _ _ (hpos x hx) (hpos y hy) hs (by linarith)
  rw [ht] at hw
  exact smul_right_injective ℂ (neckScale_pos (hpos y hy)).ne' hw

/-- The neck misses the sheet along the segment along its core. -/
theorem sumNeck_zero_snd_ne_zero {x : ℂ} (hδ : δ ≠ 0) (hx : x ≠ 0) :
    (sumNeck δ (x, 0)).2 ≠ 0 := by
  rw [sumNeck_zero]
  exact smul_ne_zero (neckScale_pos (by positivity)).ne' hx

private theorem contDiff_deriv_step : ContDiff ℝ ∞ (deriv step) :=
  (contDiff_infty_iff_deriv.1 contDiff_step).2

/-- The radial changes are smooth. -/
theorem contDiffAt_neckScale (ht : t ≠ 0) :
    ContDiffAt ℝ ∞ neckScale t ∧ ContDiffAt ℝ ∞ neckSpeed t ∧ ContDiffAt ℝ ∞ neckBlend t := by
  have hh : ContDiff ℝ ∞ fun t : ℝ => 4 * (t - 1) :=
    contDiff_const.mul (contDiff_id.sub contDiff_const)
  have ha : ContDiff ℝ ∞ neckBlend := (contDiff_const.add (contDiff_step.comp hh)).div_const 2
  have hd : ContDiffAt ℝ ∞ (fun t => (1 - neckBlend t) / t) t :=
    (contDiff_const.sub ha).contDiffAt.div contDiffAt_id ht
  exact ⟨ha.contDiffAt.add hd, (ha.contDiffAt.sub hd).add
    ((contDiff_const.mul (contDiff_deriv_step.comp hh)).mul
      (contDiff_id.sub contDiff_const)).contDiffAt, ha.contDiffAt⟩

/-- The neck is smooth off the puncture. -/
theorem contDiffAt_sumNeck (hδ : δ ≠ 0) {p : ℂ × ℂ} (hp : p.1 ≠ 0) :
    ContDiffAt ℝ ∞ (sumNeck δ) p := by
  have hT : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => ‖q.1‖ ^ 2 / δ ^ 2) p :=
    ((contDiff_norm_sq ℝ).comp contDiff_fst).contDiffAt.div_const _
  have ht : ‖p.1‖ ^ 2 / δ ^ 2 ≠ 0 := by positivity
  obtain ⟨hq, hD, ha⟩ := contDiffAt_neckScale ht
  have hre : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => q.2.re) p :=
    (reCLM.contDiff.comp contDiff_snd).contDiffAt
  have hq' := hq.comp p (f := fun q : ℂ × ℂ => ‖q.1‖ ^ 2 / δ ^ 2) hT
  have hD' := hD.comp p (f := fun q : ℂ × ℂ => ‖q.1‖ ^ 2 / δ ^ 2) hT
  have ha' := ha.comp p (f := fun q : ℂ × ℂ => ‖q.1‖ ^ 2 / δ ^ 2) hT
  exact ((ofRealCLM.contDiff.contDiffAt.comp p
      ((contDiff_step.contDiffAt.comp p (hT.sub contDiffAt_const)).neg.add
        ((hD'.mul (ha'.add ((contDiffAt_const.sub ha').mul hT))).mul hre))).add
      ((ofRealCLM.contDiff.comp (imCLM.contDiff.comp contDiff_snd)).contDiffAt.mul
        contDiffAt_const)).prodMk
    ((hq'.add ((contDiff_deriv_step.contDiffAt.comp p (hT.sub contDiffAt_const)).mul hre)).smul
      contDiffAt_fst)

/-- The neck is regular along its core. -/
theorem bijective_fderiv_sumNeck (hδ : δ ≠ 0) {x : ℂ} (hx : x ≠ 0) :
    Bijective (fderiv ℝ (sumNeck δ) (x, 0)) := by
  set t := ‖x‖ ^ 2 / δ ^ 2 with ht
  have ht0 : 0 < t := by positivity
  set d := deriv step (t - 1) with hd
  set D := neckSpeed t with hD
  set m := neckBlend t + (1 - neckBlend t) * t with hm
  -- the derivative of the scale
  have hq : HasDerivAt neckScale ((D - neckScale t) / (2 * t)) t := by
    have hstep := ((contDiff_step.differentiable (by simp) (4 * (t - 1))).hasDerivAt).comp t
      ((((hasDerivAt_id t).sub_const 1).const_mul 4))
    have ha : HasDerivAt neckBlend (4 * deriv step (4 * (t - 1)) / 2) t :=
      (((hstep.const_add 1).div_const 2)).congr_deriv (by ring)
    refine (ha.add ((ha.const_sub 1).div (hasDerivAt_id t) ht0.ne')).congr_deriv ?_
    rw [hD, neckSpeed, neckScale]
    simp only [id_eq]
    field_simp
    ring
  set T : ℂ × ℂ →L[ℝ] ℝ := (δ ^ 2)⁻¹ • ((2 • innerSL ℝ x).comp (ContinuousLinearMap.fst ℝ ℂ ℂ))
  have hT : HasFDerivAt (fun q : ℂ × ℂ => ‖q.1‖ ^ 2 / δ ^ 2) T (x, 0) := by
    simp only [div_eq_inv_mul]
    exact ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.comp
      (f := fun q : ℂ × ℂ => q.1) (x, (0 : ℂ)) hasFDerivAt_fst).const_mul _
  have hre : HasFDerivAt (fun q : ℂ × ℂ => q.2.re)
      (reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) (x, 0) :=
    (reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt
  have him : HasFDerivAt (fun q : ℂ × ℂ => ((q.2.im : ℝ) : ℂ))
      (ofRealCLM.comp (imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))) (x, 0) :=
    (ofRealCLM.comp (imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))).hasFDerivAt
  have hs := ((contDiff_step.differentiable (by simp) (t - 1)).hasDerivAt).comp_hasFDerivAt
    ((x, 0) : ℂ × ℂ) (hT.sub_const 1)
  have hds := ((contDiff_deriv_step.differentiable (by simp) (t - 1)).hasDerivAt).comp_hasFDerivAt
    ((x, 0) : ℂ × ℂ) (hT.sub_const 1)
  obtain ⟨-, hDd, had⟩ := contDiffAt_neckScale ht0.ne'
  have hN : DifferentiableAt ℝ (fun u => neckSpeed u * (neckBlend u + (1 - neckBlend u) * u)) t :=
    (hDd.mul (had.add ((contDiffAt_const.sub had).mul contDiffAt_id))).differentiableAt (by simp)
  have hn := hN.hasFDerivAt.comp ((x, 0) : ℂ × ℂ) hT
  have h1 := (ofRealCLM.hasFDerivAt.comp ((x, 0) : ℂ × ℂ) (hs.neg.add (hn.mul hre))).add
    (him.mul_const I)
  have h2 := ((hq.comp_hasFDerivAt ((x, 0) : ℂ × ℂ) hT).add (hds.mul hre)).smul
    (hasFDerivAt_fst (𝕜 := ℝ) (p := ((x, 0) : ℂ × ℂ)))
  have hL := (h1.prodMk h2).congr_of_eventuallyEq (f₁ := sumNeck δ) (.of_forall fun p => rfl)
  rw [hL.fderiv]
  refine (fun L : ℂ × ℂ →L[ℝ] ℂ × ℂ => fun hi : Injective L =>
    (⟨hi, (LinearMap.injective_iff_surjective (f := (L : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ))).1 hi⟩ :
      Bijective L)) _ ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
  rw [Prod.ext_iff] at hv
  obtain ⟨e1, e2⟩ := hv
  rw [Complex.ext_iff] at e1
  simp [← ht, ← hd, ← hD, ← hm] at e1
  simp [-Complex.real_smul, ← ht, ← hd] at e2
  obtain ⟨e1, e1'⟩ := e1
  have e3 := congrArg (fun z : ℂ => inner ℝ x z) e2
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    inner_zero_right] at e3
  have hTv : T v = 2 * inner ℝ x v.1 / δ ^ 2 := by
    simp [T]
    ring
  have hxx : ‖x‖ ^ 2 = t * δ ^ 2 := by
    rw [ht]
    field_simp
  rw [hxx, show inner ℝ x v.1 = T v * δ ^ 2 / 2 by rw [hTv]; field_simp] at e3
  have e4 : D * T v + 2 * t * d * v.2.re = 0 := by
    field_simp at e3
    refine mul_left_cancel₀ (pow_ne_zero 2 hδ) ?_
    linarith
  have hdet : 0 < 2 * t * d ^ 2 + m * D ^ 2 := by
    have hm0 : 0 < m := by
      obtain ⟨h0, h1⟩ := neckBlend_mem_Icc t
      rcases h0.eq_or_lt with h | h
      · rw [hm, ← h]
        simpa using ht0
      · rw [hm]
        exact add_pos_of_pos_of_nonneg h (mul_nonneg (by linarith) ht0.le)
    rcases le_or_gt |t - 1| (3 / 16) with h | h
    · have hd1 : d = 1 := by
        have he : step =ᶠ[𝓝 (t - 1)] id := eventually_of_mem
          (Ioo_mem_nhds (a := -(1 / 4)) (b := 1 / 4)
            (by linarith [(abs_le.1 h).1]) (by linarith [(abs_le.1 h).2]))
          fun y hy => step_eq_self (abs_le.2 ⟨hy.1.le, hy.2.le⟩)
        rw [hd, he.deriv_eq, deriv_id]
      rw [hd1]
      positivity
    · have hD0 : D ≠ 0 := by
        rw [hD]
        rcases lt_abs.1 h with h' | h'
        · rw [neckSpeed_eq_one (by linarith)]
          exact one_ne_zero
        · rw [neckSpeed_eq_neg_inv (by linarith)]
          exact neg_ne_zero.2 (inv_ne_zero ht0.ne')
      positivity
  have hT0 : T v = 0 := by
    refine mul_left_cancel₀ hdet.ne' ?_
    linear_combination (D * m) * e4 - (2 * t * d) * e1
  have hb : v.2.re = 0 := by
    refine mul_left_cancel₀ hdet.ne' ?_
    linear_combination d * e4 + D * e1
  simp [hT0, hb] at e2
  refine Prod.ext ?_ (Complex.ext hb e1')
  rcases e2 with h | h
  · exact absurd h (neckScale_pos ht0).ne'
  · exact h

end DiscEmbedding
