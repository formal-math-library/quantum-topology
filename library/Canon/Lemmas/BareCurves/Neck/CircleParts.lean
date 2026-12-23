/-
Holomorphic functions on a ring that are real on its inner circle.
-/
import Canon.Lemmas.Analysis.Complex.RealLineReflection
import Canon.Lemmas.BareCurves.Neck.RingParts
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Holomorphic functions on a ring with a real boundary circle

A function on a ring that is holomorphic inside and real on the inner circle is the sum of a real
number, a holomorphic function on the disc that vanishes at the centre, and its reflection in the
circle.

## Main results

* `BareCurves.exists_circleExtension`: the reflection principle for a circle.
* `BareCurves.exists_circleParts`: the parts of a function on the ring.
* `BareCurves.abs_im_le_of_ring`: constant imaginary parts are bounded.
* `BareCurves.exists_circleSections`: two functions, the second holomorphic up to the first.
-/

open Metric Set Topology Filter
open scoped ComplexConjugate Real

noncomputable section

namespace BareCurves

variable {r ρ : ℝ} {φ : ℂ → ℂ}

/-- **The reflection principle for a circle.** -/
theorem exists_circleExtension (hr : 0 < r) (hρ : 0 < ρ)
    (hc : ContinuousOn φ {a | √r ≤ ‖a‖ ∧ ‖a‖ < ρ})
    (hd : ∀ a : ℂ, √r < ‖a‖ → ‖a‖ < ρ → DifferentiableAt ℂ φ a)
    (h0 : ∀ a : ℂ, ‖a‖ = √r → ‖a‖ < ρ → (φ a).im = 0) :
    ∃ F : ℂ → ℂ, (∀ a : ℂ, √r ≤ ‖a‖ → ‖a‖ < ρ → F a = φ a) ∧ ∀ a : ℂ, r < ρ * ‖a‖ → ‖a‖ < ρ →
      DifferentiableAt ℂ F a ∧ F (r / conj a) = conj (F a) := by
  have hr' : 0 < √r := Real.sqrt_pos.2 hr
  have hrr : √r * √r = r := Real.mul_self_sqrt hr.le
  -- the logarithm turns the circle to the real line
  let E (z : ℂ) : ℂ := √r * Complex.exp (-(z * Complex.I))
  have hE (z : ℂ) : ‖E z‖ = √r * Real.exp z.im := by
    simp [E, Complex.norm_exp, abs_of_pos hr']
  let U : Set ℂ := {z | r < ρ * ‖E z‖ ∧ ‖E z‖ < ρ}
  have hEc : Continuous E := by fun_prop
  have hU : IsOpen U :=
    (isOpen_lt (f := fun _ : ℂ => r) (g := fun z => ρ * ‖E z‖) (by fun_prop) (by fun_prop)).inter
      (isOpen_lt (f := fun z => ‖E z‖) (g := fun _ : ℂ => ρ) (by fun_prop) (by fun_prop))
  have hE0 (z : ℂ) : E z ≠ 0 := mul_ne_zero (by exact_mod_cast hr'.ne') (Complex.exp_ne_zero _)
  have hEconj (z : ℂ) : E (conj z) = r / conj (E z) := by
    rw [eq_div_iff ((map_ne_zero _).2 (hE0 z))]
    simp only [E, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, Complex.conj_I]
    rw [mul_mul_mul_comm, ← Complex.exp_add, ← Complex.ofReal_mul, hrr]
    simp
  have hEconj' (z : ℂ) : ‖E (conj z)‖ * ‖E z‖ = r := by
    rw [hEconj, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hr.le,
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 (hE0 z))]
  have hsym (z : ℂ) (hz : z ∈ U) : conj z ∈ U := by
    have h1 := norm_pos_iff.2 (hE0 z)
    have h2 := hEconj' z
    have h3 := norm_pos_iff.2 (hE0 (conj z))
    exact ⟨by nlinarith [hz.2], by nlinarith [hz.1]⟩
  have hle {z : ℂ} : √r ≤ ‖E z‖ ↔ 0 ≤ z.im := by
    rw [hE, le_mul_iff_one_le_right hr', Real.one_le_exp_iff]
  obtain ⟨G, hG, hGφ, hG'⟩ := RealLineReflection.exists_symmetric_extension (f := φ ∘ E) hU hsym
    (hc.comp hEc.continuousOn fun z hz => ⟨hle.2 hz.2, hz.1.2⟩)
    (fun z hz h => (hd (E z) (by
      rw [hE]
      exact lt_mul_of_one_lt_right hr' (Real.one_lt_exp_iff.2 h)) hz.2).comp z (by fun_prop))
    fun z hz h => h0 (E z) (by rw [hE, h, Real.exp_zero, mul_one]) hz.2
  let F (a : ℂ) : ℂ := if √r ≤ ‖a‖ then φ a else conj (φ (r / conj a))
  have hF {z : ℂ} (hz : z ∈ U) : F (E z) = G z := by
    by_cases h : 0 ≤ z.im
    · exact (if_pos (hle.2 h)).trans (hGφ ⟨hz, h⟩).symm
    · refine (if_neg (mt hle.1 h)).trans ?_
      have h1 : 0 ≤ (conj z).im := by
        rw [Complex.conj_im]
        linarith
      have h2 : G (conj z) = φ (E (conj z)) := hGφ ⟨hsym z hz, h1⟩
      rw [← hEconj, ← h2, hG' z hz, Complex.conj_conj]
  refine ⟨F, fun a ha _ => if_pos ha, fun a ha ha' => ?_⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp only [norm_zero, mul_zero] at ha
    exact hr.not_gt ha
  obtain ⟨z, rfl⟩ : ∃ z, E z = a := by
    refine ⟨Complex.I * Complex.log (a / √r), ?_⟩
    have h1 : (√r : ℂ) ≠ 0 := by exact_mod_cast hr'.ne'
    have h2 : -(Complex.I * Complex.log (a / √r) * Complex.I) = Complex.log (a / √r) := by
      linear_combination (-Complex.log (a / √r)) * Complex.I_mul_I
    simp only [E, h2]
    rw [Complex.exp_log (div_ne_zero ha0 h1), mul_div_cancel₀ _ h1]
  have hz : z ∈ U := ⟨ha, ha'⟩
  refine ⟨?_, by rw [← hEconj, hF (hsym z hz), hF hz, hG' z hz]⟩
  let l (b : ℂ) : ℂ := z + Complex.I * Complex.log (b / E z)
  have hl : DifferentiableAt ℂ l (E z) := by
    refine ((DifferentiableAt.clog (differentiableAt_id.div_const _) ?_).const_mul _).const_add _
    simp [div_self ha0]
  have hlz : l (E z) = z := by simp [l, div_self ha0]
  have h1 : F =ᶠ[𝓝 (E z)] G ∘ l := by
    filter_upwards [hl.continuousAt (hU.mem_nhds (hlz.symm ▸ hz)), isOpen_ne.mem_nhds ha0]
      with b hb hb0
    have h2 : E (l b) = b := by
      have h3 : -(l b * Complex.I) = -(z * Complex.I) + Complex.log (b / E z) := by
        linear_combination (-Complex.log (b / E z)) * Complex.I_mul_I
      change √r * Complex.exp (-(l b * Complex.I)) = b
      rw [h3, Complex.exp_add, Complex.exp_log (div_ne_zero hb0 ha0), ← mul_assoc]
      exact mul_div_cancel₀ _ ha0
    rw [Function.comp_apply, ← hF hb, h2]
  exact ((hG.differentiableAt (hU.mem_nhds (hlz.symm ▸ hz))).comp (E z) hl).congr_of_eventuallyEq h1

/-- **The parts of a function that is real on the inner circle.** -/
theorem exists_circleParts (hr : 0 < r) (hρ : 0 < ρ) (h : 2 * r < ρ ^ 2)
    (hc : ContinuousOn φ {a | √r ≤ ‖a‖ ∧ ‖a‖ < ρ})
    (hd : ∀ a : ℂ, √r < ‖a‖ → ‖a‖ < ρ → DifferentiableAt ℂ φ a)
    (h0 : ∀ a : ℂ, ‖a‖ = √r → ‖a‖ < ρ → (φ a).im = 0) :
    ∃ (x : ℝ) (f : ℂ → ℂ), DifferentiableOn ℂ f (ball 0 ρ) ∧ (∀ a : ℂ, √r ≤ ‖a‖ → ‖a‖ < ρ →
      φ a = x + a * f a + conj (r / conj a * f (r / conj a))) ∧
      ∀ K : ℝ, (∀ a : ℂ, ‖a‖ = 7 / 8 * ρ → ‖φ a‖ ≤ K) →
        |x| ≤ K ∧ ∀ a : ℂ, ‖a‖ ≤ 3 / 4 * ρ → ‖f a‖ ≤ 8 * K / ρ := by
  obtain ⟨F, hFφ, hF⟩ := exists_circleExtension hr hρ hc hd h0
  obtain ⟨x, f, f', hf, hf', hFx, h1, h2⟩ :=
    exists_ringParts hr hρ h fun a ha ha' => (hF a ha ha').1
  have hρr : √r < 7 / 8 * ρ := by
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith
  refine ⟨x.re, fun a => (f a - conj (f' (-conj a))) / 2, fun a ha => ?_, fun a ha ha' => ?_,
    fun K hK => ?_⟩
  · have h3 : -conj a ∈ ball (0 : ℂ) ρ := by simpa using ha
    have h4 : DifferentiableAt ℂ (fun a => f' (-a)) (conj a) :=
      (hf'.differentiableAt (isOpen_ball.mem_nhds h3)).comp (conj a) (by fun_prop)
    have h5 := h4.conj_conj
    rw [Complex.conj_conj] at h5
    exact (((hf.differentiableAt (isOpen_ball.mem_nhds ha)).sub h5).div_const
      2).differentiableWithinAt
  · have hr' := Real.sqrt_pos.2 hr
    have ha0 : a ≠ 0 := norm_pos_iff.1 (hr'.trans_le ha)
    have ha1 : conj a ≠ 0 := (map_ne_zero _).2 ha0
    have h3 : r < ρ * ‖a‖ := by
      nlinarith [Real.mul_self_sqrt hr.le]
    have h4 : ‖r / conj a‖ = r / ‖a‖ := by
      rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hr.le]
    have h5 : r / ‖a‖ < ρ := (div_lt_iff₀ (hr'.trans_le ha)).2 h3
    have h6 : r < ρ * (r / ‖a‖) := by
      rw [mul_div_left_comm]
      exact lt_mul_of_one_lt_right hr ((one_lt_div (hr'.trans_le ha)).2 ha')
    have h7 := hFx a (-(r / a)) h3 ha' (by field_simp)
    have h8 := congrArg conj (hFx (r / conj a) (-conj a) (h4 ▸ h6) (h4 ▸ h5) (by field_simp))
    rw [(hF a h3 ha').2, Complex.conj_conj] at h8
    rw [← hFφ a ha ha', Complex.re_eq_add_conj]
    simp only [map_add, map_mul, map_sub, map_div₀, map_neg, Complex.conj_conj, Complex.conj_ofReal,
      map_ofNat] at h8 ⊢
    linear_combination (h7 + h8) / 2
  · have h3 (a : ℂ) (ha : ‖a‖ = 7 / 8 * ρ) : ‖F a‖ ≤ K := by
      rw [hFφ a (by linarith) (by linarith)]
      exact hK a ha
    have h4 (a : ℂ) (ha : ρ * ‖a‖ = 8 / 7 * r) : ‖F a‖ ≤ K := by
      have h5 : 0 < ‖a‖ := pos_of_mul_pos_right (ha ▸ by positivity) hρ.le
      rw [← Complex.norm_conj, ← (hF a (by linarith) (by nlinarith)).2]
      refine h3 _ ?_
      rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hr.le,
        div_eq_iff h5.ne']
      linarith
    obtain ⟨h5, h6⟩ := h1 K h3
    refine ⟨(Complex.abs_re_le_norm x).trans h5, fun a ha => ?_⟩
    have h7 := (h2 K h4).2 (-conj a) (by simpa using ha)
    have h8 := norm_sub_le (f a) (conj (f' (-conj a)))
    rw [norm_div, Complex.norm_ofNat]
    rw [Complex.norm_conj] at h8
    linarith [h6 a ha]

/-- **Constant imaginary parts** on the inner circle are bounded by the values at the other end. -/
theorem abs_im_le_of_ring (hr : 0 < r) (hρ : 0 < ρ) (h : 2 * r < ρ ^ 2)
    (hc : ContinuousOn φ {a | √r ≤ ‖a‖ ∧ ‖a‖ < ρ})
    (hd : ∀ a : ℂ, √r < ‖a‖ → ‖a‖ < ρ → DifferentiableAt ℂ φ a) {m K : ℝ}
    (h0 : ∀ a : ℂ, ‖a‖ = √r → (φ a).im = m) (hK : ∀ a : ℂ, ‖a‖ = 7 / 8 * ρ → ‖φ a‖ ≤ K) :
    |m| ≤ K := by
  have hr' := Real.sqrt_pos.2 hr
  have hρr : √r < 7 / 8 * ρ := by
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith
  have h1 := open Complex in
    circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable
      (c := 0) hr' hρr.le countable_empty (f := φ) (hc.mono fun a ha => ⟨?_, ?_⟩) fun a ha => ?_
  · have h2 : CircleIntegrable φ 0 √r := ContinuousOn.circleIntegrable hr'.le
      (hc.mono fun a ha => ⟨(mem_sphere_zero_iff_norm.1 ha).ge, by
        rw [mem_sphere_zero_iff_norm.1 ha]
        linarith⟩)
    have h3 : (Real.circleAverage φ 0 √r).im = m :=
      (Complex.imCLM.circleAverage_comp_comm h2).symm.trans
        (Real.circleAverage_const_on_circle fun a ha => h0 a (by simpa [abs_of_pos hr'] using ha))
    rw [← h3, Real.circleAverage_eq_circleIntegral hr'.ne', ← h1]
    refine (Complex.abs_im_le_norm _).trans
      ((circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const (by positivity)
        (C := (7 / 8 * ρ)⁻¹ * K) fun a ha => ?_).trans_eq (mul_inv_cancel_left₀ (by positivity) K))
    have h4 := mem_sphere_zero_iff_norm.1 ha
    rw [norm_smul, norm_inv, sub_zero, h4]
    exact mul_le_mul_of_nonneg_left (hK a h4) (by positivity)
  · simpa using ha.2
  · have := mem_closedBall_zero_iff.1 ha.1
    linarith
  · have h2 := mem_ball_zero_iff.1 ha.1.1
    exact hd a (by simpa using ha.1.2) (by linarith)

/-- The reflection of the function `b * f b` in the circle. -/
private def reflected (r : ℝ) (f : ℂ → ℂ) (a : ℂ) : ℂ := conj (r / conj a * f (r / conj a))

private theorem norm_div_conj (hr : 0 < r) (a : ℂ) : ‖r / conj a‖ = √r * (√r * ‖a‖⁻¹) := by
  rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hr.le, ← mul_assoc,
    Real.mul_self_sqrt hr.le, div_eq_mul_inv]

private theorem norm_div_conj_le (hr : 0 < r) {a : ℂ} (ha : √r ≤ ‖a‖) : ‖r / conj a‖ ≤ √r := by
  rw [norm_div_conj hr]
  exact mul_le_of_le_one_right (by positivity)
    ((div_le_one ((Real.sqrt_pos.2 hr).trans_le ha)).2 ha)

private theorem norm_reflected_le (hr : 0 < r) {f : ℂ → ℂ} {s B : ℝ} (hs : √r ≤ s)
    (hB : ∀ a : ℂ, ‖a‖ ≤ s → ‖f a‖ ≤ B) {a : ℂ} (ha : √r ≤ ‖a‖) :
    ‖reflected r f a‖ ≤ √r * (√r * ‖a‖⁻¹) * B := by
  rw [reflected, Complex.norm_conj, norm_mul, ← norm_div_conj hr]
  exact mul_le_mul_of_nonneg_left (hB _ ((norm_div_conj_le hr ha).trans hs)) (norm_nonneg _)

private theorem differentiableAt_reflected (hr : 0 < r) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 ρ)) {a : ℂ} (ha : √r ≤ ‖a‖) (ha' : ‖a‖ < ρ) :
    DifferentiableAt ℂ (reflected r f) a := by
  have ha0 : conj a ≠ 0 :=
    (map_ne_zero _).2 (norm_pos_iff.1 ((Real.sqrt_pos.2 hr).trans_le ha))
  have h1 : r / conj a ∈ ball (0 : ℂ) ρ :=
    mem_ball_zero_iff.2 ((norm_div_conj_le hr ha).trans_lt (ha.trans_lt ha'))
  have h2 : DifferentiableAt ℂ (fun b : ℂ => r / b) (conj a) :=
    (differentiableAt_const _).div differentiableAt_id ha0
  have h3 := (h2.mul ((hf.differentiableAt (isOpen_ball.mem_nhds h1)).comp (conj a) h2)).conj_conj
  rwa [Complex.conj_conj] at h3

private theorem norm_ofReal_mul_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (z : ℂ) : ‖t * z‖ ≤ ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

private theorem norm_two_I_mul_le (hr : 0 < r) {z : ℂ} {B : ℝ} (hz : ‖z‖ ≤ √r * B) :
    ‖2 * Complex.I / √r * z‖ ≤ 2 * B := by
  have hr' := Real.sqrt_pos.2 hr
  rw [norm_mul, norm_div, norm_mul, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg hr'.le, mul_one, div_mul_eq_mul_div, div_le_iff₀ hr']
  linarith

/-- The coefficients of two functions on a ring, the second of them with a multiple of the first. -/
private theorem exists_coefficients {t : ℝ} (hρ : 0 < ρ) (hr : r ∈ Ioo 0 ((ρ / 8) ^ 2))
    (ht : t ∈ Icc (0 : ℝ) 1) {ζ κ : ℂ → ℂ} (hφ : ContinuousOn φ {a | √r ≤ ‖a‖ ∧ ‖a‖ < ρ})
    (hζ : ContinuousOn ζ {a | √r ≤ ‖a‖ ∧ ‖a‖ < ρ}) (hκ : ContinuousOn κ {a | √r ≤ ‖a‖ ∧ ‖a‖ < ρ})
    (hd : ∀ a : ℂ, √r < ‖a‖ → ‖a‖ < ρ →
      DifferentiableAt ℂ φ a ∧ DifferentiableAt ℂ (fun a => ζ a + t * (κ a * φ a)) a)
    (h0 : ∀ a : ℂ, ‖a‖ = √r → (φ a).im = 0 ∧ (ζ a).im = 0 ∧ (κ a).im = 0)
    (hκ' : ∀ a : ℂ, ρ / 2 ≤ ‖a‖ → ‖(κ a + Complex.I / √r) * a‖ ≤ 4) :
    ∃ (x y : ℝ) (f f' : ℂ → ℂ), DifferentiableOn ℂ f (ball 0 ρ) ∧ DifferentiableOn ℂ f' (ball 0 ρ) ∧
      (∀ a : ℂ, √r ≤ ‖a‖ → ‖a‖ < ρ → φ a = x + a * f a + reflected r f a ∧
        ζ a + t * ((κ a + Complex.I / √r) * φ a - 2 * Complex.I / √r * reflected r f a) =
          y + Complex.I * (t / √r * x : ℝ) + a * f' a + reflected r f' a) ∧
      ∀ M : ℝ, (∀ a : ℂ, ‖a‖ = 7 / 8 * ρ → ‖φ a / a‖ ≤ M ∧ ‖ζ a‖ ≤ M) →
        0 ≤ M ∧ |x| ≤ 7 / 8 * ρ * M ∧ |y| ≤ 14 * M ∧ |t / √r * x| ≤ 7 * M ∧
          ∀ a : ℂ, ‖a‖ ≤ 3 / 4 * ρ → ‖f a‖ ≤ 7 * M ∧ ‖f' a‖ ≤ 112 * M / ρ := by
  obtain ⟨hr0, hrρ⟩ := hr
  have hr' := Real.sqrt_pos.2 hr0
  have hrr := Real.mul_self_sqrt hr0.le
  have hδ : √r < ρ / 8 := (Real.sqrt_lt' (by positivity)).2 hrρ
  have h2r : 2 * r < ρ ^ 2 := by nlinarith
  obtain ⟨x, f, hf, hφf, hK⟩ := exists_circleParts hr0 hρ h2r hφ (fun a h h' => (hd a h h').1)
    fun a h _ => (h0 a h).1
  let H (a : ℂ) : ℂ := Complex.I * (a * f a) - Complex.I * reflected r f a
  let Z (a : ℂ) : ℂ := ζ a + t * (κ a * φ a) + t / √r * H a
  have hH (a : ℂ) (ha : √r ≤ ‖a‖) (ha' : ‖a‖ < ρ) : DifferentiableAt ℂ H a :=
    ((differentiableAt_id.mul (hf.differentiableAt (isOpen_ball.mem_nhds
      (mem_ball_zero_iff.2 ha')))).const_mul _).sub
        ((differentiableAt_reflected hr0 hf ha ha').const_mul _)
  have hZ : ContinuousOn Z {a | √r ≤ ‖a‖ ∧ ‖a‖ < ρ} :=
    (hζ.add (continuousOn_const.mul (hκ.mul hφ))).add (continuousOn_const.mul
      fun a ha => (hH a ha.1 ha.2).continuousAt.continuousWithinAt)
  have hZd (a : ℂ) (ha : √r < ‖a‖) (ha' : ‖a‖ < ρ) : DifferentiableAt ℂ Z a :=
    (hd a ha ha').2.add ((hH a ha.le ha').const_mul _)
  have hZ0 (a : ℂ) (ha : ‖a‖ = √r) : (Z a).im = 0 := by
    have ha0 : a ≠ 0 := norm_pos_iff.1 (ha ▸ hr')
    have h1 : r / conj a = a := by
      rw [div_eq_iff ((map_ne_zero _).2 ha0), Complex.mul_conj', ha]
      exact_mod_cast ((sq √r).trans hrr).symm
    obtain ⟨h2, h3, h4⟩ := h0 a ha
    have h5 : (H a).im = 0 := by
      simp only [H, reflected, h1]
      rw [← mul_sub, Complex.sub_conj]
      simp
    simp only [Z]
    rw [← Complex.ofReal_div, Complex.add_im, Complex.add_im, Complex.im_ofReal_mul,
      Complex.im_ofReal_mul, Complex.mul_im, h2, h3, h4, h5]
    ring
  obtain ⟨y, f', hf', hZf, hK'⟩ := exists_circleParts hr0 hρ h2r hZ hZd fun a h _ => hZ0 a h
  have hS (a : ℂ) (ha : √r ≤ ‖a‖) (ha' : ‖a‖ < ρ) : Z a + Complex.I * (t / √r * x : ℝ) =
      ζ a + t * ((κ a + Complex.I / √r) * φ a - 2 * Complex.I / √r * reflected r f a) := by
    have h1 : φ a = x + a * f a + reflected r f a := hφf a ha ha'
    simp only [Z, H]
    push_cast
    linear_combination (-Complex.I * t / √r) * h1
  refine ⟨x, y, f, f', hf, hf', fun a ha ha' => ⟨hφf a ha ha', ?_⟩, fun M h => ?_⟩
  · rw [← hS a ha ha', hZf a ha ha', reflected]
    ring
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (h (7 / 8 * ρ : ℝ) (by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)])).2
  obtain ⟨hx, hf7⟩ := hK (7 / 8 * ρ * M) fun a ha => by
    have h1 := (h a ha).1
    rwa [norm_div, ha, div_le_iff₀' (by positivity)] at h1
  replace hf7 (a : ℂ) (ha : ‖a‖ ≤ 3 / 4 * ρ) : ‖f a‖ ≤ 7 * M :=
    (hf7 a ha).trans_eq (by field_simp)
  have hS7 (a : ℂ) (ha : ‖a‖ = 7 / 8 * ρ) : ‖Z a + Complex.I * (t / √r * x : ℝ)‖ ≤ 7 * M := by
    obtain ⟨h1, h2⟩ := h a ha
    have ha0 : a ≠ 0 := norm_pos_iff.1 (by linarith)
    have h3 : √r * ‖a‖⁻¹ ≤ 1 / 7 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
      linarith
    have h4 : ‖reflected r f a‖ ≤ √r * M :=
      (norm_reflected_le hr0 (by linarith) hf7 (by linarith)).trans (by
        linarith [mul_le_mul_of_nonneg_left h3 (mul_nonneg hr'.le hM0)])
    have h5 : (κ a + Complex.I / √r) * φ a = (κ a + Complex.I / √r) * a * (φ a / a) := by
      field_simp
    rw [hS a (by linarith) (by linarith), h5]
    refine (norm_add_le_of_le h2 ((norm_ofReal_mul_le ht _).trans (norm_sub_le_of_le
      (norm_mul_le_of_le (hκ' a (by linarith)) h1) (norm_two_I_mul_le hr0 h4)))).trans ?_
    linarith
  have hX : |t / √r * x| ≤ 7 * M := abs_im_le_of_ring hr0 hρ h2r (hZ.add continuousOn_const)
    (fun a h h' => (hZd a h h').add_const _) (fun a ha => by simp [hZ0 a ha]) hS7
  obtain ⟨hy, hf14⟩ := hK' (14 * M) fun a ha => by
    have h1 := norm_sub_le (Z a + Complex.I * (t / √r * x : ℝ)) (Complex.I * (t / √r * x : ℝ))
    rw [add_sub_cancel_right, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs] at h1
    linarith [hS7 a ha]
  exact ⟨hM0, hx, hy, hX, fun a ha => ⟨hf7 a ha, (hf14 a ha).trans_eq (by ring)⟩⟩

/-- **Two functions on a ring** that are real on its inner circle.  The second one is holomorphic
when a large multiple of the first is added. -/
theorem exists_circleSections {t : ℝ} (hρ : 0 < ρ) (hr : r ∈ Ioo 0 ((ρ / 8) ^ 2))
    (ht : t ∈ Icc (0 : ℝ) 1) {ζ κ : ℂ → ℂ} (hφ : ContinuousOn φ {a | √r ≤ ‖a‖ ∧ ‖a‖ < ρ})
    (hζ : ContinuousOn ζ {a | √r ≤ ‖a‖ ∧ ‖a‖ < ρ}) (hκ : ContinuousOn κ {a | √r ≤ ‖a‖ ∧ ‖a‖ < ρ})
    (hd : ∀ a : ℂ, √r < ‖a‖ → ‖a‖ < ρ →
      DifferentiableAt ℂ φ a ∧ DifferentiableAt ℂ (fun a => ζ a + t * (κ a * φ a)) a)
    (h0 : ∀ a : ℂ, ‖a‖ = √r → (φ a).im = 0 ∧ (ζ a).im = 0 ∧ (κ a).im = 0) {k : ℂ}
    (hk : ‖k‖ ≤ 9 / 4)
    (hκ' : ∀ a : ℂ, ρ / 2 ≤ ‖a‖ → ‖κ a + Complex.I / √r - k / a‖ ≤ 6 * √r / ‖a‖ ^ 2) :
    let A : Set ℂ := {a | √r ≤ ‖a‖ ∧ ‖a‖ < ρ}
    let C : ℝ := 500 / ρ + 21 + ρ
    ∃ (x : ℝ) (f g : ℂ → ℂ), DifferentiableOn ℂ f (ball 0 ρ) ∧ DifferentiableOn ℂ g (ball 0 ρ) ∧
      ((∀ a ∈ A, 3 / 4 * ρ ≤ ‖a‖ → φ a = 0 ∧ ζ a = 0) → ∀ a ∈ A, φ a = 0 ∧ ζ a = 0) ∧
      ∀ M : ℝ, (∀ a ∈ A, 3 / 4 * ρ ≤ ‖a‖ → ‖φ a / a‖ ≤ M ∧ ‖ζ a‖ ≤ M) →
        (∀ a ∈ A, ρ / 2 ≤ ‖a‖ →
          ‖φ a / a - (x / a + f a)‖ ≤ C * √r * M ∧ ‖ζ a - g a‖ ≤ C * √r * M) ∧
        |(g 0).im - t / √r * x| ≤ C * t * M ∧ |x| ≤ C * M ∧ ∀ a ∈ A, ‖φ a - x‖ ≤ C * ‖a‖ * M := by
  intro A C
  have hr' := Real.sqrt_pos.2 hr.1
  have hδ : √r < ρ / 8 := (Real.sqrt_lt' (by positivity)).2 hr.2
  have hq {a : ℂ} (ha : ρ / 2 ≤ ‖a‖) : 0 < ‖a‖ ∧ √r * ‖a‖⁻¹ ≤ 1 / 4 := by
    have h1 : 0 < ‖a‖ := by linarith
    refine ⟨h1, ?_⟩
    rw [← div_eq_mul_inv, div_le_iff₀ h1]
    linarith
  obtain ⟨x, y, f, f', hf, hf', hfa, hM⟩ := exists_coefficients hρ hr ht hφ hζ hκ hd h0
    fun a ha => by
      obtain ⟨h1, h2⟩ := hq ha
      have h3 : (κ a + Complex.I / √r) * a = (κ a + Complex.I / √r - k / a) * a + k := by
        field_simp [norm_pos_iff.1 h1]
        ring
      have h4 : 6 * √r / ‖a‖ ^ 2 * ‖a‖ = 6 * (√r * ‖a‖⁻¹) := by field_simp
      rw [h3]
      refine (norm_add_le_of_le (norm_mul_le_of_le (hκ' a ha) le_rfl) hk).trans ?_
      linarith
  have hM' (M : ℝ) (h : ∀ a ∈ A, 3 / 4 * ρ ≤ ‖a‖ → ‖φ a / a‖ ≤ M ∧ ‖ζ a‖ ≤ M) :=
    hM M fun a ha => h a ⟨by linarith, by linarith⟩ (by linarith)
  refine ⟨x, f, fun a => y + Complex.I * (t / √r * x : ℝ) + a * f' a - k * (t * f a), hf,
    ((differentiableOn_id.mul hf').const_add _).sub ((hf.const_mul _).const_mul _),
    fun h a ha => ?_, fun M h => ?_⟩
  · by_cases ha' : 3 / 4 * ρ ≤ ‖a‖
    · exact h a ha ha'
    obtain ⟨-, hx, hy, -, hff⟩ := hM' 0 fun a ha ha' => by simp [h a ha ha']
    obtain ⟨h1, h2⟩ := hfa a ha.1 ha.2
    have h3 {f : ℂ → ℂ} (hf : ∀ a : ℂ, ‖a‖ ≤ 3 / 4 * ρ → ‖f a‖ ≤ 0) : a * f a = 0 ∧
        reflected r f a = 0 := by
      have h4 := norm_reflected_le hr.1 (by linarith) hf ha.1
      rw [mul_zero] at h4
      exact ⟨by rw [norm_le_zero_iff.1 (hf a (le_of_not_ge ha')), mul_zero], norm_le_zero_iff.1 h4⟩
    have h4 := h3 fun a ha => (hff a ha).1.trans_eq (by ring)
    have h5 := h3 fun a ha => (hff a ha).2.trans_eq (by ring)
    have h6 : x = 0 := abs_nonpos_iff.1 (hx.trans_eq (by ring))
    have h7 : y = 0 := abs_nonpos_iff.1 (hy.trans_eq (by ring))
    have h8 : φ a = 0 := by simp [h1, h6, h4]
    rw [h8, h4.2, h5.1, h5.2, h6, h7] at h2
    exact ⟨h8, by simpa using h2⟩
  · obtain ⟨hM0, hx, -, hX, hff⟩ := hM' M h
    have hr7 {a : ℂ} (ha : √r ≤ ‖a‖) : ‖reflected r f a‖ ≤ √r * (√r * ‖a‖⁻¹) * (7 * M) :=
      norm_reflected_le hr.1 (by linarith) (fun a ha => (hff a ha).1) ha
    have hφx {a : ℂ} (ha : a ∈ A) : ‖φ a - x‖ ≤ 14 * (‖a‖ * M) := by
      have ha0 : 0 < ‖a‖ := hr'.trans_le ha.1
      by_cases ha' : 3 / 4 * ρ ≤ ‖a‖
      · have h1 := (h a ha ha').1
        rw [norm_div, div_le_iff₀ ha0] at h1
        have h2 := norm_sub_le (φ a) x
        rw [Complex.norm_real, Real.norm_eq_abs] at h2
        linarith [mul_le_mul_of_nonneg_right ha' hM0, mul_nonneg ha0.le hM0]
      · have h1 : φ a - x = a * f a + reflected r f a := by
          rw [(hfa a ha.1 ha.2).1]
          ring
        have h2 : √r * (√r * ‖a‖⁻¹) ≤ ‖a‖ * 1 :=
          mul_le_mul ha.1 ((div_le_one ha0).2 ha.1) (by positivity) ha0.le
        rw [h1]
        refine (norm_add_le_of_le (norm_mul_le_of_le le_rfl (hff a (le_of_not_ge ha')).1)
          (hr7 ha.1)).trans ?_
        linarith [mul_le_mul_of_nonneg_right h2 hM0]
    have hC : 500 / ρ ≤ C ∧ 21 ≤ C ∧ ρ ≤ C := by
      have : 0 < 500 / ρ := by positivity
      refine ⟨?_, ?_, ?_⟩ <;> simp only [C] <;> linarith
    refine ⟨fun a ha ha' => ?_, ?_, ?_, fun a ha => ?_⟩
    · obtain ⟨ha0, h1⟩ := hq ha'
      have ha1 : a ≠ 0 := norm_pos_iff.1 ha0
      have ha2 := mul_nonneg hr'.le (inv_pos.2 ha0).le
      obtain ⟨q, hq⟩ : ∃ q, q = √r * M / ρ := ⟨_, rfl⟩
      have hq0 : 0 ≤ q := hq ▸ by positivity
      have hsmall {z : ℂ} (hz : ‖z‖ ≤ 500 * q) : ‖z‖ ≤ C * √r * M := by
        refine hz.trans ((?_ : _ = 500 / ρ * (√r * M)).trans_le ?_)
        · rw [hq]
          ring
        · rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right hC.1 (by positivity)
      have h2 : √r * ‖a‖⁻¹ * M ≤ 2 * q := by
        have h3 : ‖a‖⁻¹ ≤ 2 / ρ := by
          rw [inv_le_comm₀ ha0 (by positivity), inv_div]
          exact ha'
        have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hr'.le hM0)
        have h5 : √r * M * (2 / ρ) = 2 * q := by
          rw [hq]
          ring
        linarith
      have h3 : ‖reflected r f a / a‖ ≤ 4 * q := by
        rw [norm_div, div_eq_mul_inv]
        refine (mul_le_mul_of_nonneg_right (hr7 ha.1) (by positivity)).trans ?_
        linarith [mul_le_mul h1 h2 (by positivity) (by norm_num)]
      have h4 : ‖(κ a + Complex.I / √r - k / a) * φ a‖ ≤ 192 * q := by
        have h4 := norm_le_norm_sub_add (φ a) x
        rw [Complex.norm_real, Real.norm_eq_abs] at h4
        refine (norm_mul_le_of_le (hκ' a ha') (h4.trans (?_ : _ ≤ 16 * (‖a‖ * M)))).trans ?_
        · linarith [hφx ha, mul_le_mul_of_nonneg_right ha' hM0, mul_nonneg ha0.le hM0]
        · have h6 : 6 * √r / ‖a‖ ^ 2 * (16 * (‖a‖ * M)) = 96 * (√r * ‖a‖⁻¹ * M) := by
            field_simp
            ring
          linarith
      have h5 : ‖2 * Complex.I / √r * reflected r f a‖ ≤ 28 * q :=
        (norm_two_I_mul_le hr.1 ((hr7 ha.1).trans_eq (mul_assoc _ _ _))).trans (by linarith)
      have h6 : ‖√r * (t / √r * x : ℝ) / a‖ ≤ 14 * q := by
        rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr'.le,
          Real.norm_eq_abs, div_eq_mul_inv]
        linarith [mul_le_mul_of_nonneg_left hX ha2]
      have h7 : ‖reflected r f' a‖ ≤ 28 * q := by
        refine (norm_reflected_le hr.1 (by linarith) (fun a ha => (hff a ha).2) ha.1).trans ?_
        have h7 : √r * (√r * ‖a‖⁻¹) * (112 * M / ρ) = √r * ‖a‖⁻¹ * (112 * q) := by
          rw [hq]
          ring
        linarith [mul_le_mul_of_nonneg_right h1 hq0]
      obtain ⟨h8, h9⟩ := hfa a ha.1 ha.2
      constructor
      · refine hsmall ((?_ : _ = ‖reflected r f a / a‖).trans_le (h3.trans (by linarith)))
        rw [h8]
        congr 1
        field_simp
        ring
      · have h10 : ζ a - (y + Complex.I * (t / √r * x : ℝ) + a * f' a - k * (t * f a)) =
            reflected r f' a - t * ((κ a + Complex.I / √r - k / a) * φ a +
              k * (reflected r f a / a) - 2 * Complex.I / √r * reflected r f a) -
                k * (√r * (t / √r * x : ℝ) / a) := by
          have h11 : (√r : ℂ) * (√r : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (by exact_mod_cast hr'.ne')
          push_cast at h9 ⊢
          linear_combination h9 - (t * k / a) * h8 - k * t * f a * mul_inv_cancel₀ ha1 +
            k * t * x * a⁻¹ * h11
        rw [h10]
        refine hsmall ((norm_sub_le_of_le (norm_sub_le_of_le h7 ((norm_ofReal_mul_le ht _).trans
          (norm_sub_le_of_le (norm_add_le_of_le h4 (norm_mul_le_of_le hk h3)) h5)))
            (norm_mul_le_of_le hk h6)).trans ?_)
        linarith
    · have h1 : (y + Complex.I * (t / √r * x : ℝ) + 0 * f' 0 - k * (t * f 0)).im - t / √r * x =
          -(k * (t * f 0)).im := by
        simp
      rw [h1, abs_neg]
      refine (Complex.abs_im_le_norm _).trans ((norm_mul_le_of_le hk (norm_mul_le_of_le
        (Complex.norm_real t).le (hff 0 (by simpa using hρ.le)).1)).trans ?_)
      rw [Real.norm_of_nonneg ht.1]
      linarith [mul_le_mul_of_nonneg_right hC.2.1 (mul_nonneg ht.1 hM0), mul_nonneg ht.1 hM0]
    · linarith [mul_le_mul_of_nonneg_right hC.2.2 hM0, mul_nonneg hρ.le hM0]
    · have h1 := mul_nonneg (norm_nonneg a) hM0
      linarith [hφx ha, mul_le_mul_of_nonneg_right hC.2.1 h1]

end BareCurves
