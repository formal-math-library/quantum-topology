/-
Holomorphic functions on a ring as sums of functions on two discs.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.CircleParameter
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Holomorphic functions on a ring

A ring with the coordinates `a` and `b`, where `a * b = -r`, joins two discs.  A holomorphic
function on it is the sum of a constant and of holomorphic functions on the two discs that vanish at
the centres.  Each part is bounded by the function near its end of the ring.

## Main results

* `BareCurves.exists_ringParts`, `BareCurves.exists_realRingParts`: the parts.
* `BareCurves.eq_zero_of_ring`: a function that vanishes at one end of the ring is zero.
-/

open Metric Set
open scoped ComplexConjugate Real

noncomputable section

namespace BareCurves

/-- Two circles have the same integral of a function that is holomorphic between them. -/
private theorem circleIntegral_eq {G : ℂ → ℂ} {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s')
    (hG : ∀ ζ : ℂ, ‖ζ‖ ∈ uIcc s s' → DifferentiableAt ℂ G ζ) :
    (∮ ζ in C(0, s), G ζ) = ∮ ζ in C(0, s'), G ζ := by
  wlog h : s' ≤ s generalizing s s'
  · exact (this hs' hs (fun ζ hζ => hG ζ (uIcc_comm s s' ▸ hζ)) (le_of_not_ge h)).symm
  rw [uIcc_of_ge h] at hG
  refine Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hs' h
    countable_empty (fun ζ hζ => ?_) fun ζ hζ => hG ζ ?_
  · exact (hG ζ ⟨not_lt.1 fun h => hζ.2 (mem_ball_zero_iff.2 h),
      mem_closedBall_zero_iff.1 hζ.1⟩).continuousAt.continuousWithinAt
  · exact ⟨not_lt.1 fun h => hζ.1.2 (mem_closedBall_zero_iff.2 h.le),
      (mem_ball_zero_iff.1 hζ.1.1).le⟩

/-- Integrals over circles are holomorphic functions of a parameter. -/
private theorem differentiableAt_circleIntegral {G : ℂ → ℂ} {D : ℂ × ℂ → ℂ}
    (hD : Differentiable ℂ D) {l u s : ℝ} (hl : 0 ≤ l) (hs : s ∈ Ioo l u)
    (hG : ∀ ζ : ℂ, ‖ζ‖ ∈ Ioo l u → DifferentiableAt ℂ G ζ) {b : ℂ}
    (hb : ∀ ζ : ℂ, ‖ζ‖ = s → D (b, ζ) ≠ 0) :
    DifferentiableAt ℂ (fun b => ∮ ζ in C(0, s), (D (b, ζ))⁻¹ * G ζ) b := by
  let W : Set (ℂ × ℂ) := {q | ‖q.2‖ ∈ Ioo l u ∧ D q ≠ 0}
  have hW : IsOpen W := (isOpen_Ioo.preimage (by fun_prop)).inter
    (isOpen_ne_fun hD.continuous continuous_const)
  exact (StableMappingClass.Moduli.hasFDerivAt_circleIntegral_param
    (Φ := fun q : ℂ × ℂ => (D q)⁻¹ * G q.2) hW (fun q hq => (((hD q).inv hq.2).mul
      ((hG _ hq.1).comp q differentiableAt_snd)).differentiableWithinAt) (hl.trans hs.1.le)
        fun ζ hζ => ⟨(mem_sphere_zero_iff_norm.1 hζ).symm ▸ hs,
          hb ζ (mem_sphere_zero_iff_norm.1 hζ)⟩).choose_spec.1.differentiableAt

/-- **Cauchy's formula** for a ring. -/
private theorem eq_circleIntegral_sub {F : ℂ → ℂ} {l u s s' : ℝ} (hl : 0 ≤ l)
    (hF : ∀ ζ : ℂ, ‖ζ‖ ∈ Ioo l u → DifferentiableAt ℂ F ζ) {a : ℂ} (hs : l < s) (hsa : s < ‖a‖)
    (has : ‖a‖ < s') (hs' : s' < u) :
    F a = (2 * π * Complex.I : ℂ)⁻¹ * ((∮ ζ in C(0, s'), (ζ - a)⁻¹ * F ζ) -
      ∮ ζ in C(0, s), (ζ - a)⁻¹ * F ζ) := by
  have hO : IsOpen {ζ : ℂ | ‖ζ‖ ∈ Ioo l u} := isOpen_Ioo.preimage continuous_norm
  have ha : {ζ : ℂ | ‖ζ‖ ∈ Ioo l u} ∈ nhds a :=
    hO.mem_nhds ⟨hs.trans hsa, has.trans hs'⟩
  have h1 := (Complex.differentiableOn_dslope ha).2
    fun ζ hζ => (hF ζ hζ).differentiableWithinAt
  have h2 := circleIntegral_eq ((norm_nonneg a).trans_lt has) (hl.trans_lt hs) fun ζ hζ =>
    h1.differentiableAt (hO.mem_nhds (ordConnected_Ioo.uIcc_subset
      ⟨hs.trans (hsa.trans has), hs'⟩ ⟨hs, (hsa.trans has).trans hs'⟩ hζ))
  have h3 (t : ℝ) (ht : t ∈ Ioo l u) (hta : t ≠ ‖a‖) : (∮ ζ in C(0, t), dslope F a ζ) =
      (∮ ζ in C(0, t), (ζ - a)⁻¹ * F ζ) - F a * ∮ ζ in C(0, t), (ζ - a)⁻¹ := by
    have hsub : ∀ ζ ∈ sphere (0 : ℂ) t, ζ - a ≠ 0 := fun ζ hζ => sub_ne_zero.2 fun e =>
      hta (by rw [← e, mem_sphere_zero_iff_norm.1 hζ])
    have h4 : ContinuousOn (fun ζ => (ζ - a)⁻¹) (sphere 0 t) :=
      (continuousOn_id.sub continuousOn_const).inv₀ hsub
    have h5 : ContinuousOn F (sphere 0 t) := fun ζ hζ =>
      (hF ζ ((mem_sphere_zero_iff_norm.1 hζ).symm ▸ ht)).continuousAt.continuousWithinAt
    have ht0 : 0 ≤ t := hl.trans ht.1.le
    rw [← circleIntegral.integral_const_mul, ← circleIntegral.integral_sub
      (f := fun ζ => (ζ - a)⁻¹ * F ζ) (g := fun ζ => F a * (ζ - a)⁻¹)
      ((h4.mul h5).circleIntegrable ht0) ((continuousOn_const.mul h4).circleIntegrable ht0)]
    refine circleIntegral.integral_congr ht0 fun ζ hζ => ?_
    simp only [dslope_of_ne _ (sub_ne_zero.1 (hsub ζ hζ)), slope_def_field]
    ring
  rw [h3 s' ⟨hs.trans (hsa.trans has), hs'⟩ has.ne', h3 s ⟨hs, (hsa.trans has).trans hs'⟩ hsa.ne,
    circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_zero_iff.2 has),
    DiffContOnCl.circleIntegral_eq_zero (hl.trans hs.le) (f := fun ζ => (ζ - a)⁻¹)
      (DifferentiableOn.diffContOnCl ((differentiableOn_id.sub_const a).inv fun ζ hζ =>
        sub_ne_zero.2 fun (e : ζ = a) => hsa.not_ge (by
          rw [← e]
          simpa using closure_ball_subset_closedBall hζ))), mul_zero, sub_zero] at h2
  rw [← h2]
  field_simp [Complex.two_pi_I_ne_zero]
  ring

/-- **The parts of a holomorphic function on a ring.** -/
theorem exists_ringParts {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (h : 2 * r < ρ ^ 2) {F : ℂ → ℂ}
    (hF : ∀ a : ℂ, r < ρ * ‖a‖ → ‖a‖ < ρ → DifferentiableAt ℂ F a) :
    ∃ (x : ℂ) (f f' : ℂ → ℂ), DifferentiableOn ℂ f (ball 0 ρ) ∧ DifferentiableOn ℂ f' (ball 0 ρ) ∧
      (∀ a b : ℂ, r < ρ * ‖a‖ → ‖a‖ < ρ → a * b = -r → F a = x + a * f a + b * f' b) ∧
      (∀ K : ℝ, (∀ a : ℂ, ‖a‖ = 7 / 8 * ρ → ‖F a‖ ≤ K) →
        ‖x‖ ≤ K ∧ ∀ a : ℂ, ‖a‖ ≤ 3 / 4 * ρ → ‖f a‖ ≤ 8 * K / ρ) ∧
      ∀ K : ℝ, (∀ a : ℂ, ρ * ‖a‖ = 8 / 7 * r → ‖F a‖ ≤ K) →
        ‖x‖ ≤ K ∧ ∀ b : ℂ, ‖b‖ ≤ 3 / 4 * ρ → ‖f' b‖ ≤ 8 * K / ρ := by
  let l : ℝ := r / ρ
  have hl : 0 < l := div_pos hr hρ
  have hl' {t : ℝ} : l < t ↔ r < ρ * t := by rw [div_lt_iff₀ hρ, mul_comm]
  have hlρ : l < ρ := hl'.2 (by nlinarith)
  have hF' (ζ : ℂ) (hζ : ‖ζ‖ ∈ Ioo l ρ) : DifferentiableAt ℂ F ζ := hF ζ (hl'.1 hζ.1) hζ.2
  have hF'' (ζ : ℂ) (hζ : ‖ζ‖ ∈ Ioo l ρ) : DifferentiableAt ℂ (fun ζ => ζ⁻¹ * F ζ) ζ :=
    (differentiableAt_inv (norm_pos_iff.1 (hl.trans hζ.1))).mul (hF' ζ hζ)
  let σ (t : ℝ) : ℝ := (max t l + ρ) / 2
  have hσ {t : ℝ} (ht : t < ρ) : t < σ t ∧ l < σ t ∧ σ t < ρ := by
    have h1 := le_max_left t l
    have h2 := le_max_right t l
    have h3 := max_lt ht hlρ
    refine ⟨?_, ?_, ?_⟩ <;> simp only [σ] <;> linarith
  let x : ℂ := (2 * π * Complex.I : ℂ)⁻¹ * ∮ ζ in C(0, σ 0), ζ⁻¹ * F ζ
  let f (a : ℂ) : ℂ := (2 * π * Complex.I : ℂ)⁻¹ *
    ∮ ζ in C(0, σ ‖a‖), (ζ - a)⁻¹ * (ζ⁻¹ * F ζ)
  let f' (b : ℂ) : ℂ := -((2 * π * Complex.I : ℂ)⁻¹ *
    ∮ ζ in C(0, r / σ ‖b‖), (b * ζ + r)⁻¹ * F ζ)
  have hx {s : ℝ} (hs : l < s) (hs' : s < ρ) :
      x = (2 * π * Complex.I : ℂ)⁻¹ * ∮ ζ in C(0, s), ζ⁻¹ * F ζ :=
    congrArg (_ * ·) (circleIntegral_eq (hσ hρ).1 (hl.trans hs) fun ζ hζ =>
      hF'' ζ (ordConnected_Ioo.uIcc_subset (hσ hρ).2 ⟨hs, hs'⟩ hζ))
  have hf {a : ℂ} {s : ℝ} (ha : ‖a‖ < s) (hs : l < s) (hs' : s < ρ) :
      f a = (2 * π * Complex.I : ℂ)⁻¹ * ∮ ζ in C(0, s), (ζ - a)⁻¹ * (ζ⁻¹ * F ζ) := by
    have h1 := hσ (ha.trans hs')
    refine congrArg (_ * ·) (circleIntegral_eq (hl.trans h1.2.1) (hl.trans hs) fun ζ hζ => ?_)
    have h2 : ‖a‖ < ‖ζ‖ := (ordConnected_Ioi.uIcc_subset h1.1 ha) hζ
    exact ((differentiableAt_id.sub_const a).inv (sub_ne_zero.2 fun h => h2.ne (h ▸ rfl))).mul
      (hF'' ζ (ordConnected_Ioo.uIcc_subset h1.2 ⟨hs, hs'⟩ hζ))
  have hne {b ζ : ℂ} (h : ‖b‖ * ‖ζ‖ < r) : b * ζ + r ≠ 0 := fun h' => by
    rw [← norm_mul, eq_neg_of_add_eq_zero_left h', norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hr.le] at h
    exact h.false
  have hf' {b : ℂ} {s : ℝ} (hb : ‖b‖ * s < r) (hs : l < s) (hs' : s < ρ) :
      f' b = -((2 * π * Complex.I : ℂ)⁻¹ * ∮ ζ in C(0, s), (b * ζ + r)⁻¹ * F ζ) := by
    have h0 : ‖b‖ < ρ := by
      have h1 := (lt_div_iff₀ (hl.trans hs)).2 hb
      have h2 := hl'.1 hs
      exact h1.trans ((div_lt_iff₀ (hl.trans hs)).2 h2)
    obtain ⟨h1, h2, h3⟩ := hσ h0
    have h4 := hl.trans h2
    have h5 : r / σ ‖b‖ ∈ Ioo l ρ :=
      ⟨div_lt_div_of_pos_left hr h4 h3, (div_lt_iff₀ h4).2 (hl'.1 h2)⟩
    have h6 : ‖b‖ * (r / σ ‖b‖) < r := by
      rw [mul_div_left_comm]
      exact mul_lt_of_lt_one_right hr ((div_lt_one h4).2 h1)
    refine congrArg (-(_ * ·)) (circleIntegral_eq (hl.trans h5.1) (hl.trans hs) fun ζ hζ => ?_)
    refine (((differentiableAt_id.const_mul b).add_const (r : ℂ)).inv (hne ?_)).mul
      (hF' ζ (ordConnected_Ioo.uIcc_subset h5 ⟨hs, hs'⟩ hζ))
    exact (ordConnected_Iio.preimage_mono (monotone_mul_left_of_nonneg
      (norm_nonneg b))).uIcc_subset h6 hb hζ
  have hxK {s K : ℝ} (hs : l < s) (hs' : s < ρ) (hK : ∀ ζ : ℂ, ‖ζ‖ = s → ‖F ζ‖ ≤ K) :
      ‖x‖ ≤ K := by
    have h1 := hl.trans hs
    rw [hx hs hs', ← smul_eq_mul]
    refine (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const h1.le
      (C := s⁻¹ * K) fun ζ hζ => ?_).trans_eq (mul_inv_cancel_left₀ h1.ne' K)
    have h2 := mem_sphere_zero_iff_norm.1 hζ
    rw [norm_mul, norm_inv, h2]
    exact mul_le_mul_of_nonneg_left (hK ζ h2) (inv_pos.2 h1).le
  refine ⟨x, f, f', fun a ha => ?_, fun b hb => ?_, fun a b ha ha' hab => ?_, fun K hK => ?_,
    fun K hK => ?_⟩
  · obtain ⟨s, hs, hs'⟩ := exists_between (max_lt (mem_ball_zero_iff.1 ha) hlρ)
    obtain ⟨hs, hls⟩ := max_lt_iff.1 hs
    have h1 := differentiableAt_circleIntegral (D := fun q => q.2 - q.1) (by fun_prop) hl.le
      ⟨hls, hs'⟩ hF'' (b := a) fun ζ hζ => sub_ne_zero.2
        fun (h : ζ = a) => hs.ne (h ▸ hζ)
    refine ((h1.const_mul (2 * π * Complex.I : ℂ)⁻¹).congr_of_eventuallyEq
      ?_).differentiableWithinAt
    filter_upwards [continuous_norm.continuousAt.eventually_lt_const hs] with a' ha'
      using hf ha' hls hs'
  · have h1 := mem_ball_zero_iff.1 hb
    have h2 : ‖b‖ * l < r := by
      rw [mul_div_left_comm]
      exact mul_lt_of_lt_one_right hr ((div_lt_one hρ).2 h1)
    have h3 : ∀ᶠ s in nhdsWithin l (Ioi l), ‖b‖ * s < r ∧ s < ρ := nhdsWithin_le_nhds
      (((continuousAt_const.mul continuousAt_id).eventually_lt_const h2).and
        (eventually_lt_nhds hlρ))
    obtain ⟨s, ⟨hs, hs'⟩, hls⟩ := (h3.and self_mem_nhdsWithin).exists
    have h3 := differentiableAt_circleIntegral (D := fun q => q.1 * q.2 + r) (by fun_prop) hl.le
      ⟨hls, hs'⟩ hF' (b := b) fun ζ hζ => hne (hζ.symm ▸ hs)
    refine (((h3.const_mul (2 * π * Complex.I : ℂ)⁻¹).neg).congr_of_eventuallyEq
      ?_).differentiableWithinAt
    filter_upwards [(continuous_norm.mul continuous_const).continuousAt.eventually_lt_const hs]
      with b' hb' using hf' hb' hls hs'
  · obtain ⟨s, hs, hs'⟩ := exists_between (hl'.2 ha)
    obtain ⟨t, ht, ht'⟩ := exists_between ha'
    have hb : b ≠ 0 := fun h => by simp [h, hr.ne'] at hab
    have h1 : ‖b‖ * s < r := by
      have h2 : ‖b‖ * ‖a‖ = r := by
        rw [mul_comm, ← norm_mul, hab, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.le]
      rw [← h2]
      exact mul_lt_mul_of_pos_left hs' (norm_pos_iff.2 hb)
    have hsρ := hs'.trans ha'
    have htl := hs.trans (hs'.trans ht)
    have h2 : (∮ ζ in C(0, t), (ζ - a)⁻¹ * F ζ) =
        (∮ ζ in C(0, t), ζ⁻¹ * F ζ) + a * ∮ ζ in C(0, t), (ζ - a)⁻¹ * (ζ⁻¹ * F ζ) := by
      have h3 : ContinuousOn (fun ζ => ζ⁻¹ * F ζ) (sphere 0 t) := fun ζ hζ =>
        (hF'' ζ ((mem_sphere_zero_iff_norm.1 hζ).symm ▸ ⟨htl, ht'⟩)).continuousAt.continuousWithinAt
      have h4 : ∀ ζ ∈ sphere (0 : ℂ) t, ζ - a ≠ 0 := fun ζ hζ => sub_ne_zero.2 fun h =>
        ht.ne (h ▸ mem_sphere_zero_iff_norm.1 hζ)
      have h5 : ContinuousOn (fun ζ => a * ((ζ - a)⁻¹ * (ζ⁻¹ * F ζ))) (sphere 0 t) :=
        continuousOn_const.mul (((continuousOn_id.sub continuousOn_const).inv₀ h4).mul h3)
      have ht0 := (hl.trans htl).le
      rw [← circleIntegral.integral_const_mul, ← circleIntegral.integral_add
        (h3.circleIntegrable ht0) (h5.circleIntegrable ht0)]
      refine circleIntegral.integral_congr ht0 fun ζ hζ => ?_
      have h6 := h4 ζ hζ
      have h7 : ζ ≠ 0 := norm_pos_iff.1 ((mem_sphere_zero_iff_norm.1 hζ).symm ▸ hl.trans htl)
      field_simp
      ring
    have h3 : (∮ ζ in C(0, s), (ζ - a)⁻¹ * F ζ) = b * ∮ ζ in C(0, s), (b * ζ + r)⁻¹ * F ζ := by
      rw [← circleIntegral.integral_const_mul]
      refine circleIntegral.integral_congr (hl.trans hs).le fun ζ hζ => ?_
      have h4 : b * ζ + r = b * (ζ - a) := by linear_combination hab
      change (ζ - a)⁻¹ * F ζ = b * ((b * ζ + r)⁻¹ * F ζ)
      rw [h4, mul_inv, mul_assoc, mul_inv_cancel_left₀ hb]
    rw [eq_circleIntegral_sub hl.le hF' hs hs' ht ht', hx htl ht', hf ht htl ht', hf' h1 hs hsρ,
      h2, h3]
    ring
  · have h1 : l < 7 / 8 * ρ := hl'.2 (by nlinarith)
    have h2 : 7 / 8 * ρ < ρ := by linarith
    have h3 := hl.trans h1
    refine ⟨hxK h1 h2 hK, fun a ha => ?_⟩
    have h4 : ‖a‖ < 7 / 8 * ρ := by linarith
    rw [hf h4 h1 h2, ← smul_eq_mul]
    refine (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const h3.le
      (C := (ρ / 8)⁻¹ * ((7 / 8 * ρ)⁻¹ * K)) fun ζ hζ => ?_).trans_eq (by field_simp)
    have h5 := mem_sphere_zero_iff_norm.1 hζ
    have h6 : ρ / 8 ≤ ‖ζ - a‖ := by linarith [norm_sub_norm_le ζ a]
    rw [norm_mul, norm_mul, norm_inv, norm_inv, h5]
    have h7 := hK ζ h5
    gcongr
  · have h1 : l < 8 / 7 * l := by linarith
    have h2 : 8 / 7 * l < ρ := by
      have h3 : ρ * (8 / 7 * l) = 8 / 7 * r := by
        rw [mul_left_comm, mul_div_cancel₀ _ hρ.ne']
      nlinarith
    have h3 : ∀ ζ : ℂ, ‖ζ‖ = 8 / 7 * l → ‖F ζ‖ ≤ K := fun ζ hζ => hK ζ (by
      rw [hζ, mul_left_comm, mul_div_cancel₀ _ hρ.ne'])
    refine ⟨hxK h1 h2 h3, fun b hb => ?_⟩
    have h4 : ‖b‖ * (8 / 7 * l) ≤ 6 / 7 * r := by
      refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans_eq ?_
      rw [show l = r / ρ from rfl]
      field_simp
      norm_num
    rw [hf' (h4.trans_lt (by linarith)) h1 h2, norm_neg, ← smul_eq_mul]
    refine (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const (hl.trans h1).le
      (C := (r / 7)⁻¹ * K) fun ζ hζ => ?_).trans_eq ?_
    · have h5 := mem_sphere_zero_iff_norm.1 hζ
      have h6 : r / 7 ≤ ‖b * ζ + r‖ := by
        have h7 := norm_sub_norm_le (r : ℂ) (-(b * ζ))
        rw [norm_neg, norm_mul, h5, Complex.norm_real, Real.norm_of_nonneg hr.le, sub_neg_eq_add,
          add_comm (r : ℂ)] at h7
        linarith
      rw [norm_mul, norm_inv]
      have h7 := h3 ζ h5
      gcongr
    · rw [show l = r / ρ from rfl]
      field_simp

/-- **The parts of a real function**: if the function commutes with the conjugation, its parts are
real on the real line. -/
theorem exists_realRingParts {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (h : 2 * r < ρ ^ 2) {F : ℂ → ℂ}
    (hF : ∀ a : ℂ, r < ρ * ‖a‖ → ‖a‖ < ρ → DifferentiableAt ℂ F a ∧ F (conj a) = conj (F a)) :
    ∃ (x : ℝ) (f f' : ℂ → ℂ), (∀ h ∈ ({f, f'} : Set (ℂ → ℂ)), DifferentiableOn ℂ h (ball 0 ρ) ∧
        ∀ a : ℂ, a.im = 0 → (h a).im = 0) ∧
      (∀ a b : ℂ, r < ρ * ‖a‖ → ‖a‖ < ρ → a * b = -r → F a = x + a * f a + b * f' b) ∧
      (∀ K : ℝ, (∀ a : ℂ, ‖a‖ = 7 / 8 * ρ → ‖F a‖ ≤ K) →
        |x| ≤ K ∧ ∀ a : ℂ, ‖a‖ ≤ 3 / 4 * ρ → ‖f a‖ ≤ 8 * K / ρ) ∧
      ∀ K : ℝ, (∀ a : ℂ, ρ * ‖a‖ = 8 / 7 * r → ‖F a‖ ≤ K) →
        |x| ≤ K ∧ ∀ b : ℂ, ‖b‖ ≤ 3 / 4 * ρ → ‖f' b‖ ≤ 8 * K / ρ := by
  obtain ⟨x, f, f', hf, hf', hFx, h1, h2⟩ :=
    exists_ringParts hr hρ h fun a ha ha' => (hF a ha ha').1
  let R (f : ℂ → ℂ) (a : ℂ) : ℂ := (f a + conj (f (conj a))) / 2
  have hR {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 ρ)) :
      DifferentiableOn ℂ (R f) (ball 0 ρ) ∧ ∀ a : ℂ, a.im = 0 → (R f a).im = 0 := by
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · have h3 : conj a ∈ ball (0 : ℂ) ρ := by simpa using ha
      have h4 := (hf.differentiableAt (isOpen_ball.mem_nhds h3)).conj_conj
      rw [Complex.conj_conj] at h4
      exact (((hf.differentiableAt (isOpen_ball.mem_nhds ha)).add h4).div_const
        2).differentiableWithinAt
    · simp [R, Complex.conj_eq_iff_im.2 ha]
  have hR' {f : ℂ → ℂ} {K : ℝ} (h : ∀ a : ℂ, ‖a‖ ≤ 3 / 4 * ρ → ‖f a‖ ≤ K) {a : ℂ}
      (ha : ‖a‖ ≤ 3 / 4 * ρ) : ‖R f a‖ ≤ K := by
    have h3 := h a ha
    have h4 := h (conj a) (by rwa [Complex.norm_conj])
    rw [norm_div, Complex.norm_two, div_le_iff₀ two_pos]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_conj]
    linarith
  refine ⟨x.re, R f, R f', ?_, fun a b ha ha' hab => ?_, fun K hK => ?_, fun K hK => ?_⟩
  · rintro _ (rfl | rfl)
    exacts [hR hf, hR hf']
  · have h3 := hFx (conj a) (conj b) (by rwa [Complex.norm_conj]) (by rwa [Complex.norm_conj])
      (by rw [← map_mul, hab, map_neg, Complex.conj_ofReal])
    have h4 := congrArg conj ((hF a ha ha').2.symm.trans h3)
    simp only [Complex.conj_conj, map_add, map_mul] at h4
    rw [Complex.re_eq_add_conj]
    linear_combination (hFx a b ha ha' hab + h4) / 2
  · obtain ⟨h3, h4⟩ := h1 K hK
    exact ⟨(Complex.abs_re_le_norm x).trans h3, fun a ha => hR' h4 ha⟩
  · obtain ⟨h3, h4⟩ := h2 K hK
    exact ⟨(Complex.abs_re_le_norm x).trans h3, fun a ha => hR' h4 ha⟩

/-- Rings are connected. -/
private theorem isPreconnected_ring {l : ℝ} (hl : 0 ≤ l) (u : ℝ) :
    IsPreconnected {a : ℂ | ‖a‖ ∈ Ioo l u} := by
  have h1 : (fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) '' (Ioo l u ×ˢ univ) =
      {a : ℂ | ‖a‖ ∈ Ioo l u} := by
    ext a
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [mem_ofPred_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (hl.trans hq.1.1.le)]
      exact hq.1
    · exact fun ha => ⟨(‖a‖, a.arg), ⟨ha, mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I a⟩
  rw [← h1]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)

/-- **Unique continuation** from one end of a ring. -/
theorem eq_zero_of_ring {l m u : ℝ} (hl : 0 ≤ l) (hm : m < u) {F : ℂ → ℂ}
    (hF : ∀ a : ℂ, ‖a‖ ∈ Ioo l u → DifferentiableAt ℂ F a)
    (h : ∀ a : ℂ, ‖a‖ ∈ Ioo m u → F a = 0) {a : ℂ} (ha : ‖a‖ ∈ Ioo l u) : F a = 0 := by
  have hO (t : ℝ) : IsOpen {a : ℂ | ‖a‖ ∈ Ioo t u} := isOpen_Ioo.preimage continuous_norm
  obtain ⟨t, ht, htu⟩ := exists_between (max_lt hm (ha.1.trans ha.2))
  have ht0 : ‖(t : ℂ)‖ = t := by
    rw [Complex.norm_real, Real.norm_of_nonneg (hl.trans ((le_max_right m l).trans ht.le))]
  have h1 : (fun a => F a) =ᶠ[nhds (t : ℂ)] 0 := by
    filter_upwards [(hO m).mem_nhds (x := (t : ℂ))
      ⟨ht0.symm ▸ (le_max_left m l).trans_lt ht, ht0.symm ▸ htu⟩] with a ha using h a ha
  exact (DifferentiableOn.analyticOnNhd (fun a ha => (hF a ha).differentiableWithinAt)
    (hO l)).eqOn_zero_of_preconnected_of_eventuallyEq_zero (isPreconnected_ring hl u)
      (z₀ := (t : ℂ)) ⟨ht0.symm ▸ (le_max_right m l).trans_lt ht, ht0.symm ▸ htu⟩ h1 ha

end BareCurves
