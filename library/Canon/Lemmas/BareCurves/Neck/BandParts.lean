/-
Holomorphic functions on a half ring with a correction term near its middle.
-/
import Canon.Lemmas.Analysis.Complex.RealLineReflection
import Canon.Lemmas.BareCurves.Neck.RingParts

/-!
# Functions on a thin band

A thin half ring with the coordinates `a` and `b`, where `a * b = -r`, joins two half discs.  Let
`φ` be holomorphic on it, and let `z` be so after a correction by a multiple of `φ`, which is small
at the end `a` and nearly constant at the end `b`.  If both are real on the real line, they are near
functions on the two half discs.

## Main results

* `BareCurves.exists_bandParts`: the functions on the half discs, with estimates.
-/

open Complex Metric Set
open scoped ComplexConjugate

noncomputable section

namespace BareCurves

/-- The estimates at one end of the band. -/
private theorem norm_sub_le_of_end {ρ r M t : ℝ} (hρ : 0 < ρ) (hr : r ∈ Ioo 0 (ρ ^ 2 / 16))
    (hM : 0 ≤ M) (ht : t ∈ Icc (0 : ℝ) 1) {a b φ x f f' z g h' n : ℂ} (hab : ‖a‖ * ‖b‖ = r)
    (ha : ρ / 2 ≤ ‖a‖) (hφ : φ = x + a * f + b * f') (hz : z = g + b * h' - t / √r * n * φ)
    (hf : ‖f'‖ ≤ 8 * M) (hh : ‖h'‖ ≤ 24 * M / √r) (hn : ‖n‖ ≤ 2 * r / ‖a‖ ^ 2)
    (hφ' : ‖φ‖ ≤ 17 * ρ * M) :
    ‖φ / a - (x / a + f)‖ ≤ 184 / ρ * √r * M ∧ ‖z - g‖ ≤ 184 / ρ * √r * M := by
  obtain ⟨q, hq, rfl⟩ : ∃ q : ℝ, 0 < q ∧ q ^ 2 = r :=
    ⟨√r, Real.sqrt_pos.2 hr.1, Real.sq_sqrt hr.1.le⟩
  rw [Real.sqrt_sq hq.le] at hz hh ⊢
  have ha0 : 0 < ‖a‖ := (half_pos hρ).trans_le ha
  have hqρ : q ≤ ρ / 4 := by nlinarith [hr.2]
  have hb : ‖b‖ ≤ 2 * q ^ 2 / ρ := by
    rw [le_div_iff₀ hρ]
    nlinarith [norm_nonneg b]
  constructor
  · have h1 : φ / a - (x / a + f) = b * f' / a := by
      rw [hφ]
      field_simp [norm_pos_iff.1 ha0]
      ring
    rw [h1, norm_div, norm_mul, div_le_iff₀ ha0]
    calc ‖b‖ * ‖f'‖ ≤ 2 * q ^ 2 / ρ * (8 * M) := by gcongr
      _ = 16 / ρ * q * M * q := by ring
      _ ≤ 184 / ρ * q * M * ‖a‖ := by
        gcongr
        · norm_num
        · linarith
  · have h1 : z - g = b * h' - t / q * n * φ := by
      rw [hz]
      ring
    have h2 : ‖n‖ ≤ 8 * q ^ 2 / ρ ^ 2 := by
      refine hn.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul ha ha (by positivity) ha0.le, sq_nonneg q]
    have h3 : ‖(t / q : ℂ)‖ ≤ 1 / q := by
      rw [← Complex.ofReal_div, Complex.norm_real, Real.norm_of_nonneg (div_nonneg ht.1 hq.le)]
      gcongr
      exact ht.2
    rw [h1]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul]
    calc ‖b‖ * ‖h'‖ + ‖(t / q : ℂ)‖ * ‖n‖ * ‖φ‖
        ≤ 2 * q ^ 2 / ρ * (24 * M / q) + 1 / q * (8 * q ^ 2 / ρ ^ 2) * (17 * ρ * M) := by gcongr
      _ = 184 / ρ * q * M := by
        field_simp
        ring

/-- The correction term at both ends of the band. -/
private theorem norm_term_le {ρ r : ℝ} (hρ : 0 < ρ) (hr : r ∈ Ioo 0 (ρ ^ 2 / 16)) {m : ℂ → ℂ}
    (hm : ∀ s : ℂ, 1 / 2 ≤ ‖s - I‖ → m s = (s ^ 2 + 1)⁻¹) {a b : ℂ} (hab : a * b = -r) :
    (ρ / 2 ≤ ‖a‖ → ‖m (a / √r)‖ ≤ 2 * r / ‖a‖ ^ 2) ∧
      (ρ / 2 ≤ ‖b‖ → ‖m (a / √r) - 1‖ ≤ 2 * r / ‖b‖ ^ 2) := by
  obtain ⟨q, hq, rfl⟩ : ∃ q : ℝ, 0 < q ∧ q ^ 2 = r :=
    ⟨√r, Real.sqrt_pos.2 hr.1, Real.sq_sqrt hr.1.le⟩
  rw [Real.sqrt_sq hq.le]
  have hqρ : q ≤ ρ / 4 := by nlinarith [hr.2]
  have hs : ‖(a / q : ℂ)‖ = ‖a‖ / q := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hq.le]
  set s : ℂ := a / q
  have h1 : ‖s‖ ^ 2 - 1 ≤ ‖s ^ 2 + 1‖ ∧ 1 - ‖s‖ ^ 2 ≤ ‖s ^ 2 + 1‖ := by
    have h2 := norm_sub_norm_le (s ^ 2) (-1)
    have h3 := norm_sub_norm_le 1 (-s ^ 2)
    rw [norm_neg, norm_one, norm_pow, sub_neg_eq_add] at h2
    rw [norm_neg, norm_one, norm_pow, sub_neg_eq_add, add_comm (1 : ℂ)] at h3
    exact ⟨h2, h3⟩
  constructor
  · intro ha
    have h2 : 2 ≤ ‖s‖ := by
      rw [hs, le_div_iff₀ hq]
      linarith
    have h3 : 1 / 2 ≤ ‖s - I‖ := by
      have h4 := norm_sub_norm_le s I
      rw [norm_I] at h4
      linarith
    have h4 : ‖s‖ ^ 2 / 2 ≤ ‖s ^ 2 + 1‖ := by nlinarith [h1.1]
    rw [hm s h3, norm_inv]
    refine (inv_anti₀ (by positivity) h4).trans_eq ?_
    rw [hs]
    field_simp
  · intro hb
    have hb0 : 0 < ‖b‖ := (half_pos hρ).trans_le hb
    have h2 : ‖s‖ = q / ‖b‖ := by
      have h3 : ‖a‖ * ‖b‖ = q ^ 2 := by
        rw [← norm_mul, hab, norm_neg, norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hs, div_eq_div_iff hq.ne' hb0.ne', h3, sq]
    have h3 : ‖s‖ ≤ 1 / 2 := by
      rw [h2, div_le_iff₀ hb0]
      linarith
    have h4 : 1 / 2 ≤ ‖s - I‖ := by
      have h5 := norm_sub_norm_le I s
      rw [norm_I, norm_sub_rev] at h5
      linarith
    have h5 : 1 / 2 ≤ ‖s ^ 2 + 1‖ := by nlinarith [h1.2, norm_nonneg s]
    have h6 : m s - 1 = -(s ^ 2 / (s ^ 2 + 1)) := by
      have h7 : s ^ 2 + 1 ≠ 0 := norm_pos_iff.1 (one_half_pos.trans_le h5)
      rw [hm s h4]
      field_simp
      ring
    rw [h6, norm_neg, norm_div, norm_pow, h2, div_le_iff₀ (one_half_pos.trans_le h5), div_pow]
    calc q ^ 2 / ‖b‖ ^ 2 = 2 * q ^ 2 / ‖b‖ ^ 2 * (1 / 2) := by ring
      _ ≤ 2 * q ^ 2 / ‖b‖ ^ 2 * ‖s ^ 2 + 1‖ := by gcongr

/-- **Functions on a thin band.** -/
theorem exists_bandParts {ρ r t : ℝ} (hρ : 0 < ρ) (hr : r ∈ Ioo 0 (ρ ^ 2 / 16))
    (ht : t ∈ Icc (0 : ℝ) 1) {m φ z : ℂ → ℂ} (hm : ∀ s : ℂ, 1 / 2 ≤ ‖s - I‖ → m s = (s ^ 2 + 1)⁻¹)
    {A : Set ℂ} (hA : A = {a | 0 ≤ a.im ∧ r < ρ * ‖a‖ ∧ ‖a‖ < ρ}) (hφ : ContinuousOn φ A)
    (hφ' : ∀ a ∈ A, 0 < a.im → DifferentiableAt ℂ φ a)
    (hz : ContinuousOn (fun a => z a + t / √r * m (a / √r) * φ a) A)
    (hz' : ∀ a ∈ A, 0 < a.im → DifferentiableAt ℂ (fun a => z a + t / √r * m (a / √r) * φ a) a)
    (hreal : ∀ a ∈ A, a.im = 0 → (φ a).im = 0 ∧ (z a).im = 0) :
    ∃ (x : ℝ) (f g f' g' : ℂ → ℂ),
      (∀ h ∈ ({f, g, f', g'} : Set (ℂ → ℂ)), DifferentiableOn ℂ h (ball 0 ρ) ∧
        ∀ a ∈ ball (0 : ℂ) ρ, a.im = 0 → (h a).im = 0) ∧
      ((∀ a ∈ A, 3 / 4 * ρ ≤ ‖a‖ → φ a = 0 ∧ z a = 0) → ∀ a ∈ A, φ a = 0 ∧ z a = 0) ∧
      ∀ M : ℝ, (∀ a ∈ A, 3 / 4 * ρ ≤ ‖a‖ → ‖φ a / a‖ ≤ M ∧ ‖z a‖ ≤ M) →
        (∀ a ∈ A, 3 / 4 * ρ ≤ ‖r / a‖ → ‖φ a / (r / a)‖ ≤ M ∧ ‖z a‖ ≤ M) → 0 ≤ M ∧
        (∀ a ∈ A, ρ / 2 ≤ ‖a‖ →
          ‖φ a / a - (x / a + f a)‖ ≤ 184 / ρ * √r * M ∧ ‖z a - g a‖ ≤ 184 / ρ * √r * M) ∧
        (∀ a ∈ A, ∀ b, a * b = -r → ρ / 2 ≤ ‖b‖ →
          ‖φ a / b - (x / b + f' b)‖ ≤ 184 / ρ * √r * M ∧ ‖z a - g' b‖ ≤ 184 / ρ * √r * M) ∧
        (g 0).re - (g' 0).re = t / √r * x ∧ |x| ≤ ρ * M ∧
        ∀ a ∈ A, ‖φ a - x‖ ≤ 8 * (‖a‖ + r / ‖a‖) * M := by
  have hr0 := hr.1
  let U : Set ℂ := {a | r < ρ * ‖a‖ ∧ ‖a‖ < ρ}
  have hU : IsOpen U := (isOpen_lt continuous_const (continuous_const.mul continuous_norm)).inter
    (isOpen_lt continuous_norm continuous_const)
  have hUs (a : ℂ) (ha : a ∈ U) : conj a ∈ U := by
    simpa [U] using ha
  have hAU : U ∩ {a | 0 ≤ a.im} = A := by
    rw [hA]
    ext a
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  have hmem {a : ℂ} (ha : a ∈ U) (ha' : 0 ≤ a.im) : a ∈ A := hAU ▸ ⟨ha, ha'⟩
  let ζ (a : ℂ) : ℂ := z a + t / √r * m (a / √r) * φ a
  have hζr (a : ℂ) (ha : a ∈ U) (ha' : a.im = 0) : (ζ a).im = 0 := by
    obtain ⟨h1, h2⟩ := hreal a (hmem ha ha'.ge) ha'
    have h3 {c : ℂ} (h : c.im = 0) : (c.re : ℂ) = c := Complex.ext rfl h.symm
    have h4 : m (a / √r) = (((a.re / √r) ^ 2 + 1)⁻¹ : ℝ) := by
      rw [← h3 ha', hm]
      · push_cast
        simp
      · refine le_trans ?_ (abs_im_le_norm _)
        rw [← ofReal_div, sub_im, ofReal_im, I_im]
        norm_num
    change (z a + t / √r * m (a / √r) * φ a).im = 0
    rw [h4, ← h3 h1, ← h3 h2]
    simp only [← ofReal_div, ← ofReal_mul, ← ofReal_add, ofReal_im]
  obtain ⟨Φ, hΦ, hΦφ, hΦc⟩ := RealLineReflection.exists_symmetric_extension hU hUs
    (hAU.symm ▸ hφ) (fun a ha ha' => hφ' a (hmem ha ha'.le) ha')
    fun a ha ha' => (hreal a (hmem ha ha'.ge) ha').1
  obtain ⟨Z, hZ, hZz, hZc⟩ := RealLineReflection.exists_symmetric_extension (f := ζ) hU hUs
    (hAU.symm ▸ hz) (fun a ha ha' => hz' a (hmem ha ha'.le) ha') hζr
  rw [hAU] at hΦφ hZz
  obtain ⟨x, f, f', hf, hΦx, hΦa, hΦb⟩ := exists_realRingParts hr0 hρ (by linarith [hr.2])
    fun a ha ha' => ⟨hΦ.differentiableAt (hU.mem_nhds ⟨ha, ha'⟩), hΦc a ⟨ha, ha'⟩⟩
  obtain ⟨y, h, h', hh, hZy, hZa, hZb⟩ := exists_realRingParts hr0 hρ (by linarith [hr.2])
    fun a ha ha' => ⟨hZ.differentiableAt (hU.mem_nhds ⟨ha, ha'⟩), hZc a ⟨ha, ha'⟩⟩
  -- the two functions on the half ring
  have hrep {a : ℂ} (ha : a ∈ U) : ∃ a' ∈ A, ‖a'‖ = ‖a‖ ∧ ‖Φ a‖ = ‖φ a'‖ ∧ ‖Z a‖ = ‖ζ a'‖ := by
    rcases le_total 0 a.im with h | h
    · exact ⟨a, hmem ha h, rfl, congrArg _ (hΦφ (hmem ha h)), congrArg _ (hZz (hmem ha h))⟩
    · have h1 : conj a ∈ A := hmem (hUs a ha) (by simpa using h)
      refine ⟨conj a, h1, norm_conj a, ?_, ?_⟩
      · rw [← hΦφ h1, hΦc a ha, norm_conj]
      · rw [← hZz h1, hZc a ha, norm_conj]
  refine ⟨x, f, fun a => y + a * h a, f', fun b => y + b * h' b - t / √r * (x + b * f' b), ?_,
    fun h0 => ?_, fun M hMa hMb => ?_⟩
  · have h1 {p : ℂ → ℂ} {c : ℝ} (hp : DifferentiableOn ℂ p (ball 0 ρ) ∧ ∀ a : ℂ, a.im = 0 →
        (p a).im = 0) : DifferentiableOn ℂ (fun a => c + a * p a) (ball 0 ρ) ∧
          ∀ a ∈ ball (0 : ℂ) ρ, a.im = 0 → (c + a * p a).im = 0 :=
      ⟨(differentiableOn_const _).add (differentiableOn_id.mul hp.1), fun a _ ha => by
        simp [ha, hp.2 a ha]⟩
    have hf1 := hf f (by simp)
    have hf2 := hf f' (by simp)
    have hh1 := h1 (c := y) (hh h (by simp))
    have hh2 := h1 (c := y) (hh h' (by simp))
    have hh3 := h1 (c := x) hf2
    rintro _ (rfl | rfl | rfl | rfl)
    · exact ⟨hf1.1, fun a _ => hf1.2 a⟩
    · exact hh1
    · exact ⟨hf2.1, fun a _ => hf2.2 a⟩
    · refine ⟨hh2.1.sub (hh3.1.const_mul _), fun b hb hb' => ?_⟩
      have h2 := hh3.2 b hb hb'
      rw [sub_im, hh2.2 b hb hb', ← ofReal_div, im_ofReal_mul, h2, mul_zero, sub_zero]
  · have h1 {a : ℂ} (ha : ‖a‖ ∈ Ioo (r / ρ) ρ) : a ∈ U := ⟨(div_lt_iff₀' hρ).1 ha.1, ha.2⟩
    have h2 {a : ℂ} (ha : ‖a‖ ∈ Ioo (3 / 4 * ρ) ρ) : Φ a = 0 ∧ Z a = 0 := by
      obtain ⟨a', ha', h3, h4, h5⟩ := hrep (a := a) ⟨by nlinarith [ha.1, hr.2], ha.2⟩
      obtain ⟨h6, h7⟩ := h0 a' ha' (h3.symm ▸ ha.1.le)
      have h8 : ζ a' = 0 := by simp [ζ, h6, h7]
      rw [h6, norm_zero, norm_eq_zero] at h4
      rw [h8, norm_zero, norm_eq_zero] at h5
      exact ⟨h4, h5⟩
    intro a ha
    have h3 : ‖a‖ ∈ Ioo (r / ρ) ρ := by
      rw [hA] at ha
      exact ⟨(div_lt_iff₀' hρ).2 ha.2.1, ha.2.2⟩
    have h4 : φ a = 0 := (hΦφ ha).symm.trans (eq_zero_of_ring (div_pos hr0 hρ).le (by linarith)
      (fun a ha => hΦ.differentiableAt (hU.mem_nhds (h1 ha))) (fun a ha => (h2 ha).1) h3)
    have h5 : ζ a = 0 := (hZz ha).symm.trans (eq_zero_of_ring (div_pos hr0 hρ).le (by linarith)
      (fun a ha => hZ.differentiableAt (hU.mem_nhds (h1 ha))) (fun a ha => (h2 ha).2) h3)
    simpa [ζ, h4] using h5
  -- the estimates
  set q : ℝ := √r
  have hq : 0 < q := Real.sqrt_pos.2 hr0
  have hq2 : q ^ 2 = r := Real.sq_sqrt hr0.le
  have hqρ : q ≤ ρ / 4 := by nlinarith [hr.2]
  have htq : ‖(t / q : ℂ)‖ ≤ 1 / q := by
    rw [← ofReal_div, norm_real, Real.norm_of_nonneg (div_nonneg ht.1 hq.le)]
    gcongr
    exact ht.2
  have hmate {a : ℂ} (ha : a ∈ A) : ∃ b : ℂ, a * b = -r := by
    have h1 : a ≠ 0 := fun h => by
      rw [hA, h] at ha
      simpa using hr0.trans ha.2.1
    exact ⟨-r / a, mul_div_cancel₀ _ h1⟩
  have hnorm {a b : ℂ} (hab : a * b = -r) : ‖a‖ * ‖b‖ = r := by
    rw [← norm_mul, hab, norm_neg, norm_real, Real.norm_of_nonneg hr0.le]
  have hM : 0 ≤ M := by
    have h1 : ‖((7 / 8 * ρ : ℝ) : ℂ)‖ = 7 / 8 * ρ := by
      rw [norm_real, Real.norm_of_nonneg (by positivity)]
    refine (norm_nonneg _).trans (hMa (7 / 8 * ρ : ℝ) ?_ (h1.symm ▸ by linarith)).2
    rw [hA, mem_ofPred_eq, h1, ofReal_im]
    exact ⟨le_rfl, by nlinarith [hr.2], by linarith⟩
  have hφa {a : ℂ} (ha : a ∈ A) (h : 3 / 4 * ρ ≤ ‖a‖) : ‖φ a‖ ≤ M * ‖a‖ ∧ ‖z a‖ ≤ M := by
    have h1 := hMa a ha h
    rwa [norm_div, div_le_iff₀ (by linarith)] at h1
  have hφb {a b : ℂ} (ha : a ∈ A) (hab : a * b = -r) (h : 3 / 4 * ρ ≤ ‖b‖) :
      ‖φ a‖ ≤ M * ‖b‖ ∧ ‖z a‖ ≤ M := by
    have h1 : ‖(r / a : ℂ)‖ = ‖b‖ := by
      have h2 := hnorm hab
      have h3 : ‖a‖ ≠ 0 := fun h => by simp [h, hr0.ne] at h2
      rw [norm_div, norm_real, Real.norm_of_nonneg hr0.le, ← h2, mul_div_cancel_left₀ _ h3]
    have h2 := hMb a ha (h1.symm ▸ h)
    rwa [norm_div, h1, div_le_iff₀ (by linarith)] at h2
  have hend1 {a : ℂ} (ha : ‖a‖ = 7 / 8 * ρ) : ∃ a' ∈ A, ∃ b', a' * b' = -r ∧ ‖a'‖ = 7 / 8 * ρ ∧
      ‖Φ a‖ = ‖φ a'‖ ∧ ‖Z a‖ = ‖ζ a'‖ := by
    obtain ⟨a', ha', h1, h2⟩ := hrep (a := a)
      ⟨by nlinarith [hr.2], by linarith⟩
    obtain ⟨b, hb⟩ := hmate ha'
    exact ⟨a', ha', b, hb, h1.trans ha, h2⟩
  have hend2 {a : ℂ} (ha : ρ * ‖a‖ = 8 / 7 * r) : ∃ a' ∈ A, ∃ b', a' * b' = -r ∧
      ‖b'‖ = 7 / 8 * ρ ∧ ‖Φ a‖ = ‖φ a'‖ ∧ ‖Z a‖ = ‖ζ a'‖ := by
    obtain ⟨a', ha', h1, h2⟩ := hrep (a := a) ⟨by linarith, by nlinarith [hr.2]⟩
    obtain ⟨b, hb⟩ := hmate ha'
    refine ⟨a', ha', b, hb, ?_, h2⟩
    have h3 := hnorm hb
    rw [h1] at h3
    have h4 : ‖a‖ ≠ 0 := fun h => by simp [h, hr0.ne] at h3
    refine mul_left_cancel₀ h4 ?_
    linarith
  have h8M : 8 * (ρ * M) / ρ = 8 * M := by
    field_simp
  obtain ⟨hx, hf1⟩ := hΦa (ρ * M) fun a ha => by
    obtain ⟨a', ha', b, hb, h1, h2, -⟩ := hend1 ha
    rw [h2]
    nlinarith [(hφa ha' (by linarith)).1]
  obtain ⟨-, hf2⟩ := hΦb (ρ * M) fun a ha => by
    obtain ⟨a', ha', b, hb, h1, h2, -⟩ := hend2 ha
    rw [h2]
    nlinarith [(hφb ha' hb (by linarith)).1]
  obtain ⟨-, hh1⟩ := hZa (2 * M) fun a ha => by
    obtain ⟨a', ha', b, hb, h1, -, h2⟩ := hend1 ha
    obtain ⟨h3, h4⟩ := hφa ha' (by linarith)
    have h5 := (norm_term_le hρ hr hm hb).1 (by linarith)
    rw [h2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h6 : q / ρ ≤ 1 / 4 := by
      rw [div_le_iff₀ hρ]
      linarith
    calc ‖z a'‖ + ‖(t / q : ℂ)‖ * ‖m (a' / q)‖ * ‖φ a'‖
        ≤ M + 1 / q * (2 * r / ‖a'‖ ^ 2) * (M * ‖a'‖) := by gcongr
      _ = M + 16 / 7 * (q / ρ) * M := by
        rw [h1, ← hq2]
        field_simp
        ring
      _ ≤ 2 * M := by nlinarith
  obtain ⟨-, hh2⟩ := hZb (3 * ρ * M / q) fun a ha => by
    obtain ⟨a', ha', b, hb, h1, -, h2⟩ := hend2 ha
    obtain ⟨h3, h4⟩ := hφb ha' hb (by linarith)
    have h5 := (norm_term_le hρ hr hm hb).2 (by linarith)
    have h6 : 2 * r / ‖b‖ ^ 2 ≤ 1 := by
      rw [h1, div_le_one (by positivity)]
      nlinarith [hr.2]
    have h7 : ‖m (a' / q)‖ ≤ 2 := by
      have h8 := norm_sub_norm_le (m (a' / q)) 1
      rw [norm_one] at h8
      linarith
    have h8 : M ≤ ρ * M / q := by
      rw [le_div_iff₀ hq]
      nlinarith
    rw [h2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    calc ‖z a'‖ + ‖(t / q : ℂ)‖ * ‖m (a' / q)‖ * ‖φ a'‖
        ≤ ρ * M / q + 1 / q * 2 * (M * ‖b‖) := by
          have h9 := h4.trans h8
          gcongr
      _ = 11 / 4 * (ρ * M / q) := by
        rw [h1]
        ring
      _ ≤ 3 * ρ * M / q := by
        have h9 : 3 * ρ * M / q = 3 * (ρ * M / q) := by ring
        rw [h9]
        linarith [hM.trans h8]
  have h24 : 8 * (3 * ρ * M / q) / ρ = 24 * M / q := by
    field_simp
    ring
  rw [h8M] at hf1 hf2
  rw [h24] at hh2
  have hφx {a b : ℂ} (ha : a ∈ A) (hab : a * b = -r) : φ a = x + a * f a + b * f' b := by
    rw [← hΦφ ha]
    rw [hA] at ha
    exact hΦx a b ha.2.1 ha.2.2 hab
  have hφ8 {a b : ℂ} (ha : a ∈ A) (hab : a * b = -r) : ‖φ a - x‖ ≤ 8 * (‖a‖ + ‖b‖) * M := by
    have h1 {c : ℂ} (h2 : 3 / 4 * ρ ≤ ‖c‖) (h3 : ‖φ a‖ ≤ M * ‖c‖) :
        ‖φ a - x‖ ≤ 8 * ‖c‖ * M := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_real, Real.norm_eq_abs]
      nlinarith
    rcases le_total (3 / 4 * ρ) ‖a‖ with h2 | h2
    · exact (h1 h2 (hφa ha h2).1).trans (by nlinarith [norm_nonneg b])
    rcases le_total (3 / 4 * ρ) ‖b‖ with h3 | h3
    · exact (h1 h3 (hφb ha hab h3).1).trans (by nlinarith [norm_nonneg a])
    have h4 : φ a - x = a * f a + b * f' b := by
      rw [hφx ha hab]
      ring
    rw [h4]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    calc ‖a‖ * ‖f a‖ + ‖b‖ * ‖f' b‖ ≤ ‖a‖ * (8 * M) + ‖b‖ * (8 * M) := by
          have h5 := hf1 a h2
          have h6 := hf2 b h3
          gcongr
      _ = 8 * (‖a‖ + ‖b‖) * M := by ring
  have hφ17 {a b : ℂ} (ha : a ∈ A) (hab : a * b = -r) : ‖φ a‖ ≤ 17 * ρ * M := by
    have h1 := hφ8 ha hab
    have h2 := norm_sub_norm_le (φ a) x
    rw [norm_real, Real.norm_eq_abs] at h2
    have h3 : ‖a‖ < ρ ∧ ‖b‖ < ρ := by
      rw [hA] at ha
      have h4 := hnorm hab
      exact ⟨ha.2.2, lt_of_mul_lt_mul_right (by linarith [ha.2.1]) (norm_nonneg a)⟩
    nlinarith
  have hsmall {a b : ℂ} (hab : a * b = -r) (ha : ρ / 2 ≤ ‖a‖) : ‖b‖ ≤ 3 / 4 * ρ := by
    have h1 := hnorm hab
    by_contra! h2
    nlinarith [hr.2]
  have hzx {a b : ℂ} (ha : a ∈ A) (hab : a * b = -r) :
      z a = y + a * h a + b * h' b - t / q * m (a / q) * φ a := by
    have h1 : Z a = y + a * h a + b * h' b := by
      rw [hA] at ha
      exact hZy a b ha.2.1 ha.2.2 hab
    rw [← h1, hZz ha]
    exact (add_sub_cancel_right _ _).symm
  refine ⟨hM, fun a ha ha' => ?_, fun a ha b hab hb => ?_, ?_, hx, fun a ha => ?_⟩
  · obtain ⟨b, hab⟩ := hmate ha
    exact norm_sub_le_of_end hρ hr hM ht (hnorm hab) ha' (hφx ha hab) (hzx ha hab)
      (hf2 b (hsmall hab ha')) (hh2 b (hsmall hab ha')) ((norm_term_le hρ hr hm hab).1 ha')
      (hφ17 ha hab)
  · have hba : b * a = -r := mul_comm a b ▸ hab
    have h1 := hsmall hba hb
    refine norm_sub_le_of_end hρ hr hM ht (hnorm hba) hb (f := f' b) (f' := f a)
      (h' := h a - t / q * f a) (n := m (a / q) - 1) ?_ ?_ (hf1 a h1) ?_
      ((norm_term_le hρ hr hm hab).2 hb) (hφ17 ha hab)
    · rw [hφx ha hab]
      ring
    · have h2 := hφx ha hab
      rw [hzx ha hab]
      linear_combination (-t / q : ℂ) * h2
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      calc ‖h a‖ + ‖(t / q : ℂ)‖ * ‖f a‖ ≤ 4 * M / q + 1 / q * (8 * M) := by
            have h2 : ‖h a‖ ≤ 4 * M / q := (hh1 a h1).trans (by
              rw [div_le_div_iff₀ hρ hq]
              nlinarith)
            have h3 := hf1 a h1
            gcongr
        _ = 12 * M / q := by ring
        _ ≤ 24 * M / q := by
          gcongr
          norm_num
  · simp
  · obtain ⟨b, hab⟩ := hmate ha
    have h1 := hnorm hab
    have h2 : ‖a‖ ≠ 0 := fun h => by simp [h, hr0.ne] at h1
    rw [← h1, mul_div_cancel_left₀ _ h2]
    exact hφ8 ha hab

end BareCurves
