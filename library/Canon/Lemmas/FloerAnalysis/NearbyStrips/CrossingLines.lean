/-
Holomorphic functions that are nearly real on two vertical lines, up to different turns.
-/
import Canon.Lemmas.FloerAnalysis.NearbyStrips.RealEnd

/-!
# Two lines with different directions

A holomorphic function on a strip has nearly real values on one edge, and on the other edge it is
nearly real after a turn. Then its mean square is controlled by the imaginary parts on the edges,
up to terms that are small if the cut-off is slow.

## Main results

* `FloerAnalysis.NearbyStrips.abs_sin_mul_le`: one function.
* `FloerAnalysis.NearbyStrips.exists_integral_norm_sq_le`: functions with several components.
-/

open Complex MeasureTheory Set Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace FloerAnalysis.NearbyStrips

/-- Two numbers that differ by a turn are small if their difference is. -/
private theorem abs_sin_mul_add_le (θ A B : ℝ) :
    |Real.sin θ| * (A + B) ≤ ‖exp (2 * θ * I) * B - A‖ := by
  have h1 : exp (2 * θ * I) = Real.cos (2 * θ) + Real.sin (2 * θ) * I := by
    rw [← ofReal_ofNat, ← ofReal_mul, exp_mul_I, ofReal_cos, ofReal_sin]
  have h2 : exp (2 * θ * I) * B - A = ((2 * Real.cos θ ^ 2 - 1) * B - A : ℝ) +
      (2 * Real.sin θ * Real.cos θ * B : ℝ) * I := by
    rw [h1, Real.cos_two_mul, Real.sin_two_mul]
    push_cast
    ring
  refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
  rw [mul_pow, sq_abs, h2, Complex.sq_norm, normSq_add_mul_I]
  have h3 : ((2 * Real.cos θ ^ 2 - 1) * B - A) ^ 2 + (2 * Real.sin θ * Real.cos θ * B) ^ 2 =
      Real.sin θ ^ 2 * (A + B) ^ 2 + (Real.cos θ * (A - B)) ^ 2 := by
    linear_combination (4 * Real.cos θ ^ 2 * B ^ 2 - (A + B) ^ 2) * Real.sin_sq_add_cos_sq θ
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq h3.symm

/-- After a cut-off a continuous function is integrable over a vertical line. -/
theorem integrable_sq_smul_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {χ : ℝ → ℝ}
    (hχ : Continuous χ) (hχc : HasCompactSupport χ) {f : ℂ → E} {x : ℝ}
    (hf : ∀ t ∈ tsupport χ, ContinuousAt f ⟨x, t⟩) : Integrable fun t => χ t ^ 2 • f ⟨x, t⟩ :=
  integrable_sq_smul hχ hχc fun t ht => ContinuousAt.comp (f := fun t : ℝ => (⟨x, t⟩ : ℂ)) (hf t ht)
    (continuous_line x).continuousAt

/-- On two lines on which a holomorphic function is nearly real, up to different turns, its mean
squares are controlled by the imaginary parts. -/
theorem abs_sin_mul_le {h : ℂ → ℂ} {χ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ)
    (hh : ∀ z : ℂ, z.re ∈ Icc a b → z.im ∈ tsupport χ → AnalyticAt ℂ h z) (θ : ℝ) :
    |Real.sin θ| * ((∫ t, χ t ^ 2 * ‖h ⟨a, t⟩‖ ^ 2) + ∫ t, χ t ^ 2 * ‖h ⟨b, t⟩‖ ^ 2) ≤
      2 * ((∫ t, χ t ^ 2 * (|(h ⟨a, t⟩).im| * ‖h ⟨a, t⟩‖)) +
        (∫ t, χ t ^ 2 * (|(exp (-θ * I) * h ⟨b, t⟩).im| * ‖h ⟨b, t⟩‖)) +
          ∫ s in a..b, ∫ t, |χ t * deriv χ t| * ‖h ⟨s, t⟩‖ ^ 2) := by
  -- the square of a nearly real number
  have h1 {x : ℝ} (hx : x ∈ Icc a b) {c : ℂ} (hc : ‖c‖ = 1) :
      ‖((∫ t, χ t ^ 2 * ‖h ⟨x, t⟩‖ ^ 2 : ℝ) : ℂ) - c ^ 2 * ∫ t, (χ t : ℂ) ^ 2 * h ⟨x, t⟩ ^ 2‖ ≤
        2 * ∫ t, χ t ^ 2 * (|(c * h ⟨x, t⟩).im| * ‖h ⟨x, t⟩‖) := by
    have h2 (t) (ht : t ∈ tsupport χ) : ContinuousAt h ⟨x, t⟩ := (hh ⟨x, t⟩ hx ht).continuousAt
    have h3 := integrable_sq_smul_line hχ.continuous hχc (f := fun z => ((‖h z‖ ^ 2 : ℝ) : ℂ))
      fun t ht => continuous_ofReal.continuousAt.comp ((h2 t ht).norm.pow 2)
    have h4 := integrable_sq_smul_line hχ.continuous hχc (f := fun z => c ^ 2 * h z ^ 2)
      fun t ht => continuousAt_const.mul ((h2 t ht).pow 2)
    have h5 : ((∫ t, χ t ^ 2 * ‖h ⟨x, t⟩‖ ^ 2 : ℝ) : ℂ) -
        c ^ 2 * ∫ t, (χ t : ℂ) ^ 2 * h ⟨x, t⟩ ^ 2 =
          ∫ t, (χ t ^ 2 • ((‖h ⟨x, t⟩‖ ^ 2 : ℝ) : ℂ) - χ t ^ 2 • (c ^ 2 * h ⟨x, t⟩ ^ 2)) := by
      rw [integral_sub h3 h4, ← integral_const_mul]
      refine congrArg₂ (· - ·) (integral_ofReal.symm.trans (integral_congr_ae (.of_forall fun t =>
        ?_))) (integral_congr_ae (.of_forall fun t => ?_))
      · simp
      · simp
        ring
    rw [h5, ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun t => ?_))
    have h6 : ((‖h ⟨x, t⟩‖ ^ 2 : ℝ) : ℂ) - c ^ 2 * h ⟨x, t⟩ ^ 2 =
        -(c * h ⟨x, t⟩ * (c * h ⟨x, t⟩ - conj (c * h ⟨x, t⟩))) := by
      rw [mul_sub, Complex.mul_conj', norm_mul, hc, one_mul]
      push_cast
      ring
    simp only [← smul_sub, h6, sub_conj, norm_smul, norm_neg, norm_mul, hc, norm_I, norm_real]
    simp
    ring
  have h2 : ‖exp (-θ * I)‖ = 1 := by
    rw [← ofReal_neg, norm_exp_ofReal_mul_I]
  have h3 := h1 (left_mem_Icc.2 hab) norm_one
  have h4 := h1 (right_mem_Icc.2 hab) h2
  have h5 := norm_integral_sq_sub_le hab hχ hχc hh
  refine (abs_sin_mul_add_le θ _ _).trans ?_
  simp only [one_pow, one_mul] at h3
  have h6 : exp (2 * θ * I) * exp (-θ * I) ^ 2 = 1 := by
    rw [← exp_nat_mul, ← exp_add, ← exp_zero]
    congr 1
    push_cast
    ring
  have h7 : ‖exp (2 * θ * I)‖ = 1 := by
    rw [← ofReal_ofNat, ← ofReal_mul, norm_exp_ofReal_mul_I]
  have h8 (A B Ja Jb : ℂ) : exp (2 * θ * I) * B - A =
      exp (2 * θ * I) * (B - exp (-θ * I) ^ 2 * Jb) + (Jb - Ja) - (A - Ja) := by
    linear_combination Jb * h6
  rw [h8 _ _ (∫ t, (χ t : ℂ) ^ 2 * h ⟨a, t⟩ ^ 2) (∫ t, (χ t : ℂ) ^ 2 * h ⟨b, t⟩ ^ 2)]
  refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  rw [norm_mul, h7, one_mul]
  linarith

/-- Integrals over a vertical line with a cut-off are monotone. -/
theorem integral_sq_mul_mono {χ : ℝ → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    {f f' : ℂ → ℝ} {x : ℝ} (hf : ∀ t ∈ tsupport χ, ContinuousAt f ⟨x, t⟩)
    (hf' : ∀ t ∈ tsupport χ, ContinuousAt f' ⟨x, t⟩)
    (h : ∀ t ∈ tsupport χ, f ⟨x, t⟩ ≤ f' ⟨x, t⟩) :
    ∫ t, χ t ^ 2 * f ⟨x, t⟩ ≤ ∫ t, χ t ^ 2 * f' ⟨x, t⟩ := by
  refine integral_mono (integrable_sq_smul_line hχ hχc hf) (integrable_sq_smul_line hχ hχc hf')
    fun t => ?_
  by_cases ht : t ∈ tsupport χ
  · exact mul_le_mul_of_nonneg_left (h t ht) (sq_nonneg _)
  · simp [image_eq_zero_of_notMem_tsupport ht]

/-- The slopes of a cut-off are continuous, and zero off its support. -/
theorem continuous_slopes {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    Continuous (fun t => |χ t * deriv χ t|) ∧
    Continuous (fun t => |deriv (deriv fun t => χ t ^ 2) t|) ∧
    tsupport (fun t => |χ t * deriv χ t| + |deriv (deriv fun t => χ t ^ 2) t|) ⊆ tsupport χ := by
  refine ⟨(hχ.continuous.mul (hχ.continuous_deriv (by simp))).abs,
    ((contDiff_infty_iff_deriv.1 (hχ.pow 2)).2.continuous_deriv (by simp)).abs,
      closure_minimal (fun t ht => ?_) (isClosed_tsupport χ)⟩
  by_contra h
  have h3 : (fun t => χ t ^ 2) =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h] with q hq
    simp [hq]
  exact ht (by simp [image_eq_zero_of_notMem_tsupport h, h3.deriv.deriv_eq])

/-- **Two lines with different directions**: on them the components of a holomorphic function are
nearly real, up to different turns. Then the mean square of the function is controlled by the
imaginary parts, and by the slopes of the cut-off. -/
theorem exists_integral_norm_sq_le {g : ℕ} {θ : Fin g → ℝ} (hθ : ∀ k, Real.sin (θ k) ≠ 0) :
    ∃ C ≥ 0, ∃ δ > 0, ∀ (a b : ℝ) (χ : ℝ → ℝ) (h : ℂ → Fin g → ℂ) (e : ℂ → ℝ), a ≤ b → b - a ≤ 1 →
      ContDiff ℝ ∞ χ → HasCompactSupport χ → (∀ z : ℂ, z.re ∈ Icc a b → z.im ∈ tsupport χ →
        ContinuousAt e z ∧ ∀ k, AnalyticAt ℂ (h · k) z) →
      (∀ t ∈ tsupport χ, ∀ k, |(h ⟨a, t⟩ k).im| ≤ e ⟨a, t⟩ + δ * ‖h ⟨a, t⟩‖ ∧
        |(exp (-θ k * I) * h ⟨b, t⟩ k).im| ≤ e ⟨b, t⟩ + δ * ‖h ⟨b, t⟩‖) → ∀ s ∈ Icc a b,
      ∫ t, χ t ^ 2 * ‖h ⟨s, t⟩‖ ^ 2 ≤ C * ((∫ t, χ t ^ 2 * e ⟨a, t⟩ ^ 2) +
        (∫ t, χ t ^ 2 * e ⟨b, t⟩ ^ 2) + ∫ s in a..b, ∫ t,
          (|χ t * deriv χ t| + |deriv (deriv fun t => χ t ^ 2) t|) * ‖h ⟨s, t⟩‖ ^ 2) := by
  obtain ⟨c, hc, hcθ⟩ : ∃ c > 0, ∀ k, c ≤ |Real.sin (θ k)| := by
    rcases isEmpty_or_nonempty (Fin g) with h | h
    · exact ⟨1, one_pos, fun k => h.elim k⟩
    · obtain ⟨k, hk⟩ := Finite.exists_min fun k => |Real.sin (θ k)|
      exact ⟨_, abs_pos.2 (hθ k), hk⟩
  have hδ : 0 < c / (8 * (g + 1)) := by positivity
  set δ := c / (8 * (g + 1)) with hδ'
  refine ⟨g * (4 * g / c * (1 / (4 * δ) + 1) + 1), by positivity, δ, hδ,
    fun a b χ h e hab hab1 hχ hχc hh he s hs => ?_⟩
  set M : ℝ → ℝ := fun s => ∫ t, χ t ^ 2 * ‖h ⟨s, t⟩‖ ^ 2 with hM
  set m : Fin g → ℝ → ℝ := fun k s => ∫ t, χ t ^ 2 * ‖h ⟨s, t⟩ k‖ ^ 2 with hm
  set R : ℝ := ∫ s in a..b, ∫ t,
    (|χ t * deriv χ t| + |deriv (deriv fun t => χ t ^ 2) t|) * ‖h ⟨s, t⟩‖ ^ 2
  have hcont {x : ℝ} (hx : x ∈ Icc a b) (t : ℝ) (ht : t ∈ tsupport χ) : ContinuousAt h ⟨x, t⟩ :=
    continuousAt_pi.2 fun k => ((hh ⟨x, t⟩ hx ht).2 k).continuousAt
  have h1 (k) {x : ℝ} (hx : x ∈ Icc a b) : m k x ≤ M x :=
    integral_sq_mul_mono hχ.continuous hχc (f := fun z => ‖h z k‖ ^ 2) (f' := fun z => ‖h z‖ ^ 2)
      (fun t ht => (continuousAt_pi.1 (hcont hx t ht) k).norm.pow 2)
      (fun t ht => (hcont hx t ht).norm.pow 2) fun t ht =>
        pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ k) 2
  have hsum (v : Fin g → ℂ) : ‖v‖ ^ 2 ≤ ∑ k, ‖v k‖ ^ 2 := by
    rw [← Real.le_sqrt (norm_nonneg _) (by positivity)]
    exact (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun k => Real.le_sqrt_of_sq_le
      (Finset.single_le_sum (f := fun k => ‖v k‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ k))
  have h2 {x : ℝ} (hx : x ∈ Icc a b) : M x ≤ ∑ k, m k x := by
    have h3 (k) (t) (ht : t ∈ tsupport χ) : ContinuousAt (fun z => ‖h z k‖ ^ 2) ⟨x, t⟩ :=
      (continuousAt_pi.1 (hcont hx t ht) k).norm.pow 2
    refine (integral_sq_mul_mono hχ.continuous hχc (f := fun z => ‖h z‖ ^ 2)
      (f' := fun z => ∑ k, ‖h z k‖ ^ 2) (fun t ht => (hcont hx t ht).norm.pow 2)
      (fun t ht => tendsto_finsetSum _ fun k _ => h3 k t ht) fun t ht => hsum _).trans_eq
        ((integral_congr_ae (.of_forall fun t => Finset.mul_sum _ _ _)).trans
          (integral_finsetSum _ fun k _ => integrable_sq_smul_line hχ.continuous hχc (h3 k)))
  -- the double integrals
  obtain ⟨hχ1, hχ2, hχ0⟩ := continuous_slopes hχ
  have hR (k) {w : ℝ → ℝ} (hw : Continuous w) (hw0 : ∀ t, 0 ≤ w t)
      (hwle : ∀ t, w t ≤ |χ t * deriv χ t| + |deriv (deriv fun t => χ t ^ 2) t|) :
      ∫ s in a..b, ∫ t, w t * ‖h ⟨s, t⟩ k‖ ^ 2 ≤ R := by
    have h3 : tsupport w ⊆ tsupport χ := (closure_mono (s := Function.support w) fun t ht h =>
      ht (le_antisymm ((hwle t).trans_eq h) (hw0 t))).trans hχ0
    have h4 {w : ℝ → ℝ} (hw : tsupport w ⊆ tsupport χ) (t) (ht : t ∉ tsupport χ) : w t = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => ht (hw h)
    exact integral_integral_line_mono hab hχc.isCompact (f := fun z => w z.im * ‖h z k‖ ^ 2)
      (g := fun z => (|χ z.im * deriv χ z.im| + |deriv (deriv fun t => χ t ^ 2) z.im|) * ‖h z‖ ^ 2)
      (fun x hx t => continuousAt_smul_im hw fun ht =>
        (continuousAt_pi.1 (hcont hx t (h3 ht)) k).norm.pow 2)
      (fun x hx t => continuousAt_smul_im (hχ1.add hχ2) fun ht => (hcont hx t (hχ0 ht)).norm.pow 2)
      (fun z hz => by rw [h4 h3 _ hz, zero_mul])
      (fun z hz => mul_eq_zero_of_left (h4 hχ0 _ hz) _)
      fun x hx t => mul_le_mul (hwle t) (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ k) 2)
        (sq_nonneg _) (by positivity)
  have hM0 (x : ℝ) : 0 ≤ M x := integral_nonneg fun t => by positivity
  have hR0 : 0 ≤ R := intervalIntegral.integral_nonneg hab fun s _ =>
    integral_nonneg fun t => by positivity
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab
  have hline (k) : m k s ≤ M a + M b + R := by
    have h3 := integral_norm_sq_le hχ hχc (h := (h · k)) (fun z hz ht => (hh z hz ht).2 k) hs
    have h4 := hR k hχ2 (fun t => abs_nonneg _) fun t => le_add_of_nonneg_left (abs_nonneg _)
    have h5 : 0 ≤ ∫ s in a..b, ∫ t, |deriv (deriv fun t => χ t ^ 2) t| * ‖h ⟨s, t⟩ k‖ ^ 2 :=
      intervalIntegral.integral_nonneg hab fun s _ => integral_nonneg fun t => by positivity
    have h6 : max (m k a) (m k b) ≤ M a + M b :=
      max_le ((h1 k ha).trans (le_add_of_nonneg_right (hM0 b)))
        ((h1 k hb).trans (le_add_of_nonneg_left (hM0 a)))
    exact h3.trans (add_le_add h6 ((mul_le_of_le_one_left h5 hab1).trans h4))
  have hside (k) {x : ℝ} (hx : x ∈ Icc a b) {c : ℂ} (hc : ∀ t ∈ tsupport χ,
      |(c * h ⟨x, t⟩ k).im| ≤ e ⟨x, t⟩ + δ * ‖h ⟨x, t⟩‖) :
      ∫ t, χ t ^ 2 * (|(c * h ⟨x, t⟩ k).im| * ‖h ⟨x, t⟩ k‖) ≤
        1 / (4 * δ) * (∫ t, χ t ^ 2 * e ⟨x, t⟩ ^ 2) + 2 * δ * M x := by
    have h3 (t) (ht : t ∈ tsupport χ) : ContinuousAt (fun z => e z ^ 2) ⟨x, t⟩ :=
      (hh ⟨x, t⟩ hx ht).1.pow 2
    have h4 (t) (ht : t ∈ tsupport χ) : ContinuousAt (fun z => ‖h z‖ ^ 2) ⟨x, t⟩ :=
      (hcont hx t ht).norm.pow 2
    have h5 : Integrable fun t => χ t ^ 2 * e ⟨x, t⟩ ^ 2 :=
      integrable_sq_smul_line hχ.continuous hχc h3
    have h6 : Integrable fun t => χ t ^ 2 * ‖h ⟨x, t⟩‖ ^ 2 :=
      integrable_sq_smul_line hχ.continuous hχc h4
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h5.const_mul _)
      (h6.const_mul _)]
    refine (integral_sq_mul_mono hχ.continuous hχc (f := fun z => |(c * h z k).im| * ‖h z k‖)
      (f' := fun z => 1 / (4 * δ) * e z ^ 2 + 2 * δ * ‖h z‖ ^ 2) (fun t ht => ?_) (fun t ht =>
        (continuousAt_const.mul (h3 t ht)).add (continuousAt_const.mul (h4 t ht)))
          fun t ht => ?_).trans_eq (integral_congr_ae (.of_forall fun t => ?_))
    · have h5 := continuousAt_pi.1 (hcont hx t ht) k
      exact (continuous_im.continuousAt.comp (continuousAt_const.mul h5)).abs.mul h5.norm
    · have h7 : |(c * h ⟨x, t⟩ k).im| * ‖h ⟨x, t⟩ k‖ ≤ (e ⟨x, t⟩ + δ * ‖h ⟨x, t⟩‖) * ‖h ⟨x, t⟩‖ :=
        mul_le_mul (hc t ht) (norm_le_pi_norm _ k) (norm_nonneg _) ((abs_nonneg _).trans (hc t ht))
      have h8 : 1 / (4 * δ) * e ⟨x, t⟩ ^ 2 + 2 * δ * ‖h ⟨x, t⟩‖ ^ 2 -
          (e ⟨x, t⟩ + δ * ‖h ⟨x, t⟩‖) * ‖h ⟨x, t⟩‖ =
            (e ⟨x, t⟩ - 2 * δ * ‖h ⟨x, t⟩‖) ^ 2 / (4 * δ) := by
        field_simp
        ring
      linarith [div_nonneg (sq_nonneg (e ⟨x, t⟩ - 2 * δ * ‖h ⟨x, t⟩‖)) (by positivity : 0 ≤ 4 * δ)]
    · simp only
      ring
  have hpair (k) : |Real.sin (θ k)| * (m k a + m k b) ≤ 2 * (1 / (4 * δ) * ((∫ t, χ t ^ 2 *
      e ⟨a, t⟩ ^ 2) + ∫ t, χ t ^ 2 * e ⟨b, t⟩ ^ 2) + 2 * δ * (M a + M b) + R) := by
    have h3 : |Real.sin (θ k)| * (m k a + m k b) ≤
        2 * ((∫ t, χ t ^ 2 * (|(h ⟨a, t⟩ k).im| * ‖h ⟨a, t⟩ k‖)) +
          (∫ t, χ t ^ 2 * (|(exp (-θ k * I) * h ⟨b, t⟩ k).im| * ‖h ⟨b, t⟩ k‖)) +
            ∫ s in a..b, ∫ t, |χ t * deriv χ t| * ‖h ⟨s, t⟩ k‖ ^ 2) :=
      abs_sin_mul_le hab hχ hχc (fun z hz ht => (hh z hz ht).2 k) (θ k)
    have h4 := hside k ha (c := 1) fun t ht => by rw [one_mul]; exact (he t ht k).1
    have h5 := hside k hb (c := exp (-θ k * I)) fun t ht => (he t ht k).2
    have h6 := hR k hχ1 (fun t => abs_nonneg _) fun t => le_add_of_nonneg_right (abs_nonneg _)
    simp only [one_mul] at h4
    linarith
  set E : ℝ := (∫ t, χ t ^ 2 * e ⟨a, t⟩ ^ 2) + ∫ t, χ t ^ 2 * e ⟨b, t⟩ ^ 2
  have hE : 0 ≤ E := add_nonneg (integral_nonneg fun t => by positivity)
    (integral_nonneg fun t => by positivity)
  have hm0 (k) (x : ℝ) : 0 ≤ m k x := integral_nonneg fun t => by positivity
  have h3 (k) : m k a + m k b ≤ 2 / c * (E / (4 * δ) + 2 * δ * (M a + M b) + R) := by
    have h4 := (mul_le_mul_of_nonneg_right (hcθ k) (add_nonneg (hm0 k a) (hm0 k b))).trans (hpair k)
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith [one_div_mul_eq_div (4 * δ) E]
  have h4 : M a + M b ≤ 4 * g / c * (E / (4 * δ) + R) := by
    have h5 := (add_le_add (h2 ha) (h2 hb)).trans_eq Finset.sum_add_distrib.symm
    have h6 := h5.trans (Finset.sum_le_card_nsmul _ _ _ fun k _ => h3 k)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h6
    have h7 : (g : ℝ) * (2 / c * (2 * δ)) ≤ 1 / 2 := by
      rw [hδ']
      field_simp
      linarith
    have h8 := mul_le_mul_of_nonneg_right h7 (add_nonneg (hM0 a) (hM0 b))
    have h9 : (g : ℝ) * (2 / c * (E / (4 * δ) + 2 * δ * (M a + M b) + R)) =
        4 * g / c * (E / (4 * δ) + R) / 2 + g * (2 / c * (2 * δ)) * (M a + M b) := by ring
    linarith
  have h5 : M s ≤ g * (M a + M b + R) := by
    refine (h2 hs).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ => hline k).trans_eq ?_)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h6 : E / (4 * δ) + R ≤ (1 / (4 * δ) + 1) * (E + R) := by
    have h7 : (1 / (4 * δ) + 1) * (E + R) = E / (4 * δ) + R + (R / (4 * δ) + E) := by ring
    rw [h7]
    exact le_add_of_nonneg_right (by positivity)
  have h7 : M a + M b + R ≤ (4 * g / c * (1 / (4 * δ) + 1) + 1) * (E + R) := by
    rw [add_one_mul, mul_assoc]
    exact add_le_add (h4.trans (mul_le_mul_of_nonneg_left h6 (by positivity)))
      (le_add_of_nonneg_left hE)
  exact (h5.trans (mul_le_mul_of_nonneg_left h7 (by positivity))).trans_eq (mul_assoc _ _ _).symm

end FloerAnalysis.NearbyStrips
