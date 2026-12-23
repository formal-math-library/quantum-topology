/-
Regular homotopies of plane arcs inside a convex set.
-/
import Canon.Diagram.Plane
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Analysis.LogIntegral
import Canon.Lemmas.Analysis.SmoothWave
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Regular homotopies of plane arcs

Two immersed arcs in a convex region of the plane with the same end pieces are joined by a smooth
family of immersed arcs with these end pieces, inside the region, as soon as their tangents turn by
the same total angle (Whitney and Graustein).  The family is given by a formula: the middle part of
the first arc is shrunk towards a point `C` of the region, the small curve is deformed by turning
and stretching its velocity, and the result is blown up again to the second arc.  The only
assumption on the position of the arcs is that the first arc moves towards `C` on its first end
piece and away from `C` on its last end piece, which makes the shrinking an immersion.

## Main definitions

* `Diagram.RegularHomotopy.logRatio γ₀ γ₁ a`: the primitive of the difference of the logarithmic
  derivatives of the velocities of two plane curves, seen as complex curves.
* `Diagram.RegularHomotopy.interp γ₀ γ₁ a l`: the curve with the velocity of `γ₀` multiplied by
  the exponential of `l` times `logRatio`.
* `Diagram.RegularHomotopy.blend`: a curve with its middle part replaced by a shrunk copy of
  another curve.

## Main results

* `Diagram.RegularHomotopy.contDiff_primitive`: the primitive of a jointly smooth family is
  jointly smooth.
* `Diagram.RegularHomotopy.exists_regularHomotopy_complex`: the regular homotopy, for curves in
  the complex line, the turning condition being the vanishing of `logRatio`.
* `Diagram.RegularHomotopy.exists_regularHomotopy`: the regular homotopy, for curves in the
  Euclidean plane, the turning condition being the equality of the integrals of
  `planeDet γ' γ'' / ‖γ'‖ ^ 2`.
* `Diagram.RegularHomotopy.exists_periodic_of_eq_zero`: a smooth family of functions vanishing
  outside an interval shorter than the period extends to a smooth family of periodic functions.
-/

open scoped ContDiff Topology
open MeasureTheory Set Filter intervalIntegral

namespace Diagram

namespace RegularHomotopy

/-- The primitive of a jointly smooth family is jointly smooth in the parameter and the upper
limit. -/
theorem contDiff_primitive {P G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {f : P → ℝ → G}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (a : ℝ) :
    ContDiff ℝ ∞ fun q : P × ℝ => ∫ s in a..q.2, f q.1 s := by
  have h1 : ContDiff ℝ ∞
      (Function.uncurry fun (q : P × ℝ) (x : ℝ) => f q.1 (a + (q.2 - a) * x)) := by
    have h2 : ContDiff ℝ ∞ fun r : (P × ℝ) × ℝ => (r.1.1, a + (r.1.2 - a) * r.2) :=
      (contDiff_fst.comp contDiff_fst).prodMk
        (contDiff_const.add
          (((contDiff_snd.comp contDiff_fst).sub contDiff_const).mul contDiff_snd))
    exact hf.comp h2
  have h3 := contDiff_intervalIntegral_of_contDiff h1
  have h4 : ContDiff ℝ ∞
      fun q : P × ℝ => (q.2 - a) • ∫ x in (0 : ℝ)..1, f q.1 (a + (q.2 - a) * x) :=
    (contDiff_snd.sub contDiff_const).smul h3
  have h5 : (fun q : P × ℝ => ∫ s in a..q.2, f q.1 s) =
      fun q : P × ℝ => (q.2 - a) • ∫ x in (0 : ℝ)..1, f q.1 (a + (q.2 - a) * x) := by
    funext q
    rw [smul_integral_comp_add_mul]
    simp
  rw [h5]
  exact h4

/-- A smooth cutoff on the line: it is `1` outside `(a, b)`, `0` on `[a₂, b₂]`, decreasing on
`[a, a₂]` and increasing on `[b₂, b]`. -/
noncomputable def cutoff (a a₂ b₂ b t : ℝ) : ℝ :=
  1 - Real.smoothTransition ((t - a) / (a₂ - a)) * Real.smoothTransition ((b - t) / (b - b₂))

section Cutoff

variable {a a₂ b₂ b : ℝ}

/-- The cutoff is smooth. -/
theorem contDiff_cutoff (a a₂ b₂ b : ℝ) : ContDiff ℝ ∞ (cutoff a a₂ b₂ b) := by
  unfold cutoff
  have h1 : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition ((t - a) / (a₂ - a)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have h2 : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition ((b - t) / (b - b₂)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  exact contDiff_const.sub (h1.mul h2)

/-- The cutoff is nonnegative. -/
theorem cutoff_nonneg (a a₂ b₂ b t : ℝ) : 0 ≤ cutoff a a₂ b₂ b t := by
  unfold cutoff
  have h1 := Real.smoothTransition.le_one ((t - a) / (a₂ - a))
  have h2 := Real.smoothTransition.le_one ((b - t) / (b - b₂))
  have h3 := Real.smoothTransition.nonneg ((t - a) / (a₂ - a))
  have h4 := Real.smoothTransition.nonneg ((b - t) / (b - b₂))
  nlinarith

/-- The cutoff is at most `1`. -/
theorem cutoff_le_one (a a₂ b₂ b t : ℝ) : cutoff a a₂ b₂ b t ≤ 1 := by
  unfold cutoff
  have h3 := Real.smoothTransition.nonneg ((t - a) / (a₂ - a))
  have h4 := Real.smoothTransition.nonneg ((b - t) / (b - b₂))
  nlinarith

/-- The cutoff is `1` up to `a`. -/
theorem cutoff_of_le (ha : a < a₂) {t : ℝ} (ht : t ≤ a) : cutoff a a₂ b₂ b t = 1 := by
  unfold cutoff
  rw [Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
  simp

/-- The cutoff is `1` from `b` on. -/
theorem cutoff_of_ge (hb : b₂ < b) {t : ℝ} (ht : b ≤ t) : cutoff a a₂ b₂ b t = 1 := by
  unfold cutoff
  rw [Real.smoothTransition.zero_of_nonpos (x := (b - t) / (b - b₂))
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
  simp

/-- The cutoff vanishes on `[a₂, b₂]`. -/
theorem cutoff_of_mem (ha : a < a₂) (hb : b₂ < b) {t : ℝ} (h1 : a₂ ≤ t) (h2 : t ≤ b₂) :
    cutoff a a₂ b₂ b t = 0 := by
  unfold cutoff
  rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le]
  · simp
  · rw [le_div_iff₀ (by linarith)]
    linarith
  · rw [le_div_iff₀ (by linarith)]
    linarith

/-- The derivative of the cutoff. -/
theorem hasDerivAt_cutoff (a a₂ b₂ b t : ℝ) :
    HasDerivAt (cutoff a a₂ b₂ b)
      (-(deriv Real.smoothTransition ((t - a) / (a₂ - a)) * (1 / (a₂ - a)) *
          Real.smoothTransition ((b - t) / (b - b₂)) +
        Real.smoothTransition ((t - a) / (a₂ - a)) *
          (deriv Real.smoothTransition ((b - t) / (b - b₂)) * (-1 / (b - b₂))))) t := by
  unfold cutoff
  have h1 : HasDerivAt (fun t : ℝ => (t - a) / (a₂ - a)) (1 / (a₂ - a)) t :=
    ((hasDerivAt_id t).sub_const a).div_const _
  have h2 : HasDerivAt (fun t : ℝ => (b - t) / (b - b₂)) (-1 / (b - b₂)) t :=
    ((hasDerivAt_id t).const_sub b).div_const _
  have h3 := (Real.hasDerivAt_smoothTransition ((t - a) / (a₂ - a))).comp t h1
  have h4 := (Real.hasDerivAt_smoothTransition ((b - t) / (b - b₂))).comp t h2
  exact (h3.mul h4).const_sub 1

/-- The cutoff does not increase up to `b₂`. -/
theorem deriv_cutoff_nonpos (ha : a < a₂) (hb : b₂ < b) {t : ℝ} (ht : t ≤ b₂) :
    deriv (cutoff a a₂ b₂ b) t ≤ 0 := by
  rw [(hasDerivAt_cutoff a a₂ b₂ b t).deriv]
  have h1 : deriv Real.smoothTransition ((b - t) / (b - b₂)) = 0 := by
    refine Real.deriv_smoothTransition_of_one_le ?_
    rw [le_div_iff₀ (by linarith)]
    linarith
  rw [h1]
  have h2 := Real.deriv_smoothTransition_nonneg ((t - a) / (a₂ - a))
  have h3 := Real.smoothTransition.nonneg ((b - t) / (b - b₂))
  have h4 : 0 < 1 / (a₂ - a) := by
    apply div_pos one_pos
    linarith
  have h5 := mul_nonneg (mul_nonneg h2 h4.le) h3
  simp only [zero_mul, mul_zero, add_zero]
  linarith

/-- The cutoff does not decrease from `a₂` on. -/
theorem deriv_cutoff_nonneg (ha : a < a₂) (hb : b₂ < b) {t : ℝ} (ht : a₂ ≤ t) :
    0 ≤ deriv (cutoff a a₂ b₂ b) t := by
  rw [(hasDerivAt_cutoff a a₂ b₂ b t).deriv]
  have h1 : deriv Real.smoothTransition ((t - a) / (a₂ - a)) = 0 := by
    refine Real.deriv_smoothTransition_of_one_le ?_
    rw [le_div_iff₀ (by linarith)]
    linarith
  rw [h1]
  have h2 := Real.deriv_smoothTransition_nonneg ((b - t) / (b - b₂))
  have h3 := Real.smoothTransition.nonneg ((t - a) / (a₂ - a))
  have h4 : 0 < 1 / (b - b₂) := by
    apply div_pos one_pos
    linarith
  have h5 := mul_nonneg h3 (mul_nonneg h2 h4.le)
  simp only [zero_mul, zero_add]
  have h6 : Real.smoothTransition ((t - a) / (a₂ - a)) *
      (deriv Real.smoothTransition ((b - t) / (b - b₂)) * (-1 / (b - b₂))) =
      -(Real.smoothTransition ((t - a) / (a₂ - a)) *
      (deriv Real.smoothTransition ((b - t) / (b - b₂)) * (1 / (b - b₂)))) := by ring
  rw [h6]
  linarith

/-- The derivative of the cutoff vanishes up to `a`. -/
theorem deriv_cutoff_of_le (ha : a < a₂) {t : ℝ} (ht : t ≤ a) :
    deriv (cutoff a a₂ b₂ b) t = 0 := by
  rw [(hasDerivAt_cutoff a a₂ b₂ b t).deriv]
  have h0 : (t - a) / (a₂ - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [Real.deriv_smoothTransition_of_nonpos h0, Real.smoothTransition.zero_of_nonpos h0]
  simp

/-- The derivative of the cutoff vanishes from `b` on. -/
theorem deriv_cutoff_of_ge (hb : b₂ < b) {t : ℝ} (ht : b ≤ t) :
    deriv (cutoff a a₂ b₂ b) t = 0 := by
  rw [(hasDerivAt_cutoff a a₂ b₂ b t).deriv]
  have h0 : (b - t) / (b - b₂) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [Real.deriv_smoothTransition_of_nonpos h0, Real.smoothTransition.zero_of_nonpos h0]
  simp

end Cutoff

/-- The exponential of the primitive of the difference of the logarithmic derivatives of two
curves in the punctured plane which start at the same point is their quotient. -/
theorem exp_integral_logDeriv_sub {z₀ z₁ : ℝ → ℂ} (h₀ : ContDiff ℝ ∞ z₀) (h₁ : ContDiff ℝ ∞ z₁)
    (hz₀ : ∀ t, z₀ t ≠ 0) (hz₁ : ∀ t, z₁ t ≠ 0) {a : ℝ} (ha : z₁ a = z₀ a) (t : ℝ) :
    Complex.exp (∫ s in a..t, (deriv z₁ s / z₁ s - deriv z₀ s / z₀ s)) * z₀ t = z₁ t := by
  have hd : ∀ {z : ℝ → ℂ}, ContDiff ℝ ∞ z → ∀ t, HasDerivAt z (deriv z t) t := fun hz t =>
    (hz.differentiable (by simp) t).hasDerivAt
  have hc : ∀ {z : ℝ → ℂ}, ContDiff ℝ ∞ z → Continuous (deriv z) := fun hz =>
    hz.continuous_deriv (by simp)
  have e₁ := LogIntegral.exp_integral_mul (q := 0) (a := a) (b := t) (hd h₁) (hc h₁)
    (fun s _ => hz₁ s)
  have e₀ := LogIntegral.exp_integral_mul (q := 0) (a := a) (b := t) (hd h₀) (hc h₀)
    (fun s _ => hz₀ s)
  simp only [sub_zero] at e₁ e₀
  have i₁ : IntervalIntegrable (fun s => deriv z₁ s / z₁ s) volume a t :=
    ((hc h₁).div h₁.continuous hz₁).intervalIntegrable _ _
  have i₀ : IntervalIntegrable (fun s => deriv z₀ s / z₀ s) volume a t :=
    ((hc h₀).div h₀.continuous hz₀).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub i₁ i₀, Complex.exp_sub, ← e₁, ← e₀, ha]
  have := Complex.exp_ne_zero (∫ s in a..t, deriv z₀ s / z₀ s)
  field_simp

/-- The primitive, from `a`, of the difference of the logarithmic derivatives of the velocities
of two immersed plane curves `γ₀` and `γ₁`: its imaginary part is the angle from the velocity of
`γ₀` to that of `γ₁`, followed continuously. -/
noncomputable def logRatio (γ₀ γ₁ : ℝ → ℂ) (a t : ℝ) : ℂ :=
  ∫ s in a..t, (deriv (deriv γ₁) s / deriv γ₁ s - deriv (deriv γ₀) s / deriv γ₀ s)

section LogRatio

variable {γ₀ γ₁ : ℝ → ℂ} {a a₁ b₁ b : ℝ}

/-- The difference of the logarithmic derivatives of the velocities of two immersed curves is
smooth. -/
theorem contDiff_logRatio_integrand (h₀ : ContDiff ℝ ∞ γ₀) (h₁ : ContDiff ℝ ∞ γ₁)
    (hd₀ : ∀ t, deriv γ₀ t ≠ 0) (hd₁ : ∀ t, deriv γ₁ t ≠ 0) :
    ContDiff ℝ ∞ fun s => deriv (deriv γ₁) s / deriv γ₁ s - deriv (deriv γ₀) s / deriv γ₀ s := by
  have k₀ : ContDiff ℝ ∞ (deriv γ₀) := (contDiff_infty_iff_deriv.1 h₀).2
  have k₁ : ContDiff ℝ ∞ (deriv γ₁) := (contDiff_infty_iff_deriv.1 h₁).2
  simp only [div_eq_mul_inv]
  exact ((contDiff_infty_iff_deriv.1 k₁).2.mul (k₁.inv hd₁)).sub
    ((contDiff_infty_iff_deriv.1 k₀).2.mul (k₀.inv hd₀))

/-- The derivative of `logRatio` is the difference of the logarithmic derivatives of the
velocities. -/
theorem hasDerivAt_logRatio (h₀ : ContDiff ℝ ∞ γ₀) (h₁ : ContDiff ℝ ∞ γ₁)
    (hd₀ : ∀ t, deriv γ₀ t ≠ 0) (hd₁ : ∀ t, deriv γ₁ t ≠ 0) (a t : ℝ) :
    HasDerivAt (logRatio γ₀ γ₁ a)
      (deriv (deriv γ₁) t / deriv γ₁ t - deriv (deriv γ₀) t / deriv γ₀ t) t :=
  ((contDiff_logRatio_integrand h₀ h₁ hd₀ hd₁).continuous.integral_hasStrictDerivAt a t).hasDerivAt

/-- The function `logRatio` of two immersed curves is smooth. -/
theorem contDiff_logRatio (h₀ : ContDiff ℝ ∞ γ₀) (h₁ : ContDiff ℝ ∞ γ₁)
    (hd₀ : ∀ t, deriv γ₀ t ≠ 0) (hd₁ : ∀ t, deriv γ₁ t ≠ 0) (a : ℝ) :
    ContDiff ℝ ∞ (logRatio γ₀ γ₁ a) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t => (hasDerivAt_logRatio h₀ h₁ hd₀ hd₁ a t).differentiableAt, ?_⟩
  have : deriv (logRatio γ₀ γ₁ a) =
      fun s => deriv (deriv γ₁) s / deriv γ₁ s - deriv (deriv γ₀) s / deriv γ₀ s :=
    funext fun t => (hasDerivAt_logRatio h₀ h₁ hd₀ hd₁ a t).deriv
  rw [this]
  exact contDiff_logRatio_integrand h₀ h₁ hd₀ hd₁

/-- Where two curves agree on an open set, their velocities agree. -/
theorem deriv_eq_of_forall_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {s : Set ℝ} (hs : IsOpen s) (h : ∀ t ∈ s, f t = g t) {t : ℝ} (ht : t ∈ s) :
    deriv f t = deriv g t :=
  Filter.EventuallyEq.deriv_eq (by filter_upwards [hs.mem_nhds ht] with x hx using h x hx)

/-- The exponential of `logRatio` is the quotient of the velocities of the two curves, if they
agree near `a`. -/
theorem exp_logRatio_mul (h₀ : ContDiff ℝ ∞ γ₀) (h₁ : ContDiff ℝ ∞ γ₁)
    (hd₀ : ∀ t, deriv γ₀ t ≠ 0) (hd₁ : ∀ t, deriv γ₁ t ≠ 0) (ha : a < a₁)
    (heq : ∀ t, t < a₁ ∨ b₁ < t → γ₁ t = γ₀ t) (t : ℝ) :
    Complex.exp (logRatio γ₀ γ₁ a t) * deriv γ₀ t = deriv γ₁ t := by
  have k₀ : ContDiff ℝ ∞ (deriv γ₀) := (contDiff_infty_iff_deriv.1 h₀).2
  have k₁ : ContDiff ℝ ∞ (deriv γ₁) := (contDiff_infty_iff_deriv.1 h₁).2
  refine exp_integral_logDeriv_sub k₀ k₁ hd₀ hd₁ ?_ t
  exact deriv_eq_of_forall_eq (isOpen_Iio (a := a₁)) (fun t ht => heq t (Or.inl ht)) ha

/-- Where the two curves agree, the difference of the logarithmic derivatives of their
velocities vanishes. -/
theorem logRatio_integrand_eq_zero (heq : ∀ t, t < a₁ ∨ b₁ < t → γ₁ t = γ₀ t) {s : ℝ}
    (hs : s < a₁ ∨ b₁ < s) :
    deriv (deriv γ₁) s / deriv γ₁ s - deriv (deriv γ₀) s / deriv γ₀ s = 0 := by
  have hopen : IsOpen {t : ℝ | t < a₁ ∨ b₁ < t} :=
    (isOpen_Iio (a := a₁)).union (isOpen_Ioi (a := b₁))
  have e1 : ∀ t ∈ {t : ℝ | t < a₁ ∨ b₁ < t}, deriv γ₁ t = deriv γ₀ t := fun t ht =>
    deriv_eq_of_forall_eq hopen heq ht
  rw [deriv_eq_of_forall_eq hopen e1 hs, e1 s hs, sub_self]

/-- The function `logRatio` vanishes as long as the two curves agree. -/
theorem logRatio_of_lt (ha : a < a₁) (heq : ∀ t, t < a₁ ∨ b₁ < t → γ₁ t = γ₀ t) {t : ℝ}
    (ht : t < a₁) : logRatio γ₀ γ₁ a t = 0 := by
  unfold logRatio
  rw [← intervalIntegral.integral_zero (a := a) (b := t) (μ := volume) (E := ℂ)]
  refine intervalIntegral.integral_congr fun s hs => ?_
  refine logRatio_integrand_eq_zero heq (Or.inl ?_)
  rcases le_total a t with h | h
  · rw [uIcc_of_le h] at hs
    exact hs.2.trans_lt ht
  · rw [uIcc_of_ge h] at hs
    exact hs.2.trans_lt ha

/-- If `logRatio` vanishes at a parameter `b` after which the two curves agree again, it
vanishes at all parameters where they agree again. -/
theorem logRatio_of_gt (h₀ : ContDiff ℝ ∞ γ₀) (h₁ : ContDiff ℝ ∞ γ₁)
    (hd₀ : ∀ t, deriv γ₀ t ≠ 0) (hd₁ : ∀ t, deriv γ₁ t ≠ 0) (hb : b₁ < b)
    (heq : ∀ t, t < a₁ ∨ b₁ < t → γ₁ t = γ₀ t)
    (hturn : logRatio γ₀ γ₁ a b = 0) {t : ℝ} (ht : b₁ < t) : logRatio γ₀ γ₁ a t = 0 := by
  have hc := (contDiff_logRatio_integrand h₀ h₁ hd₀ hd₁).continuous
  have h1 : logRatio γ₀ γ₁ a t = logRatio γ₀ γ₁ a b +
      ∫ s in b..t, (deriv (deriv γ₁) s / deriv γ₁ s - deriv (deriv γ₀) s / deriv γ₀ s) := by
    unfold logRatio
    rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  rw [h1, hturn, zero_add,
    ← intervalIntegral.integral_zero (a := b) (b := t) (μ := volume) (E := ℂ)]
  refine intervalIntegral.integral_congr fun s hs => ?_
  refine logRatio_integrand_eq_zero heq (Or.inr ?_)
  rcases le_total b t with h | h
  · rw [uIcc_of_le h] at hs
    exact hb.trans_le hs.1
  · rw [uIcc_of_ge h] at hs
    exact ht.trans_le hs.1

end LogRatio


/-- The curve which starts at `γ₀ a` and whose velocity is that of `γ₀`, turned and stretched by
the fraction `l` of the logarithm of the ratio of the velocities of `γ₁` and `γ₀`: for `l = 0`
this is `γ₀`, and for `l = 1` it is `γ₁`, when the two curves agree near `a`. -/
noncomputable def interp (γ₀ γ₁ : ℝ → ℂ) (a l t : ℝ) : ℂ :=
  γ₀ a + ∫ s in a..t, deriv γ₀ s * Complex.exp ((l : ℂ) * logRatio γ₀ γ₁ a s)

section Interp

variable {γ₀ γ₁ : ℝ → ℂ} {a a₁ b₁ b : ℝ}

/-- The velocities of the interpolated curves are jointly smooth. -/
theorem contDiff_interp_integrand (h₀ : ContDiff ℝ ∞ γ₀) (h₁ : ContDiff ℝ ∞ γ₁)
    (hd₀ : ∀ t, deriv γ₀ t ≠ 0) (hd₁ : ∀ t, deriv γ₁ t ≠ 0) (a : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry fun (l s : ℝ) =>
      deriv γ₀ s * Complex.exp ((l : ℂ) * logRatio γ₀ γ₁ a s)) := by
  have k₀ : ContDiff ℝ ∞ (deriv γ₀) := (contDiff_infty_iff_deriv.1 h₀).2
  have hw := contDiff_logRatio h₀ h₁ hd₀ hd₁ a
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((p.1 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  exact (k₀.comp contDiff_snd).mul ((h1.mul (hw.comp contDiff_snd)).cexp)

/-- The interpolated curves form a jointly smooth family. -/
theorem contDiff_interp (h₀ : ContDiff ℝ ∞ γ₀) (h₁ : ContDiff ℝ ∞ γ₁)
    (hd₀ : ∀ t, deriv γ₀ t ≠ 0) (hd₁ : ∀ t, deriv γ₁ t ≠ 0) (a : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => interp γ₀ γ₁ a p.1 p.2 :=
  contDiff_const.add (contDiff_primitive (contDiff_interp_integrand h₀ h₁ hd₀ hd₁ a) a)

/-- The velocity of an interpolated curve is continuous. -/
theorem continuous_interp_integrand (h₀ : ContDiff ℝ ∞ γ₀) (h₁ : ContDiff ℝ ∞ γ₁)
    (hd₀ : ∀ t, deriv γ₀ t ≠ 0) (hd₁ : ∀ t, deriv γ₁ t ≠ 0) (a l : ℝ) :
    Continuous fun s => deriv γ₀ s * Complex.exp ((l : ℂ) * logRatio γ₀ γ₁ a s) :=
  (contDiff_interp_integrand h₀ h₁ hd₀ hd₁ a).continuous.comp (Continuous.prodMk_right l)

/-- The velocity of the interpolated curve is the velocity of `γ₀` times the exponential of the
fraction `l` of `logRatio`. -/
theorem hasDerivAt_interp (h₀ : ContDiff ℝ ∞ γ₀) (h₁ : ContDiff ℝ ∞ γ₁)
    (hd₀ : ∀ t, deriv γ₀ t ≠ 0) (hd₁ : ∀ t, deriv γ₁ t ≠ 0) (a l t : ℝ) :
    HasDerivAt (interp γ₀ γ₁ a l)
      (deriv γ₀ t * Complex.exp ((l : ℂ) * logRatio γ₀ γ₁ a t)) t :=
  ((continuous_interp_integrand h₀ h₁ hd₀ hd₁ a l).integral_hasStrictDerivAt a
    t).hasDerivAt.const_add _

/-- The integral of the velocity of a smooth curve is the difference of its end points. -/
theorem integral_deriv_eq (h : ContDiff ℝ ∞ γ₀) (s t : ℝ) :
    ∫ x in s..t, deriv γ₀ x = γ₀ t - γ₀ s :=
  integral_deriv_eq_sub (fun x _ => h.differentiable (by simp) x)
    ((h.continuous_deriv (by simp)).intervalIntegrable _ _)

/-- The interpolated curve at `l = 0` is the first curve. -/
theorem interp_zero (h₀ : ContDiff ℝ ∞ γ₀) (a t : ℝ) : interp γ₀ γ₁ a 0 t = γ₀ t := by
  unfold interp
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  rw [integral_deriv_eq h₀]
  ring

/-- The interpolated curve at `l = 1` is the second curve. -/
theorem interp_one (h₀ : ContDiff ℝ ∞ γ₀) (h₁ : ContDiff ℝ ∞ γ₁)
    (hd₀ : ∀ t, deriv γ₀ t ≠ 0) (hd₁ : ∀ t, deriv γ₁ t ≠ 0) (ha : a < a₁)
    (heq : ∀ t, t < a₁ ∨ b₁ < t → γ₁ t = γ₀ t) (t : ℝ) : interp γ₀ γ₁ a 1 t = γ₁ t := by
  unfold interp
  have h2 : ∀ s, deriv γ₀ s * Complex.exp (((1 : ℝ) : ℂ) * logRatio γ₀ γ₁ a s) = deriv γ₁ s := by
    intro s
    rw [Complex.ofReal_one, one_mul, mul_comm]
    exact exp_logRatio_mul h₀ h₁ hd₀ hd₁ ha heq s
  simp only [h2]
  rw [integral_deriv_eq h₁, heq a (Or.inl ha)]
  ring

/-- As long as the two curves agree, every interpolated curve agrees with them. -/
theorem interp_of_lt (h₀ : ContDiff ℝ ∞ γ₀) (ha : a < a₁)
    (heq : ∀ t, t < a₁ ∨ b₁ < t → γ₁ t = γ₀ t) (l : ℝ) {t : ℝ} (ht : t < a₁) :
    interp γ₀ γ₁ a l t = γ₀ t := by
  unfold interp
  have h2 : ∫ s in a..t, deriv γ₀ s * Complex.exp ((l : ℂ) * logRatio γ₀ γ₁ a s) =
      ∫ s in a..t, deriv γ₀ s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hs' : s < a₁ := by
      rcases le_total a t with h | h
      · rw [uIcc_of_le h] at hs
        exact hs.2.trans_lt ht
      · rw [uIcc_of_ge h] at hs
        exact hs.2.trans_lt ha
    simp only [logRatio_of_lt ha heq hs', mul_zero, Complex.exp_zero, mul_one]
  rw [h2, integral_deriv_eq h₀]
  ring

/-- Where the two curves agree again, every interpolated curve is a translate of them. -/
theorem interp_of_gt (h₀ : ContDiff ℝ ∞ γ₀) (h₁ : ContDiff ℝ ∞ γ₁)
    (hd₀ : ∀ t, deriv γ₀ t ≠ 0) (hd₁ : ∀ t, deriv γ₁ t ≠ 0) (hb : b₁ < b)
    (heq : ∀ t, t < a₁ ∨ b₁ < t → γ₁ t = γ₀ t) (hturn : logRatio γ₀ γ₁ a b = 0) (l : ℝ) {t : ℝ}
    (ht : b₁ < t) : interp γ₀ γ₁ a l t = γ₀ t + (interp γ₀ γ₁ a l b - γ₀ b) := by
  have hc := continuous_interp_integrand h₀ h₁ hd₀ hd₁ a l
  have h1 : interp γ₀ γ₁ a l t = interp γ₀ γ₁ a l b +
      ∫ s in b..t, deriv γ₀ s * Complex.exp ((l : ℂ) * logRatio γ₀ γ₁ a s) := by
    unfold interp
    rw [add_assoc, intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  have h2 : ∫ s in b..t, deriv γ₀ s * Complex.exp ((l : ℂ) * logRatio γ₀ γ₁ a s) =
      ∫ s in b..t, deriv γ₀ s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hs' : b₁ < s := by
      rcases le_total b t with h | h
      · rw [uIcc_of_le h] at hs
        exact hb.trans_le hs.1
      · rw [uIcc_of_ge h] at hs
        exact ht.trans_le hs.1
    simp only [logRatio_of_gt h₀ h₁ hd₀ hd₁ hb heq hturn hs', mul_zero, Complex.exp_zero, mul_one]
  rw [h1, h2, integral_deriv_eq h₀]
  ring

end Interp

/-- The curve `g`, with the part where the cutoff `n` vanishes replaced by the curve `h` shrunk
towards the point `C` by the factor `ν`. -/
noncomputable def blend (n : ℝ → ℝ) (C : ℂ) (g : ℝ → ℂ) (ν : ℝ) (h : ℝ → ℂ) (t : ℝ) : ℂ :=
  (1 - n t) • (C + ν • (h t - C)) + n t • g t

/-- The velocity of the blend. -/
theorem hasDerivAt_blend {n : ℝ → ℝ} {g h : ℝ → ℂ} {n' : ℝ} {g' h' : ℂ} (C : ℂ) (ν : ℝ) {t : ℝ}
    (hn : HasDerivAt n n' t) (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (blend n C g ν h)
      (n' • (g t - C - ν • (h t - C)) + ((1 - n t) * ν) • h' + n t • g') t := by
  unfold blend
  have h1 : HasDerivAt (fun t => C + ν • (h t - C)) (ν • h') t :=
    ((hh.sub_const C).const_smul ν).const_add C
  have h2 := ((hn.const_sub 1).smul h1).add (hn.smul hg)
  refine h2.congr_deriv ?_
  module

/-- A vector `m • p + M • z` with `m ≤ 0 < M` does not vanish if `z` has a negative inner
product with `p`. -/
theorem smul_add_smul_ne_zero_of_inner_neg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p z : E} {m M : ℝ} (hm : m ≤ 0) (hM : 0 < M) (hpz : inner ℝ p z < 0) :
    m • p + M • z ≠ 0 := by
  intro h
  have h1 := congrArg (fun v => inner ℝ p v) h
  simp only [inner_add_right, inner_smul_right, inner_zero_right, real_inner_self_eq_norm_sq]
    at h1
  nlinarith [sq_nonneg ‖p‖, mul_pos hM (neg_pos.2 hpz)]

/-- A vector `m (1 - ν) • p - m ν • c + M • z` with `0 ≤ m`, `0 ≤ ν` and `0 < M` does not vanish
if `z` has a positive inner product with `p` and `ν ‖c‖ ≤ (1 - ν) ‖p‖`. -/
theorem smul_sub_smul_add_smul_ne_zero_of_inner_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p z c : E} {m ν M : ℝ} (hm : 0 ≤ m) (hν : 0 ≤ ν) (hM : 0 < M)
    (hpz : 0 < inner ℝ p z) (hc : ν * ‖c‖ ≤ (1 - ν) * ‖p‖) :
    (m * (1 - ν)) • p - (m * ν) • c + M • z ≠ 0 := by
  intro h
  have h1 := congrArg (fun v => inner ℝ p v) h
  simp only [inner_add_right, inner_sub_right, inner_smul_right, inner_zero_right,
    real_inner_self_eq_norm_sq] at h1
  have h2 : inner ℝ p c ≤ ‖p‖ * ‖c‖ := real_inner_le_norm p c
  have h3 : m * ν * inner ℝ p c ≤ m * (1 - ν) * ‖p‖ ^ 2 := by
    calc m * ν * inner ℝ p c ≤ m * ν * (‖p‖ * ‖c‖) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hm hν)
      _ = m * ‖p‖ * (ν * ‖c‖) := by ring
      _ ≤ m * ‖p‖ * ((1 - ν) * ‖p‖) :=
          mul_le_mul_of_nonneg_left hc (mul_nonneg hm (norm_nonneg p))
      _ = m * (1 - ν) * ‖p‖ ^ 2 := by ring
  nlinarith [mul_pos hM hpz]

section Main

variable {γ₀ γ₁ : ℝ → ℂ} {a a₁ b₁ b : ℝ} {U : Set ℂ} {C : ℂ}

/-- The blend of `γ₀` with the interpolated curve shrunk by the factor `ν` is an immersed curve
inside the convex set `U`, as soon as the shrunk curve lies in `U` and the gap `c` left by the
interpolation at the far end is small compared to the distance from `C` of the stretch on which
`γ₀` moves away from `C`. -/
theorem blend_interp_good (h₀ : ContDiff ℝ ∞ γ₀) (h₁ : ContDiff ℝ ∞ γ₁)
    (hd₀ : ∀ t, deriv γ₀ t ≠ 0) (hd₁ : ∀ t, deriv γ₁ t ≠ 0)
    (ha : a < a₁) (hab : a₁ < b₁) (hb : b₁ < b)
    (heq : ∀ t, t < a₁ ∨ b₁ < t → γ₁ t = γ₀ t)
    (hU : Convex ℝ U) (hm₀ : ∀ t ∈ Icc a b, γ₀ t ∈ U)
    (hin : ∀ t ∈ Icc a a₁, inner ℝ (γ₀ t - C) (deriv γ₀ t) < 0)
    (hout : ∀ t ∈ Icc b₁ b, 0 < inner ℝ (γ₀ t - C) (deriv γ₀ t))
    (hturn : logRatio γ₀ γ₁ a b = 0) {ν l : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hmem : ∀ t ∈ Icc a b, C + ν • (interp γ₀ γ₁ a l t - C) ∈ U)
    (hc : ∀ t ∈ Icc b₁ b, ν * ‖interp γ₀ γ₁ a l b - γ₀ b‖ ≤ (1 - ν) * ‖γ₀ t - C‖) :
    (∀ t, deriv (blend (cutoff a ((a + a₁) / 2) ((b₁ + b) / 2) b) C γ₀ ν
        (interp γ₀ γ₁ a l)) t ≠ 0) ∧
      ∀ t ∈ Icc a b, blend (cutoff a ((a + a₁) / 2) ((b₁ + b) / 2) b) C γ₀ ν
        (interp γ₀ γ₁ a l) t ∈ U := by
  have ha₂ : a < (a + a₁) / 2 := by linarith
  have ha₂' : (a + a₁) / 2 < a₁ := by linarith
  have hb₂ : (b₁ + b) / 2 < b := by linarith
  have hb₂' : b₁ < (b₁ + b) / 2 := by linarith
  set n := cutoff a ((a + a₁) / 2) ((b₁ + b) / 2) b with hn
  have hn0 : ∀ t, 0 ≤ n t := cutoff_nonneg _ _ _ _
  have hn1 : ∀ t, n t ≤ 1 := cutoff_le_one _ _ _ _
  have hM : ∀ t, 0 < (1 - n t) * ν + n t := by
    intro t
    have := hn0 t
    have := hn1 t
    nlinarith
  constructor
  · intro t
    have hnd : HasDerivAt n (deriv n t) t :=
      ((contDiff_cutoff _ _ _ _).differentiable (by simp) t).hasDerivAt
    have hD := hasDerivAt_blend C ν hnd ((h₀.differentiable (by simp) t).hasDerivAt)
      (hasDerivAt_interp h₀ h₁ hd₀ hd₁ a l t)
    rw [hD.deriv]
    rcases lt_or_ge t a₁ with ht | ht
    · -- the stretch towards `C`
      rw [interp_of_lt h₀ ha heq l ht, logRatio_of_lt ha heq ht, mul_zero, Complex.exp_zero,
        mul_one]
      have e : deriv n t • (γ₀ t - C - ν • (γ₀ t - C)) + ((1 - n t) * ν) • deriv γ₀ t +
          n t • deriv γ₀ t =
          (deriv n t * (1 - ν)) • (γ₀ t - C) + ((1 - n t) * ν + n t) • deriv γ₀ t := by module
      rw [e]
      rcases le_or_gt t a with hta | hta
      · rw [hn, deriv_cutoff_of_le ha₂ hta, cutoff_of_le ha₂ hta]
        simpa using hd₀ t
      · refine smul_add_smul_ne_zero_of_inner_neg ?_ (hM t) (hin t ⟨hta.le, ht.le⟩)
        exact mul_nonpos_of_nonpos_of_nonneg (deriv_cutoff_nonpos ha₂ hb₂ (by linarith))
          (by linarith)
    · rcases le_or_gt t b₁ with htb | htb
      · -- the shrunk part
        have h0 : n t = 0 := cutoff_of_mem ha₂ hb₂ (by linarith) (by linarith)
        have h0' : deriv n t = 0 := le_antisymm (deriv_cutoff_nonpos ha₂ hb₂ (by linarith))
          (deriv_cutoff_nonneg ha₂ hb₂ (by linarith))
        rw [h0, h0']
        simp only [zero_smul, zero_add, add_zero, sub_zero, one_mul]
        exact smul_ne_zero hν.ne' (mul_ne_zero (hd₀ t) (Complex.exp_ne_zero _))
      · -- the stretch away from `C`
        rw [interp_of_gt h₀ h₁ hd₀ hd₁ hb heq hturn l htb,
          logRatio_of_gt h₀ h₁ hd₀ hd₁ hb heq hturn htb, mul_zero, Complex.exp_zero, mul_one]
        set c := interp γ₀ γ₁ a l b - γ₀ b with hc'
        have e : deriv n t • (γ₀ t - C - ν • (γ₀ t + c - C)) + ((1 - n t) * ν) • deriv γ₀ t +
            n t • deriv γ₀ t =
            (deriv n t * (1 - ν)) • (γ₀ t - C) - (deriv n t * ν) • c +
              ((1 - n t) * ν + n t) • deriv γ₀ t := by module
        rw [e]
        rcases le_or_gt b t with hbt | hbt
        · rw [hn, deriv_cutoff_of_ge hb₂ hbt, cutoff_of_ge hb₂ hbt]
          simpa using hd₀ t
        · exact smul_sub_smul_add_smul_ne_zero_of_inner_pos
            (deriv_cutoff_nonneg ha₂ hb₂ (by linarith)) hν.le (hM t) (hout t ⟨htb.le, hbt.le⟩)
            (hc t ⟨htb.le, hbt.le⟩)
  · intro t ht
    unfold blend
    exact hU (hmem t ht) (hm₀ t ht) (sub_nonneg.2 (hn1 t)) (hn0 t) (by ring)

/-- **Regular homotopy of plane arcs in a convex set, complex form.**  Let `γ₀` and `γ₁` be
immersed curves in the plane which agree outside the interval `[a₁, b₁]` and lie, for parameters
in `[a, b]`, in a convex open set `U`.  Suppose that `γ₀` moves towards a point `C` of `U` on
`[a, a₁]` and away from it on `[b₁, b]`, and that the velocities of the two curves turn by the
same total angle: the integral over `[a, b]` of the difference of their logarithmic derivatives
vanishes.  Then there is a smooth family of immersed curves from `γ₀` to `γ₁`, all equal to `γ₀`
outside `(a, b)` and all inside `U` on `[a, b]`. -/
theorem exists_regularHomotopy_complex (h₀ : ContDiff ℝ ∞ γ₀) (h₁ : ContDiff ℝ ∞ γ₁)
    (hd₀ : ∀ t, deriv γ₀ t ≠ 0) (hd₁ : ∀ t, deriv γ₁ t ≠ 0)
    (ha : a < a₁) (hab : a₁ < b₁) (hb : b₁ < b)
    (heq : ∀ t, t < a₁ ∨ b₁ < t → γ₁ t = γ₀ t)
    (hU : Convex ℝ U) (hUo : IsOpen U) (hC : C ∈ U)
    (hm₀ : ∀ t ∈ Icc a b, γ₀ t ∈ U) (hm₁ : ∀ t ∈ Icc a b, γ₁ t ∈ U)
    (hin : ∀ t ∈ Icc a a₁, inner ℝ (γ₀ t - C) (deriv γ₀ t) < 0)
    (hout : ∀ t ∈ Icc b₁ b, 0 < inner ℝ (γ₀ t - C) (deriv γ₀ t))
    (hturn : logRatio γ₀ γ₁ a b = 0) :
    ∃ Γ : ℝ → ℝ → ℂ, ContDiff ℝ ∞ (Function.uncurry Γ) ∧ (∀ t, Γ 0 t = γ₀ t) ∧
      (∀ t, Γ 1 t = γ₁ t) ∧ (∀ u t, t ≤ a ∨ b ≤ t → Γ u t = γ₀ t) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc a b, Γ u t ∈ U) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, deriv (Γ u) t ≠ 0 := by
  have ha₂ : a < (a + a₁) / 2 := by linarith
  have hb₂ : (b₁ + b) / 2 < b := by linarith
  have hab' : a ≤ b := by linarith
  -- a ball round `C` inside `U`
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.1 hUo C hC
  -- a bound for the interpolated curves
  have hHc : Continuous fun p : ℝ × ℝ => interp γ₀ γ₁ a p.1 p.2 - C :=
    ((contDiff_interp h₀ h₁ hd₀ hd₁ a).continuous).sub continuous_const
  obtain ⟨K, hK⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := a) (b := b))).exists_bound_of_continuousOn hHc.continuousOn
  have hK0 : 0 ≤ K :=
    (norm_nonneg _).trans (hK (0, a) ⟨⟨le_refl _, zero_le_one⟩, ⟨le_refl _, hab'⟩⟩)
  have hK' : ∀ l ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc a b, ‖interp γ₀ γ₁ a l t - C‖ ≤ K :=
    fun l hl t ht => hK (l, t) ⟨hl, ht⟩
  -- the last stretch stays away from `C`
  obtain ⟨d, hd, hdle⟩ : ∃ d > 0, ∀ t ∈ Icc b₁ b, d ≤ ‖γ₀ t - C‖ := by
    obtain ⟨t₀, ht₀, hmin⟩ := (isCompact_Icc (a := b₁) (b := b)).exists_isMinOn
      ⟨b₁, left_mem_Icc.2 hb.le⟩ ((h₀.continuous.sub continuous_const).norm.continuousOn)
    refine ⟨‖γ₀ t₀ - C‖, ?_, fun t ht => hmin ht⟩
    rw [gt_iff_lt, norm_pos_iff]
    intro h0
    have := hout t₀ ht₀
    rw [h0, inner_zero_left] at this
    exact lt_irrefl _ this
  -- the shrinking factor
  obtain ⟨μ, hμ0, hμ1, hμK, hμd⟩ : ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 / 2 ∧ μ * K < ε₀ ∧
      μ * (K + ‖γ₀ b - C‖) ≤ d / 2 := by
    have hK₂ : 0 ≤ K + ‖γ₀ b - C‖ := add_nonneg hK0 (norm_nonneg _)
    set m := min (1 / 2) (min (ε₀ / (2 * (K + 1))) (d / (2 * (K + ‖γ₀ b - C‖ + 1)))) with hm
    have hm0 : 0 < m := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    refine ⟨m, hm0, min_le_left _ _, ?_, ?_⟩
    · have h1 : m ≤ ε₀ / (2 * (K + 1)) := (min_le_right _ _).trans (min_le_left _ _)
      rw [le_div_iff₀ (by positivity)] at h1
      linarith
    · have h1 : m ≤ d / (2 * (K + ‖γ₀ b - C‖ + 1)) :=
        (min_le_right _ _).trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h1
      linarith
  -- the path of the parameters
  set n := cutoff a ((a + a₁) / 2) ((b₁ + b) / 2) b with hn
  set β : ℝ → ℝ := fun u => Real.smoothTransition (3 * u) * Real.smoothTransition (3 - 3 * u)
    with hβ
  set νp : ℝ → ℝ := fun u => 1 - (1 - μ) * β u with hνp
  set lp : ℝ → ℝ := fun u => Real.smoothTransition (3 * u - 1) with hlp
  have hβ0 : ∀ u, 0 ≤ β u := fun u =>
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hβ1 : ∀ u, β u ≤ 1 := fun u =>
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  have hνpos : ∀ u, 0 < νp u := by
    intro u
    have := hβ0 u
    have := hβ1 u
    simp only [hνp]
    nlinarith
  have hνle : ∀ u, νp u ≤ 1 := by
    intro u
    have := hβ0 u
    simp only [hνp]
    nlinarith
  refine ⟨fun u t => blend n C γ₀ (νp u) (interp γ₀ γ₁ a (lp u)) t, ?_, ?_, ?_, ?_, ?_⟩
  · -- smoothness
    have hn2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => n p.2 :=
      (contDiff_cutoff _ _ _ _).comp contDiff_snd
    have hβs : ContDiff ℝ ∞ β :=
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).mul
        (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))
    have hν : ContDiff ℝ ∞ fun p : ℝ × ℝ => νp p.1 :=
      (contDiff_const.sub (contDiff_const.mul hβs)).comp contDiff_fst
    have hl : ContDiff ℝ ∞ fun p : ℝ × ℝ => lp p.1 :=
      (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)).comp contDiff_fst
    have hI : ContDiff ℝ ∞ fun p : ℝ × ℝ => interp γ₀ γ₁ a (lp p.1) p.2 :=
      (contDiff_interp h₀ h₁ hd₀ hd₁ a).comp (hl.prodMk contDiff_snd)
    exact ((contDiff_const.sub hn2).smul (contDiff_const.add (hν.smul (hI.sub contDiff_const)))).add
      (hn2.smul (h₀.comp contDiff_snd))
  · -- the curve at `0`
    intro t
    have e1 : νp 0 = 1 := by simp [hνp, hβ, Real.smoothTransition.zero]
    have e2 : lp 0 = 0 := by
      simp only [hlp]
      exact Real.smoothTransition.zero_of_nonpos (by norm_num)
    simp only [e1, e2, blend, interp_zero h₀]
    module
  · -- the curve at `1`
    intro t
    have e1 : νp 1 = 1 := by
      simp only [hνp, hβ]
      rw [Real.smoothTransition.zero_of_nonpos (x := 3 - 3 * 1) (by norm_num)]
      simp
    have e2 : lp 1 = 1 := by
      simp only [hlp]
      exact Real.smoothTransition.one_of_one_le (by norm_num)
    simp only [e1, e2, blend, interp_one h₀ h₁ hd₀ hd₁ ha heq]
    by_cases ht : t < a₁ ∨ b₁ < t
    · rw [heq t ht]
      module
    · rw [not_or, not_lt, not_lt] at ht
      have h0 : n t = 0 := cutoff_of_mem ha₂ hb₂ (by linarith [ht.1]) (by linarith [ht.2])
      rw [h0]
      module
  · -- outside `(a, b)`
    intro u t ht
    have h1 : n t = 1 := by
      rcases ht with ht | ht
      · exact cutoff_of_le ha₂ ht
      · exact cutoff_of_ge hb₂ ht
    simp only [blend, h1]
    module
  -- the parameters of the path are good
  have hgood : ∀ u ∈ Icc (0 : ℝ) 1,
      (∀ t, deriv (blend n C γ₀ (νp u) (interp γ₀ γ₁ a (lp u))) t ≠ 0) ∧
        ∀ t ∈ Icc a b, blend n C γ₀ (νp u) (interp γ₀ γ₁ a (lp u)) t ∈ U := by
    intro u hu
    refine blend_interp_good h₀ h₁ hd₀ hd₁ ha hab hb heq hU hm₀ hin hout hturn (hνpos u) (hνle u)
      ?_ ?_
    · intro t ht
      have hseg : ∀ x ∈ U, C + νp u • (x - C) ∈ U := by
        intro x hx
        have := hU hC hx (sub_nonneg.2 (hνle u)) (hνpos u).le (by ring)
        convert this using 1
        module
      rcases le_total u (1 / 3) with h3 | h3
      · have e2 : lp u = 0 := by
          simp only [hlp]
          exact Real.smoothTransition.zero_of_nonpos (by linarith)
        rw [e2, interp_zero h₀]
        exact hseg _ (hm₀ t ht)
      rcases le_total (2 / 3) u with h4 | h4
      · have e2 : lp u = 1 := by
          simp only [hlp]
          exact Real.smoothTransition.one_of_one_le (by linarith)
        rw [e2, interp_one h₀ h₁ hd₀ hd₁ ha heq]
        exact hseg _ (hm₁ t ht)
      · have e1 : νp u = μ := by
          simp only [hνp, hβ]
          rw [Real.smoothTransition.one_of_one_le (by linarith),
            Real.smoothTransition.one_of_one_le (by linarith)]
          ring
        rw [e1]
        apply hball
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos hμ0]
        have hl : lp u ∈ Icc (0 : ℝ) 1 :=
          ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
        exact (mul_le_mul_of_nonneg_left (hK' _ hl t ht) hμ0.le).trans_lt hμK
    · intro t ht
      rcases le_total u (1 / 3) with h3 | h3
      · have e2 : lp u = 0 := by
          simp only [hlp]
          exact Real.smoothTransition.zero_of_nonpos (by linarith)
        rw [e2, interp_zero h₀, sub_self, norm_zero, mul_zero]
        exact mul_nonneg (sub_nonneg.2 (hνle u)) (norm_nonneg _)
      rcases le_total (2 / 3) u with h4 | h4
      · have e2 : lp u = 1 := by
          simp only [hlp]
          exact Real.smoothTransition.one_of_one_le (by linarith)
        rw [e2, interp_one h₀ h₁ hd₀ hd₁ ha heq, heq b (Or.inr hb), sub_self, norm_zero, mul_zero]
        exact mul_nonneg (sub_nonneg.2 (hνle u)) (norm_nonneg _)
      · have e1 : νp u = μ := by
          simp only [hνp, hβ]
          rw [Real.smoothTransition.one_of_one_le (by linarith),
            Real.smoothTransition.one_of_one_le (by linarith)]
          ring
        rw [e1]
        have hl : lp u ∈ Icc (0 : ℝ) 1 :=
          ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
        have h5 : ‖interp γ₀ γ₁ a (lp u) b - γ₀ b‖ ≤ K + ‖γ₀ b - C‖ := by
          have h6 : interp γ₀ γ₁ a (lp u) b - γ₀ b =
              (interp γ₀ γ₁ a (lp u) b - C) - (γ₀ b - C) := by ring
          rw [h6]
          exact (norm_sub_le _ _).trans
            (add_le_add (hK' _ hl b (right_mem_Icc.2 hab')) (le_refl _))
        have h7 := hdle t ht
        calc μ * ‖interp γ₀ γ₁ a (lp u) b - γ₀ b‖ ≤ μ * (K + ‖γ₀ b - C‖) :=
              mul_le_mul_of_nonneg_left h5 hμ0.le
          _ ≤ d / 2 := hμd
          _ ≤ (1 - μ) * ‖γ₀ t - C‖ := by nlinarith
  exact ⟨fun u hu t ht => (hgood u hu).2 t ht, fun u hu t => (hgood u hu).1 t⟩

end Main

section Euclidean

/-- The imaginary part of the quotient of two vectors of the plane, seen as complex numbers, is
their determinant divided by the square of the norm of the denominator. -/
theorem im_div_eq_planeDet (v v' : EuclideanSpace ℝ (Fin 2)) :
    (Complex.orthonormalBasisOneI.repr.symm v' / Complex.orthonormalBasisOneI.repr.symm v).im =
      planeDet v v' / ‖v‖ ^ 2 := by
  rw [Complex.div_im, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Complex.normSq_apply]
  simp only [Complex.orthonormalBasisOneI_repr_symm_apply, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add, planeDet]
  ring

/-- The velocity of a plane curve seen as a complex curve. -/
theorem deriv_toComplex_comp {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (h : DifferentiableAt ℝ γ t) :
    deriv (fun s => Complex.orthonormalBasisOneI.repr.symm (γ s)) t =
      Complex.orthonormalBasisOneI.repr.symm (deriv γ t) :=
  ((Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t h.hasDerivAt).deriv

/-- The velocity of a complex curve seen as a plane curve. -/
theorem deriv_ofComplex_comp {γ : ℝ → ℂ} {t : ℝ} (h : DifferentiableAt ℝ γ t) :
    deriv (fun s => Complex.orthonormalBasisOneI.repr (γ s)) t =
      Complex.orthonormalBasisOneI.repr (deriv γ t) :=
  ((Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv :
    ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).hasFDerivAt.comp_hasDerivAt t h.hasDerivAt).deriv

/-- The rate of turning of the tangent of an immersed plane curve is continuous. -/
theorem continuous_planeDet_deriv_div {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (h : ContDiff ℝ ∞ γ)
    (hd : ∀ t, deriv γ t ≠ 0) :
    Continuous fun s => planeDet (deriv γ s) (deriv (deriv γ) s) / ‖deriv γ s‖ ^ 2 := by
  have c1 : Continuous (deriv γ) := h.continuous_deriv (by simp)
  have c2 : Continuous (deriv (deriv γ)) :=
    (contDiff_infty_iff_deriv.1 h).2.continuous_deriv (by simp)
  have p1 : ∀ i, Continuous fun s => deriv γ s i := fun i =>
    (EuclideanSpace.proj i).continuous.comp c1
  have p2 : ∀ i, Continuous fun s => deriv (deriv γ) s i := fun i =>
    (EuclideanSpace.proj i).continuous.comp c2
  unfold planeDet
  exact (((p1 0).mul (p2 1)).sub ((p1 1).mul (p2 0))).div (c1.norm.pow 2)
    fun s => pow_ne_zero 2 (norm_ne_zero_iff.2 (hd s))

variable {γ₀ γ₁ : ℝ → EuclideanSpace ℝ (Fin 2)} {a a₁ b₁ b : ℝ}
  {U : Set (EuclideanSpace ℝ (Fin 2))} {C : EuclideanSpace ℝ (Fin 2)}

/-- **Regular homotopy of plane arcs in a convex set.**  Let `γ₀` and `γ₁` be immersed curves in
the plane which agree outside the interval `[a₁, b₁]` and lie, for parameters in `[a, b]`, in a
convex open set `U`.  Suppose that `γ₀` moves towards a point `C` of `U` on `[a, a₁]` and away
from it on `[b₁, b]`, and that the tangents of the two curves turn by the same total angle over
`[a, b]`.  Then there is a smooth family of immersed curves from `γ₀` to `γ₁`, all equal to `γ₀`
outside `(a, b)` and all inside `U` on `[a, b]`. -/
theorem exists_regularHomotopy (h₀ : ContDiff ℝ ∞ γ₀) (h₁ : ContDiff ℝ ∞ γ₁)
    (hd₀ : ∀ t, deriv γ₀ t ≠ 0) (hd₁ : ∀ t, deriv γ₁ t ≠ 0)
    (ha : a < a₁) (hab : a₁ < b₁) (hb : b₁ < b)
    (heq : ∀ t, t < a₁ ∨ b₁ < t → γ₁ t = γ₀ t)
    (hU : Convex ℝ U) (hUo : IsOpen U) (hC : C ∈ U)
    (hm₀ : ∀ t ∈ Icc a b, γ₀ t ∈ U) (hm₁ : ∀ t ∈ Icc a b, γ₁ t ∈ U)
    (hin : ∀ t ∈ Icc a a₁, inner ℝ (γ₀ t - C) (deriv γ₀ t) < 0)
    (hout : ∀ t ∈ Icc b₁ b, 0 < inner ℝ (γ₀ t - C) (deriv γ₀ t))
    (hturn : ∫ t in a..b, planeDet (deriv γ₁ t) (deriv (deriv γ₁) t) / ‖deriv γ₁ t‖ ^ 2 =
      ∫ t in a..b, planeDet (deriv γ₀ t) (deriv (deriv γ₀) t) / ‖deriv γ₀ t‖ ^ 2) :
    ∃ Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2), ContDiff ℝ ∞ (Function.uncurry Γ) ∧
      (∀ t, Γ 0 t = γ₀ t) ∧ (∀ t, Γ 1 t = γ₁ t) ∧ (∀ u t, t ≤ a ∨ b ≤ t → Γ u t = γ₀ t) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc a b, Γ u t ∈ U) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, deriv (Γ u) t ≠ 0 := by
  set e : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr with he
  -- the complex curves
  have hc : ∀ {γ : ℝ → EuclideanSpace ℝ (Fin 2)}, ContDiff ℝ ∞ γ →
      ContDiff ℝ ∞ fun s => e.symm (γ s) := fun h => e.symm.contDiff.comp h
  have hdc : ∀ {γ : ℝ → EuclideanSpace ℝ (Fin 2)}, ContDiff ℝ ∞ γ →
      deriv (fun s => e.symm (γ s)) = fun s => e.symm (deriv γ s) := fun h =>
    funext fun t => deriv_toComplex_comp (h.differentiable (by simp) t)
  have hd : ∀ {γ : ℝ → EuclideanSpace ℝ (Fin 2)}, ContDiff ℝ ∞ γ → ContDiff ℝ ∞ (deriv γ) :=
    fun h => (contDiff_infty_iff_deriv.1 h).2
  have hddc : ∀ {γ : ℝ → EuclideanSpace ℝ (Fin 2)}, ContDiff ℝ ∞ γ →
      deriv (deriv fun s => e.symm (γ s)) = fun s => e.symm (deriv (deriv γ) s) := fun h => by
    rw [hdc h]
    exact hdc (hd h)
  have hne : ∀ {γ : ℝ → EuclideanSpace ℝ (Fin 2)}, ContDiff ℝ ∞ γ → (∀ t, deriv γ t ≠ 0) →
      ∀ t, deriv (fun s => e.symm (γ s)) t ≠ 0 := by
    intro γ h hγ t
    rw [hdc h]
    exact fun h0 => hγ t (e.symm.map_eq_zero_iff.1 h0)
  have heq' : ∀ t, t < a₁ ∨ b₁ < t → e.symm (γ₁ t) = e.symm (γ₀ t) := fun t ht => by
    rw [heq t ht]
  have hinner : ∀ t, inner ℝ (e.symm (γ₀ t) - e.symm C) (deriv (fun s => e.symm (γ₀ s)) t) =
      inner ℝ (γ₀ t - C) (deriv γ₀ t) := by
    intro t
    rw [hdc h₀, ← map_sub, LinearIsometryEquiv.inner_map_map]
  -- the turning hypothesis
  have hturn' : logRatio (fun s => e.symm (γ₀ s)) (fun s => e.symm (γ₁ s)) a b = 0 := by
    have hexp := exp_logRatio_mul (hc h₀) (hc h₁) (hne h₀ hd₀) (hne h₁ hd₁) ha heq' b
    have hb' : deriv (fun s => e.symm (γ₁ s)) b = deriv (fun s => e.symm (γ₀ s)) b :=
      deriv_eq_of_forall_eq ((isOpen_Iio (a := a₁)).union (isOpen_Ioi (a := b₁))) heq'
        (Or.inr hb)
    rw [hb'] at hexp
    have hexp1 : Complex.exp (logRatio (fun s => e.symm (γ₀ s)) (fun s => e.symm (γ₁ s)) a b) =
        1 := by
      have := hne h₀ hd₀ b
      exact mul_right_cancel₀ this (hexp.trans (one_mul _).symm)
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 hexp1
    have him : (logRatio (fun s => e.symm (γ₀ s)) (fun s => e.symm (γ₁ s)) a b).im = 0 := by
      unfold logRatio
      have hq := (contDiff_logRatio_integrand (hc h₀) (hc h₁) (hne h₀ hd₀)
        (hne h₁ hd₁)).continuous
      have h2 := (Complex.imCLM.intervalIntegral_comp_comm
        (hq.intervalIntegrable (μ := volume) a b)).symm
      simp only [Complex.imCLM_apply] at h2
      rw [h2]
      have h3 : ∀ s, (deriv (deriv fun s => e.symm (γ₁ s)) s / deriv (fun s => e.symm (γ₁ s)) s -
          deriv (deriv fun s => e.symm (γ₀ s)) s / deriv (fun s => e.symm (γ₀ s)) s).im =
          planeDet (deriv γ₁ s) (deriv (deriv γ₁) s) / ‖deriv γ₁ s‖ ^ 2 -
            planeDet (deriv γ₀ s) (deriv (deriv γ₀) s) / ‖deriv γ₀ s‖ ^ 2 := by
        intro s
        rw [Complex.sub_im, hddc h₁, hddc h₀, hdc h₁, hdc h₀]
        simp only [he, im_div_eq_planeDet]
      simp only [h3]
      rw [intervalIntegral.integral_sub
        ((continuous_planeDet_deriv_div h₁ hd₁).intervalIntegrable _ _)
        ((continuous_planeDet_deriv_div h₀ hd₀).intervalIntegrable _ _), hturn, sub_self]
    rw [hk] at him ⊢
    have hk0 : (k : ℝ) = 0 := by
      have : ((k : ℂ) * (2 * Real.pi * Complex.I)).im = k * (2 * Real.pi) := by simp
      rw [this] at him
      have hpi := Real.pi_pos
      rcases mul_eq_zero.1 him with h | h
      · exact h
      · linarith
    have : (k : ℂ) = 0 := by exact_mod_cast hk0
    rw [this, zero_mul]
  obtain ⟨Γ, hΓ, hΓ0, hΓ1, hΓout, hΓU, hΓd⟩ := exists_regularHomotopy_complex
    (U := e ⁻¹' U) (C := e.symm C) (hc h₀) (hc h₁) (hne h₀ hd₀) (hne h₁ hd₁) ha hab hb heq'
    (hU.linear_preimage e.toLinearEquiv.toLinearMap) (hUo.preimage e.continuous) (by simpa using hC)
    (fun t ht => by simpa using hm₀ t ht) (fun t ht => by simpa using hm₁ t ht)
    (fun t ht => by rw [hinner]; exact hin t ht) (fun t ht => by rw [hinner]; exact hout t ht)
    hturn'
  refine ⟨fun u t => e (Γ u t), e.contDiff.comp hΓ, fun t => by simp [hΓ0],
    fun t => by simp [hΓ1], fun u t ht => by simp [hΓout u t ht], fun u hu t ht => hΓU u hu t ht,
    fun u hu t => ?_⟩
  have hdiff : DifferentiableAt ℝ (Γ u) t := by
    have h1 : ContDiff ℝ ∞ (Γ u) := hΓ.comp (contDiff_const.prodMk contDiff_id)
    exact h1.differentiable (by simp) t
  rw [deriv_ofComplex_comp hdiff]
  exact fun h0 => hΓd u hu t (e.map_eq_zero_iff.1 h0)

end Euclidean

/-- **Periodization.**  A smooth family of functions of a real variable which vanish outside an
interval `[a, b]` shorter than `T` extends to a smooth family of `T`-periodic functions: the
new family agrees with the old one on the interval `(b - T, a + T)` round `[a, b]`, and on all
translates of this interval by multiples of `T`. -/
theorem exists_periodic_of_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Δ : ℝ × ℝ → E} (hΔ : ContDiff ℝ ∞ Δ) {a b T : ℝ} (hab : a ≤ b) (hT : b - a < T)
    (hsupp : ∀ u s, s ∉ Icc a b → Δ (u, s) = 0) :
    ∃ Δ' : ℝ × ℝ → E, ContDiff ℝ ∞ Δ' ∧ (∀ u t, Δ' (u, t + T) = Δ' (u, t)) ∧
      ∀ u t (k : ℤ), t + k * T ∈ Ioo (b - T) (a + T) → Δ' (u, t) = Δ (u, t + k * T) := by
  have hT0 : 0 < T := by linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (a + b - T) / 2 := ⟨_, rfl⟩
  have hca : c < a := by rw [hc]; linarith
  have hcb : b < c + T := by rw [hc]; linarith
  have heval : ∀ u t (k : ℤ), t + k * T ∈ Ioo (b - T) (a + T) →
      Δ (u, toIcoMod hT0 c t) = Δ (u, t + k * T) := by
    intro u t k hk
    have e1 : toIcoMod hT0 c t = toIcoMod hT0 c (t + k * T) := by
      rw [← zsmul_eq_mul, toIcoMod_add_zsmul]
    rw [e1]
    set s := t + k * T with hs
    rcases lt_or_ge s c with h1 | h1
    · have e2 : toIcoMod hT0 c s = s + T := by
        rw [← toIcoMod_add_right hT0 c s]
        exact (toIcoMod_eq_self hT0).2 ⟨by linarith [hk.1], by linarith⟩
      rw [e2, hsupp u (s + T) (fun h => by linarith [h.2, hk.1]),
        hsupp u s (fun h => by linarith [h.1])]
    · rcases lt_or_ge s (c + T) with h2 | h2
      · rw [(toIcoMod_eq_self hT0).2 ⟨h1, h2⟩]
      · have e2 : toIcoMod hT0 c s = s - T := by
          have := toIcoMod_add_right hT0 c (s - T)
          rw [sub_add_cancel] at this
          rw [this]
          exact (toIcoMod_eq_self hT0).2 ⟨by linarith, by linarith [hk.2]⟩
        rw [e2, hsupp u (s - T) (fun h => by linarith [h.1, hk.2]),
          hsupp u s (fun h => by linarith [h.2])]
  refine ⟨fun p => Δ (p.1, toIcoMod hT0 c p.2), ?_, fun u t => ?_, heval⟩
  · rw [contDiff_iff_contDiffAt]
    rintro ⟨u₀, t₀⟩
    have hmem := toIcoMod_mem_Ico hT0 c t₀
    have hk₀ : t₀ + (-toIcoDiv hT0 c t₀ : ℤ) * T ∈ Ioo (b - T) (a + T) := by
      have : t₀ + (-toIcoDiv hT0 c t₀ : ℤ) * T = toIcoMod hT0 c t₀ := by
        rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
        push_cast
        ring
      rw [this]
      exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have hsmooth : ContDiff ℝ ∞ fun p : ℝ × ℝ => Δ (p.1, p.2 + (-toIcoDiv hT0 c t₀ : ℤ) * T) :=
      hΔ.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const))
    refine hsmooth.contDiffAt.congr_of_eventuallyEq ?_
    have hopen : IsOpen {p : ℝ × ℝ | p.2 + (-toIcoDiv hT0 c t₀ : ℤ) * T ∈ Ioo (b - T) (a + T)} :=
      isOpen_Ioo.preimage (continuous_snd.add continuous_const)
    filter_upwards [hopen.mem_nhds hk₀] with p hp
    exact heval p.1 p.2 _ hp
  · show Δ (u, toIcoMod hT0 c (t + T)) = Δ (u, toIcoMod hT0 c t)
    rw [toIcoMod_add_right]

end RegularHomotopy

end Diagram
