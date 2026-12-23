/-
A periodic linear equation in a turning frame is nondegenerate.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Loops
import Canon.Lemmas.EmbeddedContact.Flat.Framed
import Canon.Lemmas.EmbeddedContact.Nearby.NormalBox
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# A linear equation in a turning frame

If `w' = i B w` has no periodic solutions, then neither has the equation for `h` with `w = u h`,
where `u` is a periodic function with values in the unit circle.

## Main results

* `EmbeddedContact.I_mul_deriv_add_framedLoop`: the operator for `h`.
* `EmbeddedContact.isNondegeneratePotential_framedLoop`,
  `EmbeddedContact.isNondegeneratePotential_framedLoop_one`: the equation for `h`.
-/

open Complex EmbeddedContact.Ends EmbeddedContact.Flat FarFloer.Taubes Function
open scoped ComplexConjugate ContDiff RealInnerProductSpace

noncomputable section

namespace EmbeddedContact

theorem framedLoop_apply (c θ : ℝ) (u : ℝ → ℂ) (B : ℝ → ℂ →L[ℝ] ℂ) (t : ℝ) (w : ℂ) :
    framedLoop c θ u B t w =
    c * (conj (u t) * B (c * t + θ) (u t * w)) + I * conj (u t) * deriv u t * w := by
  simp [framedLoop]

variable {u : ℝ → ℂ}

theorem contDiff_framedLoop {B : ℝ → ℂ →L[ℝ] ℂ} (hu : ContDiff ℝ ∞ u) (hB : ContDiff ℝ ∞ B)
    (c θ : ℝ) : ContDiff ℝ ∞ (framedLoop c θ u B) := by
  have h2 : ContDiff ℝ ∞ fun t => B (c * t + θ) :=
    hB.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  have h3 : ContDiff ℝ ∞ fun t => conj (u t) := conjCLE.contDiff.comp hu
  have h4 : ContDiff ℝ ∞ (deriv u) := (contDiff_infty_iff_deriv.1 hu).2
  have h5 : ContDiff ℝ ∞ fun t => u t • ContinuousLinearMap.id ℝ ℂ := hu.smul contDiff_const
  have h6 : ContDiff ℝ ∞ fun t => (I * conj (u t) * deriv u t) • ContinuousLinearMap.id ℝ ℂ :=
    ((contDiff_const.mul h3).mul h4).smul contDiff_const
  exact ((h3.smul (h2.clm_comp h5)).const_smul c).add h6

theorem periodic_framedLoop {c : ℝ} {B : ℝ → ℂ →L[ℝ] ℂ} (hu : Periodic u 1) (hB : Periodic B c)
    (θ : ℝ) : Periodic (framedLoop c θ u B) 1 := fun t => by
  have h2 : deriv u (t + 1) = deriv u t := by
    rw [← deriv_comp_add_const, funext hu]
  have h3 : B (c * (t + 1) + θ) = B (c * t + θ) := by
    rw [← hB (c * t + θ)]
    ring_nf
  rw [framedLoop, framedLoop, hu t, h2, h3]

/-- The derivative of a function with values in the unit circle. -/
private theorem conj_deriv_mul_add (hu : Differentiable ℝ u) (h1 : ∀ t, ‖u t‖ = 1) (t : ℝ) :
    conj (deriv u t) * u t + conj (u t) * deriv u t = 0 := by
  have h2 := (conjCLE.hasFDerivAt.comp_hasDerivAt t (hu t).hasDerivAt).fun_mul (hu t).hasDerivAt
  have h3 := h2.unique ((hasDerivAt_const t (1 : ℂ)).congr_of_eventuallyEq (.of_forall fun t => by
    simp [conj_mul', h1]))
  simpa using h3

/-- The linear operator in a turning frame. -/
theorem I_mul_deriv_add_framedLoop (hu : Differentiable ℝ u) (h1 : ∀ t, ‖u t‖ = 1) {f : ℝ → ℂ}
    (hf : Differentiable ℝ f) (B : ℝ → ℂ →L[ℝ] ℂ) (θ t : ℝ) :
    I * deriv (fun t => conj (u t) * f (t + θ)) t +
      framedLoop 1 θ u B t (conj (u t) * f (t + θ)) =
    conj (u t) * (I * deriv f (t + θ) + B (t + θ) (f (t + θ))) := by
  have h2 : HasDerivAt (fun t => conj (u t) * f (t + θ))
      (conj (deriv u t) * f (t + θ) + conj (u t) * deriv f (t + θ)) t :=
    (conjCLE.hasFDerivAt.comp_hasDerivAt t (hu t).hasDerivAt).mul
      ((hf (t + θ)).hasDerivAt.comp_add_const t θ)
  have h3 : conj (u t) * u t = 1 := by simp [conj_mul', h1]
  have h4 : u t * (conj (u t) * f (t + θ)) = f (t + θ) := by linear_combination f (t + θ) * h3
  rw [h2.deriv, framedLoop_apply, h4, one_mul, ofReal_one]
  linear_combination I * conj (u t) * f (t + θ) * conj_deriv_mul_add hu h1 t -
    I * conj (deriv u t) * f (t + θ) * h3

/-- **A periodic linear equation in a turning frame.** -/
private theorem isNondegeneratePotential_of_periodic {c : ℝ} (hc : 0 < c) {B : ℝ → ℂ →L[ℝ] ℂ}
    (hB : ContDiff ℝ ∞ B) (hBp : Periodic B c) (hBi : ∀ t v w, ⟪B t v, w⟫ = ⟪v, B t w⟫)
    (hB0 : ∀ w : ℝ → ℂ, (∀ t, HasDerivAt w (I * B t (w t)) t) → Periodic w c → w = 0) (θ : ℝ)
    (hu : ContDiff ℝ ∞ u) (hp : Periodic u 1) (h1 : ∀ t, ‖u t‖ = 1) :
    IsSymmetricLoop (framedLoop c θ u B) ∧ IsNondegeneratePotential (framedLoop c θ u B) := by
  have hd (t : ℝ) : HasDerivAt u (deriv u t) t := (hu.differentiable (by simp) t).hasDerivAt
  have hu1 (t : ℝ) : conj (u t) * u t = 1 := by
    rw [conj_mul', h1]
    simp
  have hu2 := conj_deriv_mul_add (hu.differentiable (by simp)) h1
  refine ⟨⟨contDiff_framedLoop hu hB c θ, periodic_framedLoop hp hBp θ, fun t v w => ?_⟩,
    fun ξ hξ hξp h => ?_⟩
  · have h2 := hBi (c * t + θ) (u t * v) (u t * w)
    have h3 : conj (I * conj (u t) * deriv u t) = I * conj (u t) * deriv u t := by
      simp only [map_mul, conj_I, conj_conj]
      linear_combination -I * hu2 t
    rw [framedLoop_apply, framedLoop_apply]
    generalize B (c * t + θ) (u t * v) = x at h2
    generalize B (c * t + θ) (u t * w) = y at h2
    generalize I * conj (u t) * deriv u t = r at h3
    have h4 : w * conj (c * (conj (u t) * x) + r * v) =
        c * (u t * w * conj x) + r * (w * conj v) := by
      simp only [map_add, map_mul, conj_conj, conj_ofReal, h3]
      ring
    have h5 : (c * (conj (u t) * y) + r * w) * conj v =
        c * (y * conj (u t * v)) + r * (w * conj v) := by
      rw [map_mul]
      ring
    rw [Complex.inner, Complex.inner] at h2 ⊢
    rw [h4, h5, add_re, add_re, re_ofReal_mul, re_ofReal_mul, h2]
  · have h2 (t : ℝ) : HasDerivAt (fun t => u t * ξ t)
        (I * (c * B (c * t + θ) (u t * ξ t))) t := by
      refine ((hd t).fun_mul (hξ t).hasDerivAt).congr_deriv ?_
      have h3 := h t
      rw [framedLoop_apply] at h3
      linear_combination (-I * u t) * h3 + (u t * deriv ξ t + deriv u t * ξ t) * I_mul_I +
        (I * (c * B (c * t + θ) (u t * ξ t)) + I * I * deriv u t * ξ t) * hu1 t
    have h3 := hB0 (fun s => u ((s - θ) / c) * ξ ((s - θ) / c)) (fun s => ?_)
      fun s => ?_
    · refine funext fun t => ?_
      have h4 := congrFun h3 (c * t + θ)
      simp only [add_sub_cancel_right, mul_div_cancel_left₀ t hc.ne'] at h4
      exact (mul_eq_zero.1 h4).resolve_left (norm_ne_zero_iff.1 (by simp [h1]))
    · have h4 : HasDerivAt (fun s => (s - θ) / c) (1 / c) s :=
        ((hasDerivAt_id s).sub_const θ).div_const c
      refine ((h2 ((s - θ) / c)).scomp s h4).congr_deriv ?_
      have h5 : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
      rw [mul_div_cancel₀ _ hc.ne', sub_add_cancel, real_smul, ofReal_div, ofReal_one]
      field_simp
    · have h4 : (s + c - θ) / c = (s - θ) / c + 1 := by field_simp; exact add_sub_right_comm _ _ _
      simp only [h4, hp _, hξp _]

/-- **The linear equation over a closed orbit** in a turning frame, along `m` periods. -/
theorem isNondegeneratePotential_framedLoop {τ : ℝ} (hτ : 0 < τ) {B : ℝ → ℂ →L[ℝ] ℂ}
    (hB : IsNondegenerateLoop τ B) {m : ℕ} (hm : 0 < m) (θ : ℝ) (hu : ContDiff ℝ ∞ u)
    (hp : Periodic u 1) (h1 : ∀ t, ‖u t‖ = 1) : IsSymmetricLoop (framedLoop (m * τ) θ u B) ∧
      IsNondegeneratePotential (framedLoop (m * τ) θ u B) :=
  isNondegeneratePotential_of_periodic (by positivity) hB.contDiff (hB.periodic.nat_mul m)
    hB.inner_right (hB.eq_zero m hm) θ hu hp h1

/-- **Nondegenerate loops** in a turning frame. -/
theorem isNondegeneratePotential_framedLoop_one {B : ℝ → ℂ →L[ℝ] ℂ} (hB : IsSymmetricLoop B)
    (hB0 : IsNondegeneratePotential B) (θ : ℝ) (hu : ContDiff ℝ ∞ u) (hp : Periodic u 1)
    (h1 : ∀ t, ‖u t‖ = 1) :
    IsSymmetricLoop (framedLoop 1 θ u B) ∧ IsNondegeneratePotential (framedLoop 1 θ u B) :=
  isNondegeneratePotential_of_periodic one_pos hB.contDiff hB.periodic hB.inner_apply
    (fun w hw hwp => hB0 w (fun t => (hw t).differentiableAt) hwp fun t => by
      rw [(hw t).deriv, ← mul_assoc, I_mul_I, neg_one_mul, neg_add_cancel]) θ hu hp h1

end EmbeddedContact
