/-
A framing of the saddle between two parallels that begins as the framing of the cable.
-/
import Canon.Lasagna.SphereProduct.Proofs.Exchange.CoverMovie

/-!
# Framing the saddle of two parallels

The framing of the cable is the direction of the imaginary axis in the discs.  On the double cover
the equation changes along it by opposite amounts at the two parallels; turned gradually from the
one to the other, this amount vanishes nowhere, and there is a field along which the equation
changes by it, up to a positive factor.

## Main definitions

* `Lasagna.coverField i G`: the field.

## Main results

* `Lasagna.IsRestedCover.fderiv_coverField_ne_zero`: the equations do not stand still along it.
* `Lasagna.IsRestedCover.coverField_zero`: at the beginning it is the framing of the cable.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Lasagna

variable {n : ℕ} {q : Fin n → ℕ} {i : Fin n} {G : ℝ × ℝ → ℂ}

/-- A real combination of two complex numbers, the coefficients by Cramer's rule. -/
def cramer (a b w : ℂ) : ℝ × ℝ := (w.re * b.im - w.im * b.re, a.re * w.im - a.im * w.re)

/-- Cramer's rule. -/
theorem cramer_spec (a b w : ℂ) :
    ((cramer a b w).1 : ℂ) * a + (cramer a b w).2 * b = ((a.re * b.im - a.im * b.re : ℝ) : ℂ) * w :=
  Complex.ext (by simp [cramer]; ring) (by simp [cramer]; ring)

/-- The derivative of the cover in the time. -/
def timeDeriv (G : ℝ × ℝ → ℂ) (p : ℝ × ℝ × ℂ) : ℂ := fderiv ℝ G (p.1, p.2.1) (1, 0)

/-- The derivative of the cover in the angle. -/
def angleDeriv (G : ℝ × ℝ → ℂ) (p : ℝ × ℝ × ℂ) : ℂ := fderiv ℝ G (p.1, p.2.1) (0, 1)

/-- The determinant of the differential of the cover. -/
def coverDet (G : ℝ × ℝ → ℂ) (p : ℝ × ℝ × ℂ) : ℝ :=
  (timeDeriv G p).re * (angleDeriv G p).im - (timeDeriv G p).im * (angleDeriv G p).re

/-- A nowhere vanishing function of the disc, opposite at the places of the two parallels. -/
def coverTurn (z : ℂ) : ℂ :=
  6 * Complex.I * Complex.exp ((Real.pi * (4 - 6 * z.re) : ℝ) * Complex.I)

/-- **The field** that frames the saddle. -/
def coverField (i : Fin n) (G : ℝ × ℝ → ℂ) (j : Fin n) (p : ℝ × ℝ × ℂ) : ℝ × ℝ × ℂ :=
  if j = i then
    ((cramer (timeDeriv G p) (angleDeriv G p) (-(coverDet G p * coverTurn p.2.2))).1,
      (cramer (timeDeriv G p) (angleDeriv G p) (-(coverDet G p * coverTurn p.2.2))).2,
      starRingEnd ℂ (2 * (p.2.2 - 7 / 12)) * coverTurn p.2.2)
  else (0, 0, Complex.I)

/-- It vanishes nowhere. -/
theorem coverTurn_ne_zero (z : ℂ) : coverTurn z ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (Complex.exp_ne_zero _)

/-- The field is smooth. -/
theorem IsRestedCover.contDiff_coverField (hG : IsRestedCover G) (j : Fin n) :
    ContDiff ℝ ∞ (coverField i G j) := by
  by_cases hj : j = i
  · have hd : ∀ u, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => fderiv ℝ G (p.1, p.2.1) u := fun u =>
      ((hG.contDiff.fderiv_right (m := ∞) (by simp)).comp
        (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).clm_apply contDiff_const
    have hre : ∀ {f : ℝ × ℝ × ℂ → ℂ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun p => (f p).re :=
      fun h => Complex.reCLM.contDiff.comp h
    have him : ∀ {f : ℝ × ℝ × ℂ → ℂ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun p => (f p).im :=
      fun h => Complex.imCLM.contDiff.comp h
    have ht : ContDiff ℝ ∞ (timeDeriv G) := hd _
    have ha : ContDiff ℝ ∞ (angleDeriv G) := hd _
    have hz : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => p.2.2 := contDiff_snd.comp contDiff_snd
    have hh : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => coverTurn p.2.2 :=
      contDiff_const.mul (((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
        (contDiff_const.sub (contDiff_const.mul (hre hz))))).mul contDiff_const).cexp)
    have hD : ContDiff ℝ ∞ fun p => (coverDet G p : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (((hre ht).mul (him ha)).sub ((him ht).mul (hre ha)))
    have hw := (hD.mul hh).neg
    simp only [funext fun p => show coverField i G j p = _ from if_pos hj]
    exact (((hre hw).mul (him ha)).sub ((him hw).mul (hre ha))).prodMk
      ((((hre ht).mul (him hw)).sub ((him ht).mul (hre hw))).prodMk
        ((Complex.conjCLE.contDiff.comp (contDiff_const.mul (hz.sub contDiff_const))).mul hh))
  · simp only [funext fun p => show coverField i G j p = _ from if_neg hj]
    exact contDiff_const

/-- The field is periodic. -/
theorem IsRestedCover.periodic_coverField (hG : IsRestedCover G) (j : Fin n) (t θ : ℝ) (z : ℂ) :
    coverField i G j (t, θ + 2 * Real.pi, z) = coverField i G j (t, θ, z) := by
  have h : fderiv ℝ G (t, θ + 2 * Real.pi) = fderiv ℝ G (t, θ) := by
    have e : (fun p : ℝ × ℝ => G (p + (0, 2 * Real.pi))) = G := funext fun p => by
      show G (p.1 + 0, p.2 + 2 * Real.pi) = G (p.1, p.2)
      rw [add_zero, hG.periodic]
    conv_rhs => rw [← e, fderiv_comp_add_right]
    simp
  simp only [coverField, timeDeriv, angleDeriv, coverDet, h]

/-- **The equations do not stand still along the field** at their zeros. -/
theorem IsRestedCover.fderiv_coverField_ne_zero (hG : IsRestedCover G) (j : Fin n)
    {p : ℝ × ℝ × ℂ} (hp : coverMovie q i G j p = 0) :
    fderiv ℝ (coverMovie q i G j) p (coverField i G j p) ≠ 0 := by
  by_cases hj : j = i
  · subst hj
    obtain ⟨D, hD, hDu⟩ := hasFDerivAt_cover (q := q) (i := j) hG.contDiff p
    have hlin : ∀ a b : ℝ, fderiv ℝ G (p.1, p.2.1) (a, b) =
        a * timeDeriv G p + b * angleDeriv G p := fun a b => by
      rw [timeDeriv, angleDeriv, ← Complex.real_smul, ← Complex.real_smul, ← map_smul, ← map_smul,
        ← map_add]
      simp
    have e : fderiv ℝ (coverMovie q j G j) p (coverField j G j p) =
        ((Complex.normSq (2 * (p.2.2 - 7 / 12)) + coverDet G p ^ 2 : ℝ) : ℂ) *
          coverTurn p.2.2 := by
      rw [hD.fderiv, hDu, coverField, if_pos rfl, hlin, cramer_spec, Complex.ofReal_add,
        Complex.normSq_eq_conj_mul_self, Complex.ofReal_pow]
      change _ - ((coverDet G p : ℝ) : ℂ) * _ = _
      ring
    rw [e]
    refine mul_ne_zero (Complex.ofReal_ne_zero.2 fun h => ?_) (coverTurn_ne_zero _)
    have h1 : Complex.normSq (2 * (p.2.2 - 7 / 12)) = 0 := by
      nlinarith [Complex.normSq_nonneg (2 * (p.2.2 - 7 / 12)), sq_nonneg (coverDet G p)]
    have h2 : coverDet G p = 0 := by
      rw [h1, zero_add] at h
      exact pow_eq_zero_iff two_ne_zero |>.1 h
    have hz : p.2.2 - 7 / 12 = 0 := by simpa using h1
    have h0 : G (p.1, p.2.1) = 0 := by
      have h := (if_pos rfl).symm.trans hp
      rwa [hz, zero_pow two_ne_zero, zero_sub, neg_eq_zero] at h
    obtain ⟨u, hu⟩ := hG.regular _ h0 1
    obtain ⟨v, hv⟩ := hG.regular _ h0 Complex.I
    rw [← Prod.mk.eta (p := u), hlin] at hu
    rw [← Prod.mk.eta (p := v), hlin] at hv
    have hu1 := congrArg Complex.re hu
    have hu2 := congrArg Complex.im hu
    have hv1 := congrArg Complex.re hv
    have hv2 := congrArg Complex.im hv
    simp at hu1 hu2 hv1 hv2
    unfold coverDet at h2
    have : (u.1 * v.2 - u.2 * v.1) * ((timeDeriv G p).re * (angleDeriv G p).im -
        (timeDeriv G p).im * (angleDeriv G p).re) = 1 := by
      have := congrArg₂ (· * ·) hu1 hv2
      have h' := congrArg₂ (· * ·) hu2 hv1
      linear_combination this - h'
    rw [h2, mul_zero] at this
    exact zero_ne_one this
  · obtain ⟨κ, hκ, D, hD, hDu⟩ := hasFDerivAt_standing hj hp
    rw [hD.fderiv, hDu, coverField, if_neg hj]
    exact mul_ne_zero hκ Complex.I_ne_zero

/-- The cover stands still at the ends. -/
theorem IsRestedCover.timeDeriv_eq_zero (hG : IsRestedCover G) {p : ℝ × ℝ × ℂ}
    (hp : p.1 = 0 ∨ p.1 = 1) : timeDeriv G p = 0 := by
  obtain ⟨δ, hδ, hrest⟩ := hG.rest
  have hd := ((hG.contDiff.differentiable (by simp) (p.1, p.2.1)).hasFDerivAt).comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2.1))
  have hev : (fun t => G (t, p.2.1)) =ᶠ[𝓝 p.1] fun _ => G (p.1, p.2.1) := by
    rcases hp with h | h
    · filter_upwards [gt_mem_nhds (show p.1 < δ by linarith)] with t ht
      rw [(hrest t _).1 ht.le, (hrest p.1 _).1 (by linarith)]
    · filter_upwards [lt_mem_nhds (show 1 - δ < p.1 by linarith)] with t ht
      rw [(hrest t _).2 ht.le, (hrest p.1 _).2 (by linarith)]
  exact hd.deriv.symm.trans (hev.deriv_eq.trans (deriv_const _ _))

/-- At the ends the field keeps the time. -/
theorem IsRestedCover.coverField_fst (hG : IsRestedCover G) (j : Fin n) {p : ℝ × ℝ × ℂ}
    (hp : p.1 = 0 ∨ p.1 = 1) : (coverField i G j p).1 = 0 := by
  by_cases hj : j = i
  · simp [coverField, hj, cramer, coverDet, hG.timeDeriv_eq_zero hp]
  · simp [coverField, hj]

/-- **At the beginning the field is the framing of the cable.** -/
theorem IsRestedCover.coverField_zero (hG : IsRestedCover G) (j : Fin n) (θ : ℝ) {z : ℂ}
    (hz : j = i → z = copyRadius 0 ∨ z = copyRadius 1) :
    coverField i G j (0, θ, z) = (0, 0, Complex.I) := by
  by_cases hj : j = i
  · have h := hG.timeDeriv_eq_zero (p := (0, θ, z)) (.inl rfl)
    have h' : coverDet G (0, θ, z) = 0 := by simp [coverDet, h]
    rw [coverField, if_pos hj, h']
    refine Prod.ext (by simp [cramer]) (Prod.ext (by simp [cramer]) ?_)
    rcases hz hj with rfl | rfl
    · have e : Complex.exp ((Real.pi * (4 - 6 * ((copyRadius 0 : ℝ) : ℂ).re) : ℝ) * Complex.I) =
          -1 := by
        rw [Complex.ofReal_re, show (4 - 6 * copyRadius 0 : ℝ) = 1 by norm_num [copyRadius],
          mul_one, Complex.exp_pi_mul_I]
      simp only [coverTurn, e]
      norm_num [copyRadius]
      rw [map_ofNat, inv_mul_cancel_left₀ (by norm_num)]
    · have e : Complex.exp ((Real.pi * (4 - 6 * ((copyRadius 1 : ℝ) : ℂ).re) : ℝ) * Complex.I) =
          1 := by
        rw [Complex.ofReal_re, show (4 - 6 * copyRadius 1 : ℝ) = 0 by norm_num [copyRadius]]
        simp
      simp only [coverTurn, e]
      norm_num [copyRadius]
      rw [map_ofNat, inv_mul_cancel_left₀ (by norm_num)]
  · simp [coverField, hj]

end Lasagna

end
