/-
The Beltrami coefficient of a linear complex structure of the plane.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Wirtinger
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Structures and their coefficients

A real linear map `T` of the plane with square `-1` that turns positively is `i` conjugated by a
map whose conjugate derivative is `μ` times its derivative, with `|μ| < 1`.  A map solving the
Beltrami equation of `μ` turns curves for `T` into holomorphic maps.

## Main definitions

* `Complex.beltrami`: the coefficient.

## Main results

* `Complex.norm_beltrami_lt_one`.
* `Complex.fderiv_apply_structure`: solutions are complex linear for the structure.
* `Complex.differentiableAt_comp_curve`: solutions turn curves into holomorphic maps.
-/

open StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace Complex

/-- The part of a real linear map commuting with `i`. -/
def linearPart (T : ℂ →L[ℝ] ℂ) : ℂ := (T 1 - I * T I) / 2

/-- The part of a real linear map anticommuting with `i`. -/
def conjPart (T : ℂ →L[ℝ] ℂ) : ℂ := (T 1 + I * T I) / 2

/-- The two parts make up the map. -/
theorem apply_eq_parts (T : ℂ →L[ℝ] ℂ) (v : ℂ) :
    T v = linearPart T * v + conjPart T * conj v := by
  have hv : v = v.re • (1 : ℂ) + v.im • I := by simp [Complex.real_smul, Complex.re_add_im]
  conv_lhs => rw [hv, map_add, map_smul, map_smul]
  simp only [linearPart, conjPart, Complex.real_smul]
  conv_rhs => rw [← Complex.re_add_im v]
  simp only [map_add, map_mul, conj_ofReal, conj_I]
  linear_combination ((v.im : ℂ) * T I) * I_mul_I

/-- The coefficient of a structure. -/
def beltrami (T : ℂ →L[ℝ] ℂ) : ℂ := conjPart T / (linearPart T + I)

/-- The standard structure has coefficient zero. -/
theorem beltrami_of_forall_eq {T : ℂ →L[ℝ] ℂ} (h : ∀ v, T v = I * v) : beltrami T = 0 := by
  simp [beltrami, conjPart, h]

variable {T : ℂ →L[ℝ] ℂ} (hsq : ∀ v, T (T v) = -v) (hpos : ∀ v ≠ 0, 0 < (conj v * T v).im)
include hsq hpos

/-- The linear part is `i` times a number `a` with `a ^ 2 = 1 + |conjPart T| ^ 2`. -/
theorem exists_linearPart_eq :
    ∃ a : ℝ, 0 < a ∧ linearPart T = a * I ∧ a ^ 2 = 1 + normSq (conjPart T) := by
  set α := linearPart T
  set β := conjPart T
  have h1 := hsq 1
  have h2 := hsq I
  simp only [apply_eq_parts T, map_add, map_mul, map_one, map_neg, conj_I, neg_neg] at h1 h2
  have e1 : α ^ 2 + β * conj β = -1 := by
    have h3 : α * (α - β) + β * (-conj α + conj β) = -1 := by
      refine mul_right_cancel₀ I_ne_zero ?_
      linear_combination h2
    linear_combination (h1 + h3) / 2
  have p1 := hpos 1 one_ne_zero
  have p2 := hpos I I_ne_zero
  rw [apply_eq_parts T] at p1 p2
  simp only [map_one, mul_one, one_mul, add_im] at p1
  have p2' : 0 < α.im - β.im := by
    have h : conj I * (α * I + β * conj I) = α - β := by
      rw [conj_I]
      linear_combination (-α + β) * I_mul_I
    rw [h, sub_im] at p2
    exact p2
  have hp : 0 < α.im := by linarith
  have hnb : β * conj β = (normSq β : ℂ) := mul_conj β
  rw [hnb] at e1
  have hre : α.re = 0 := by
    have := congrArg Complex.im e1
    simp [pow_two] at this
    rcases mul_eq_zero.1 (show α.re * α.im = 0 by linarith) with h | h
    · exact h
    · exact absurd h hp.ne'
  refine ⟨α.im, hp, Complex.ext (by simp [hre]) (by simp), ?_⟩
  have := congrArg Complex.re e1
  simp [pow_two, hre] at this
  nlinarith

/-- The denominator of the coefficient is not zero. -/
theorem linearPart_add_I_ne_zero : linearPart T + I ≠ 0 := by
  obtain ⟨a, ha, hα, -⟩ := exists_linearPart_eq hsq hpos
  rw [hα]
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

/-- The coefficient is in the unit disc. -/
theorem norm_beltrami_lt_one : ‖beltrami T‖ < 1 := by
  obtain ⟨a, ha, hα, ha2⟩ := exists_linearPart_eq hsq hpos
  rw [beltrami, hα, show (a : ℂ) * I + I = ((a + 1 : ℝ) : ℂ) * I by push_cast; ring, norm_div,
    norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < a + 1),
    div_lt_one (by linarith : 0 < a + 1)]
  nlinarith [norm_nonneg (conjPart T), normSq_eq_norm_sq (conjPart T)]

/-- The coefficient depends smoothly on the structure. -/
theorem contDiffAt_beltrami : ContDiffAt ℝ ∞ beltrami T := by
  have hev : ∀ v : ℂ, ContDiff ℝ ∞ fun S : ℂ →L[ℝ] ℂ => S v := fun v =>
    (ContinuousLinearMap.apply ℝ ℂ v).contDiff
  have hnum : ContDiff ℝ ∞ conjPart := by
    unfold conjPart
    exact ((hev 1).add (contDiff_const.mul (hev I))).div_const 2
  have hden : ContDiff ℝ ∞ fun S => linearPart S + I := by
    unfold linearPart
    exact (((hev 1).sub (contDiff_const.mul (hev I))).div_const 2).add contDiff_const
  exact (hnum.contDiffAt.mul (hden.contDiffAt.inv (linearPart_add_I_ne_zero hsq hpos))
    ).congr_of_eventuallyEq (.of_forall fun S => div_eq_mul_inv _ _)

/-- Solutions of the Beltrami equation of the coefficient are complex linear for the structure. -/
theorem fderiv_apply_structure {e : ℂ → ℂ} {z : ℂ}
    (he : wirtingerBar e z = beltrami T * wirtinger e z) (v : ℂ) :
    fderiv ℝ e z (T v) = I * fderiv ℝ e z v := by
  obtain ⟨a, ha, hα, ha2⟩ := exists_linearPart_eq hsq hpos
  have hne : (a : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : a + 1 ≠ 0)
  have hnb : conjPart T * conj (conjPart T) = (a : ℂ) ^ 2 - 1 := by
    rw [mul_conj, ← ofReal_pow, ha2]
    push_cast
    ring
  have hμ : beltrami T = -I * conjPart T / (a + 1) := by
    rw [beltrami, hα, show (a : ℂ) * I + I = (a + 1) * I by ring]
    field_simp
    linear_combination conjPart T * I_mul_I
  rw [fderiv_apply_eq e z (T v), fderiv_apply_eq e z v, he, apply_eq_parts T v, hα, hμ]
  simp only [map_add, map_mul, conj_ofReal, conj_I, conj_conj]
  field_simp
  linear_combination (-I * wirtinger e z * v) * hnb +
    ((a : ℂ) * wirtinger e z * conjPart T * conj v) * I_mul_I +
    (wirtinger e z * conj v * conjPart T) * I_mul_I

/-- **Solutions turn curves into holomorphic maps.** -/
theorem differentiableAt_comp_curve {e F : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℝ F z)
    (hd : DifferentiableAt ℝ e (F z)) (he : wirtingerBar e (F z) = beltrami T * wirtinger e (F z))
    (heq : fderiv ℝ F z I = T (fderiv ℝ F z 1)) : DifferentiableAt ℂ (e ∘ F) z := by
  rw [differentiableAt_complex_iff_differentiableAt_real]
  refine ⟨hd.comp z hF, ?_⟩
  rw [fderiv_comp z hd hF]
  show fderiv ℝ e (F z) (fderiv ℝ F z I) = I • fderiv ℝ e (F z) (fderiv ℝ F z 1)
  rw [heq, fderiv_apply_structure hsq hpos he, smul_eq_mul]

end Complex
