/-
Logarithmic polar coordinates around a puncture of the plane.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Logarithmic polar coordinates

`polarMap z₀ κ θ₀ (s, t)` is the point at distance `e ^ (-κ t)` from `z₀` in the direction
`κ s + θ₀`.  It maps the rectangle `[0, 1] × [a, ∞)` onto a punctured disc about `z₀` for
`κ = 2 π`, and onto the halves of one on the two sides of the vertical line through `z₀` for
`κ = π` and `θ₀ = ∓ π / 2`.  It is conformal, so it turns a solution of `u_x + A u_y = 0` into a
solution of `w_t = A w_s`.
-/

open Set
open scoped Real

namespace FloerAnalysis

/-- The point at distance `e ^ (-κ t)` from `z₀` in the direction `κ s + θ₀`. -/
noncomputable def polarMap (z₀ : ℝ × ℝ) (κ θ₀ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (z₀.1 + Real.exp (-κ * p.2) * Real.cos (κ * p.1 + θ₀),
    z₀.2 + Real.exp (-κ * p.2) * Real.sin (κ * p.1 + θ₀))

/-- The derivative of `polarMap` in `s`. -/
noncomputable def polarVelocity (κ θ₀ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-(κ * Real.exp (-κ * p.2) * Real.sin (κ * p.1 + θ₀)),
    κ * Real.exp (-κ * p.2) * Real.cos (κ * p.1 + θ₀))

variable {z₀ : ℝ × ℝ} {κ θ₀ : ℝ} {p : ℝ × ℝ}

/-- The coordinates are smooth. -/
theorem contDiff_polarMap {n : WithTop ℕ∞} : ContDiff ℝ n (polarMap z₀ κ θ₀) := by
  unfold polarMap
  fun_prop

/-- The derivative of `polarMap` in `s`. -/
theorem fderiv_polarMap_fst :
    fderiv ℝ (polarMap z₀ κ θ₀) p (1, 0) = polarVelocity κ θ₀ p := by
  have h : HasDerivAt (fun s => polarMap z₀ κ θ₀ (s, p.2)) (polarVelocity κ θ₀ p) p.1 := by
    have ha : HasDerivAt (fun s => κ * s + θ₀) κ p.1 := by
      simpa using ((hasDerivAt_id p.1).const_mul κ).add_const θ₀
    exact (((ha.cos.const_mul (Real.exp (-κ * p.2))).const_add z₀.1).prodMk
      ((ha.sin.const_mul (Real.exp (-κ * p.2))).const_add z₀.2)).congr_deriv
      (by simp only [polarVelocity, Prod.mk.injEq]; constructor <;> ring)
  have hd : HasFDerivAt (polarMap z₀ κ θ₀) (fderiv ℝ (polarMap z₀ κ θ₀) p) (p.1, p.2) :=
    ((contDiff_polarMap (n := 1)).differentiable one_ne_zero p).hasFDerivAt
  have hc : HasDerivAt (fun s => polarMap z₀ κ θ₀ (s, p.2))
      (fderiv ℝ (polarMap z₀ κ θ₀) p (1, 0)) p.1 :=
    HasFDerivAt.comp_hasDerivAt (f := fun s => (s, p.2)) p.1 hd
      ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
  exact hc.unique h

/-- The derivative of `polarMap` in `t` is that in `s` turned by a right angle. -/
theorem fderiv_polarMap_snd :
    fderiv ℝ (polarMap z₀ κ θ₀) p (0, 1) =
      (-(polarVelocity κ θ₀ p).2, (polarVelocity κ θ₀ p).1) := by
  have h : HasDerivAt (fun t => polarMap z₀ κ θ₀ (p.1, t))
      (-(polarVelocity κ θ₀ p).2, (polarVelocity κ θ₀ p).1) p.2 := by
    have ha : HasDerivAt (fun t => -κ * t) (-κ) p.2 := by
      simpa using (hasDerivAt_id p.2).const_mul (-κ)
    exact (((ha.exp.mul_const (Real.cos (κ * p.1 + θ₀))).const_add z₀.1).prodMk
      ((ha.exp.mul_const (Real.sin (κ * p.1 + θ₀))).const_add z₀.2)).congr_deriv
      (by simp only [polarVelocity, Prod.mk.injEq]; constructor <;> ring)
  have hd : HasFDerivAt (polarMap z₀ κ θ₀) (fderiv ℝ (polarMap z₀ κ θ₀) p) (p.1, p.2) :=
    ((contDiff_polarMap (n := 1)).differentiable one_ne_zero p).hasFDerivAt
  have hc : HasDerivAt (fun t => polarMap z₀ κ θ₀ (p.1, t))
      (fderiv ℝ (polarMap z₀ κ θ₀) p (0, 1)) p.2 :=
    HasFDerivAt.comp_hasDerivAt (f := fun t => (p.1, t)) p.2 hd
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
  exact hc.unique h

/-- Both derivatives are at most `|κ| e ^ (-κ t)` in norm. -/
theorem norm_fderiv_polarMap_le :
    ‖fderiv ℝ (polarMap z₀ κ θ₀) p (1, 0)‖ ≤ |κ| * Real.exp (-κ * p.2) ∧
      ‖fderiv ℝ (polarMap z₀ κ θ₀) p (0, 1)‖ ≤ |κ| * Real.exp (-κ * p.2) := by
  have hb : ∀ x : ℝ, |x| ≤ 1 →
      |κ * Real.exp (-κ * p.2) * x| ≤ |κ| * Real.exp (-κ * p.2) := fun x hx => by
    rw [abs_mul, abs_mul, Real.abs_exp]
    exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) hx
  rw [fderiv_polarMap_fst, fderiv_polarMap_snd]
  simp only [polarVelocity, Prod.norm_mk, Real.norm_eq_abs, abs_neg]
  exact ⟨max_le (hb _ (Real.abs_sin_le_one _)) (hb _ (Real.abs_cos_le_one _)),
    max_le (hb _ (Real.abs_cos_le_one _)) (hb _ (Real.abs_sin_le_one _))⟩

/-- The distance from the puncture is comparable with `e ^ (-κ t)`. -/
theorem dist_polarMap :
    dist (polarMap z₀ κ θ₀ p) z₀ ≤ Real.exp (-κ * p.2) ∧
      Real.exp (-κ * p.2) / 2 ≤ dist (polarMap z₀ κ θ₀ p) z₀ := by
  have he := Real.exp_pos (-κ * p.2)
  have hsq := Real.sin_sq_add_cos_sq (κ * p.1 + θ₀)
  have h1 := Real.abs_cos_le_one (κ * p.1 + θ₀)
  have h2 := Real.abs_sin_le_one (κ * p.1 + θ₀)
  simp only [polarMap, Prod.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_mul, Real.abs_exp]
  refine ⟨max_le (mul_le_of_le_one_right he.le h1) (mul_le_of_le_one_right he.le h2), ?_⟩
  rcases le_or_gt (1 / 2) |Real.cos (κ * p.1 + θ₀)| with hc | hc
  · exact le_trans (by nlinarith) (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have hs : 1 / 2 ≤ |Real.sin (κ * p.1 + θ₀)| := by
      nlinarith [sq_abs (Real.sin (κ * p.1 + θ₀)), sq_abs (Real.cos (κ * p.1 + θ₀)),
        abs_nonneg (Real.sin (κ * p.1 + θ₀)), abs_nonneg (Real.cos (κ * p.1 + θ₀))]
    nlinarith

/-- The puncture is not in the image. -/
theorem polarMap_ne : polarMap z₀ κ θ₀ p ≠ z₀ := fun h => by
  have := (dist_polarMap (z₀ := z₀) (κ := κ) (θ₀ := θ₀) (p := p)).2
  rw [h, dist_self] at this
  linarith [Real.exp_pos (-κ * p.2)]

/-- A point off the puncture whose direction lies in the sector of the coordinates is in the
image, at the time given by its distance. -/
theorem exists_polarMap_eq (hκ : 0 < κ) {w : ℝ × ℝ} {r θ : ℝ} (hr : 0 < r)
    (h₁ : r * Real.cos θ = w.1 - z₀.1) (h₂ : r * Real.sin θ = w.2 - z₀.2)
    (hθ : θ ∈ Icc θ₀ (κ + θ₀)) :
    ∃ p, p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 = -Real.log r / κ ∧ polarMap z₀ κ θ₀ p = w := by
  refine ⟨((θ - θ₀) / κ, -Real.log r / κ), ⟨div_nonneg (by linarith [hθ.1]) hκ.le, ?_⟩, rfl, ?_⟩
  · rw [div_le_one hκ]
    linarith [hθ.2]
  · have he : Real.exp (-κ * (-Real.log r / κ)) = r := by
      rw [show -κ * (-Real.log r / κ) = Real.log r by field_simp, Real.exp_log hr]
    have ha : κ * ((θ - θ₀) / κ) + θ₀ = θ := by field_simp; ring
    simp only [polarMap, he, ha]
    ext <;> simp [h₁, h₂]

/-- Every point other than the puncture is reached by the full coordinates. -/
theorem exists_polarMap_eq_full {w : ℝ × ℝ} (hw : w ≠ z₀) :
    ∃ p, p.1 ∈ Icc (0 : ℝ) 1 ∧ polarMap z₀ (2 * π) 0 p = w := by
  set q : ℂ := ⟨w.1 - z₀.1, w.2 - z₀.2⟩ with hq
  have hq0 : q ≠ 0 := fun h => hw (Prod.ext (sub_eq_zero.1 (congrArg Complex.re h))
    (sub_eq_zero.1 (congrArg Complex.im h)))
  obtain ⟨h₁, h₂⟩ := Complex.norm_mul_cos_arg q, Complex.norm_mul_sin_arg q
  rcases le_or_gt 0 (Complex.arg q) with h | h
  · obtain ⟨p, hp, -, hpw⟩ := exists_polarMap_eq (z₀ := z₀) Real.two_pi_pos (norm_pos_iff.2 hq0)
      h₁ h₂ (θ₀ := 0) ⟨h, by linarith [Complex.arg_le_pi q, Real.pi_pos]⟩
    exact ⟨p, hp, hpw⟩
  · obtain ⟨p, hp, -, hpw⟩ := exists_polarMap_eq (z₀ := z₀) Real.two_pi_pos (norm_pos_iff.2 hq0)
      (θ := Complex.arg q + 2 * π) (by rw [Real.cos_add_two_pi]; exact h₁)
      (by rw [Real.sin_add_two_pi]; exact h₂) (θ₀ := 0)
      ⟨by linarith [Complex.neg_pi_lt_arg q, Real.pi_pos], by linarith⟩
    exact ⟨p, hp, hpw⟩

/-- Every point other than the puncture that is not to its left is reached by the coordinates of
the right half. -/
theorem exists_polarMap_eq_right {w : ℝ × ℝ} (hw : w ≠ z₀) (hside : z₀.1 ≤ w.1) :
    ∃ p, p.1 ∈ Icc (0 : ℝ) 1 ∧ polarMap z₀ π (-(π / 2)) p = w := by
  set q : ℂ := ⟨w.1 - z₀.1, w.2 - z₀.2⟩ with hq
  have hq0 : q ≠ 0 := fun h => hw (Prod.ext (sub_eq_zero.1 (congrArg Complex.re h))
    (sub_eq_zero.1 (congrArg Complex.im h)))
  have habs := abs_le.1 ((Complex.abs_arg_le_pi_div_two_iff (z := q)).2 (sub_nonneg.2 hside))
  obtain ⟨p, hp, -, hpw⟩ := exists_polarMap_eq (z₀ := z₀) Real.pi_pos (norm_pos_iff.2 hq0)
    (Complex.norm_mul_cos_arg q) (Complex.norm_mul_sin_arg q) (θ₀ := -(π / 2))
    ⟨habs.1, by linarith [habs.2]⟩
  exact ⟨p, hp, hpw⟩

/-- Every point other than the puncture that is not to its right is reached by the coordinates of
the left half. -/
theorem exists_polarMap_eq_left {w : ℝ × ℝ} (hw : w ≠ z₀) (hside : w.1 ≤ z₀.1) :
    ∃ p, p.1 ∈ Icc (0 : ℝ) 1 ∧ polarMap z₀ π (π / 2) p = w := by
  set q : ℂ := ⟨z₀.1 - w.1, z₀.2 - w.2⟩ with hq
  have hq0 : q ≠ 0 := fun h => hw (Prod.ext (sub_eq_zero.1 (congrArg Complex.re h)).symm
    (sub_eq_zero.1 (congrArg Complex.im h)).symm)
  have habs := abs_le.1 ((Complex.abs_arg_le_pi_div_two_iff (z := q)).2 (sub_nonneg.2 hside))
  have h₁ : ‖q‖ * Real.cos (Complex.arg q) = z₀.1 - w.1 := Complex.norm_mul_cos_arg q
  have h₂ : ‖q‖ * Real.sin (Complex.arg q) = z₀.2 - w.2 := Complex.norm_mul_sin_arg q
  obtain ⟨p, hp, -, hpw⟩ := exists_polarMap_eq (z₀ := z₀) (w := w) Real.pi_pos
    (norm_pos_iff.2 hq0) (θ := Complex.arg q + π) (by rw [Real.cos_add_pi, mul_neg]; linarith)
    (by rw [Real.sin_add_pi, mul_neg]; linarith) (θ₀ := π / 2)
    ⟨by linarith [habs.1], by linarith [habs.2]⟩
  exact ⟨p, hp, hpw⟩

/-- A linear map that solves `D (1, 0) + A (D (0, 1)) = 0` turns, in these coordinates, into one
that solves `D_t = A D_s`. -/
theorem apply_fderiv_polarMap_equation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E →L[ℝ] E} {D : ℝ × ℝ →L[ℝ] E} (hA : ∀ v, A (A v) = -v)
    (h : D (1, 0) + A (D (0, 1)) = 0) :
    D (fderiv ℝ (polarMap z₀ κ θ₀) p (0, 1)) = A (D (fderiv ℝ (polarMap z₀ κ θ₀) p (1, 0))) := by
  rw [fderiv_polarMap_fst, fderiv_polarMap_snd]
  obtain ⟨m, n⟩ := polarVelocity κ θ₀ p
  have hD : ∀ a b : ℝ, D (a, b) = a • D (1, 0) + b • D (0, 1) := fun a b => by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  rw [hD, hD m n, eq_neg_of_add_eq_zero_left h]
  simp only [map_add, map_smul, map_neg, hA, smul_neg, neg_smul, neg_neg]
  abel

end FloerAnalysis
