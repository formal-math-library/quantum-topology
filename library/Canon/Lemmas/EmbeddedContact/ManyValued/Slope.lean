/-
The slopes of positive two-forms on the plane.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.Norm
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Slopes of positive two-forms

A real two-form on `ℂ × ℂ` that is positive and of type `(1, 1)` for a complex structure is a
multiple of the form of a complex line plus a form that only sees horizontal vectors. The line is
the graph of a linear map, the slope.

## Main definitions

* `EmbeddedContact.slope`: the slope.
* `EmbeddedContact.wedge`: the product with the alternating part of a bilinear form.

## Main results

* `EmbeddedContact.snd_apply_slope`: the line is complex.
* `EmbeddedContact.mul_sq_norm_slope_le`: the bound of the slope.
* `EmbeddedContact.wedge_eq`, `EmbeddedContact.mul_det_slope_le`: the decomposition.
-/

open Complex MeasureTheory
open scoped ComplexConjugate

noncomputable section

namespace EmbeddedContact

variable {t : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {J : ℂ × ℂ →L[ℝ] ℂ × ℂ}

/-- The norm of a value of a two-form. -/
theorem abs_apply_le (t : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) (a b : ℂ × ℂ) :
    |t ![a, b]| ≤ ‖t‖ * (‖a‖ * ‖b‖) := by
  simpa [Fin.prod_univ_two] using t.le_opNorm ![a, b]

/-- The slope of the complex line on which a two-form of rank two vanishes. -/
def slope (t : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) : ℂ →L[ℝ] ℂ :=
  (t ![(0, 1), (0, I)])⁻¹ •
    (reCLM.smulRight (⟨-t ![(1, 0), (0, I)], t ![(1, 0), (0, 1)]⟩ : ℂ) +
      imCLM.smulRight (⟨-t ![(I, 0), (0, I)], t ![(I, 0), (0, 1)]⟩ : ℂ))

/-- The values at vertical vectors. -/
theorem apply_vertical_vertical (a b : ℂ) :
    t ![(0, a), (0, b)] = t ![(0, 1), (0, I)] * (conj a * b).im := by
  have e (z : ℂ) : ((0, z) : ℂ × ℂ) = z.re • (0, 1) + z.im • (0, I) := by
    ext <;> simp
  rw [← twoForm_apply, ← twoForm_apply, e a, e b]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    twoForm_self, twoForm_swap t (0, 1) (0, I)]
  simp
  ring

/-- The values at a horizontal and a vertical vector. -/
theorem apply_horizontal_vertical (ht : t ![(0, 1), (0, I)] ≠ 0) (v w : ℂ) :
    t ![(v, 0), (0, w)] = t ![(0, 1), (0, I)] * (conj w * slope t v).im := by
  have e (z : ℂ) : ((0, z) : ℂ × ℂ) = z.re • (0, 1) + z.im • (0, I) := by
    ext <;> simp
  have e' (z : ℂ) : ((z, 0) : ℂ × ℂ) = z.re • (1, 0) + z.im • (I, 0) := by
    ext <;> simp
  rw [← twoForm_apply, e' v, e w]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    twoForm_apply, slope]
  simp
  field_simp
  ring

/-- A nonnegative form of type `(1, 1)` satisfies the Cauchy-Schwarz inequality. -/
theorem sq_apply_le (hJ : ∀ x, J (J x) = -x) (hv : ∀ z, J (0, z) = (0, I * z))
    (h₁ : ∀ x y, t ![J x, J y] = t ![x, y]) (h₀ : ∀ x, 0 ≤ t ![x, J x]) (v w : ℂ) :
    t ![(v, 0), (0, w)] ^ 2 ≤ t ![(v, 0), J (v, 0)] * (t ![(0, 1), (0, I)] * ‖w‖ ^ 2) := by
  have h := LinearMap.BilinForm.apply_sq_le_of_symm ((twoForm t).compl₂ J.toLinearMap) h₀
    ⟨fun x y => ?_⟩ (v, 0) (0, -I * w)
  · have e₁ : J (0, -I * w) = (0, w) := by
      rw [hv, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
    change t ![(v, 0), J (0, -I * w)] ^ 2 ≤ t ![(v, 0), J (v, 0)] *
      t ![(0, -I * w), J (0, -I * w)] at h
    rw [e₁, apply_vertical_vertical] at h
    convert h using 3
    rw [map_mul, map_neg, conj_I, neg_neg, mul_assoc, ← normSq_eq_conj_mul_self, I_mul_im,
      ofReal_re, normSq_eq_norm_sq]
  · change t ![x, J y] = t ![y, J x]
    rw [← h₁ x, hJ, ← twoForm_apply, map_neg, twoForm_swap, neg_neg, twoForm_apply]

/-- The values at a horizontal and a vertical vector, in general. -/
theorem apply_horizontal_vertical' (hJ : ∀ x, J (J x) = -x) (hv : ∀ z, J (0, z) = (0, I * z))
    (h₁ : ∀ x y, t ![J x, J y] = t ![x, y]) (h₀ : ∀ x, 0 ≤ t ![x, J x]) (v w : ℂ) :
    t ![(v, 0), (0, w)] = t ![(0, 1), (0, I)] * (conj w * slope t v).im := by
  rcases eq_or_ne (t ![(0, 1), (0, I)]) 0 with h | h
  · have h₂ := sq_apply_le hJ hv h₁ h₀ v w
    rw [h, zero_mul, mul_zero] at h₂
    rw [h, zero_mul]
    exact pow_eq_zero_iff two_ne_zero |>.1 (h₂.antisymm (sq_nonneg _))
  · exact apply_horizontal_vertical h v w

/-- The slope is bounded in the mean. -/
theorem mul_sq_norm_slope_le (hJ : ∀ x, J (J x) = -x) (hv : ∀ z, J (0, z) = (0, I * z))
    (hn : ∀ x, ‖J x‖ ≤ 9 / 8 * ‖x‖)
    (h₁ : ∀ x y, t ![J x, J y] = t ![x, y]) (h₀ : ∀ x, 0 ≤ t ![x, J x]) :
    t ![(0, 1), (0, I)] * ‖slope t‖ ^ 2 ≤ 9 / 8 * ‖t‖ := by
  have hm : 0 ≤ t ![(0, 1), (0, I)] := by simpa [hv] using h₀ (0, 1)
  rcases hm.eq_or_lt with h | h
  · rw [← h, zero_mul]
    positivity
  have h₂ (v : ℂ) : ‖slope t v‖ ≤ √(9 / 8 * ‖t‖ / t ![(0, 1), (0, I)]) * ‖v‖ := by
    have h₃ := sq_apply_le hJ hv h₁ h₀ v (-I * slope t v)
    have h₄ : (conj (-I * slope t v) * slope t v).im = ‖slope t v‖ ^ 2 := by
      rw [map_mul, map_neg, conj_I, neg_neg, mul_assoc, ← normSq_eq_conj_mul_self, I_mul_im,
        ofReal_re, normSq_eq_norm_sq]
    have h₅ : ‖-I * slope t v‖ = ‖slope t v‖ := by simp
    rw [apply_horizontal_vertical h.ne', h₄, h₅] at h₃
    have h₆ : t ![(v, 0), J (v, 0)] ≤ ‖t‖ * (‖v‖ * (9 / 8 * ‖v‖)) := by
      refine (le_abs_self _).trans ((abs_apply_le t _ _).trans ?_)
      have := hn (v, 0)
      rw [show ‖((v, 0) : ℂ × ℂ)‖ = ‖v‖ by simp] at this ⊢
      gcongr
    rcases (norm_nonneg (slope t v)).eq_or_lt with h₇ | h₇
    · rw [← h₇]
      positivity
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ h]
    have h₈ := h₃.trans (mul_le_mul_of_nonneg_right h₆ (by positivity))
    refine le_of_mul_le_mul_right ?_ (mul_pos h (pow_pos h₇ 2))
    linarith
  have h₃ := (slope t).opNorm_le_bound (Real.sqrt_nonneg _) h₂
  have h₄ := Real.sq_sqrt (show 0 ≤ 9 / 8 * ‖t‖ / t ![(0, 1), (0, I)] by positivity)
  calc t ![(0, 1), (0, I)] * ‖slope t‖ ^ 2 ≤
      t ![(0, 1), (0, I)] * √(9 / 8 * ‖t‖ / t ![(0, 1), (0, I)]) ^ 2 := by gcongr
    _ = _ := by
      rw [h₄]
      field_simp

/-- The values at a vertical vector. -/
theorem apply_vertical (hs : ∀ v w, t ![(v, 0), (0, w)] =
    t ![(0, 1), (0, I)] * (conj w * slope t v).im) (v w b : ℂ) :
    t ![(v, w), (0, b)] = t ![(0, 1), (0, I)] * (conj b * (slope t v - w)).im := by
  have e : ((v, w) : ℂ × ℂ) = (v, 0) + (0, w) := by simp
  rw [← twoForm_apply, e, map_add, LinearMap.add_apply, twoForm_apply, twoForm_apply, hs,
    apply_vertical_vertical w b]
  simp
  ring

/-- The line with this slope is complex. -/
theorem snd_apply_slope (hv : ∀ z, J (0, z) = (0, I * z))
    (h₁ : ∀ x y, t ![J x, J y] = t ![x, y]) (ht : t ![(0, 1), (0, I)] ≠ 0) (v : ℂ) :
    (J (v, slope t v)).2 = slope t (J (v, slope t v)).1 := by
  have hs := apply_horizontal_vertical ht
  generalize hx : J (v, slope t v) = x
  set d := slope t x.1 - x.2 with hd
  have h₂ : t ![x, (0, -I * d)] = 0 := by
    have e : J (0, -d) = (0, -I * d) := by
      rw [hv]
      ring_nf
    rw [← e, ← hx, h₁, apply_vertical hs, sub_self, mul_zero, zero_im, mul_zero]
  have h₃ := apply_vertical hs x.1 x.2 (-I * d)
  rw [h₂, ← hd, map_mul, map_neg, conj_I, neg_neg, mul_assoc, ← normSq_eq_conj_mul_self, I_mul_im,
    ofReal_re] at h₃
  exact (sub_eq_zero.1 (normSq_eq_zero.1 ((mul_eq_zero.1 h₃.symm).resolve_left ht))).symm

/-- The horizontal part is at least that of the graph. -/
theorem mul_det_slope_le (hv : ∀ z, J (0, z) = (0, I * z)) (hn : ‖J (1, 0) - I • (1, 0)‖ ≤ 1 / 8)
    (h₀ : ∀ x, 0 ≤ t ![x, J x]) (hs : ∀ v w, t ![(v, 0), (0, w)] =
      t ![(0, 1), (0, I)] * (conj w * slope t v).im) :
    t ![(0, 1), (0, I)] * (conj (slope t 1) * slope t I).im ≤ t ![(1, 0), (I, 0)] := by
  obtain ⟨v, hv'⟩ : ∃ v, v = (J (1, 0)).1 := ⟨_, rfl⟩
  have h₁ : 0 < v.im := by
    have h₂ := (abs_im_le_norm _).trans ((norm_fst_le _).trans hn)
    have h₃ : (J (1, 0) - I • ((1, 0) : ℂ × ℂ)).1.im = v.im - 1 := by simp [hv']
    rw [h₃] at h₂
    linarith [(abs_le.1 h₂).1]
  have h₂ : J (1, slope t 1) = (v, 0) + (0, (J (1, slope t 1)).2) := by
    have e : ((1, slope t 1) : ℂ × ℂ) = (1, 0) + (0, slope t 1) := by simp
    ext
    · rw [e, map_add, hv, hv']
      simp
    · simp
  have h₃ := h₀ (1, slope t 1)
  have e₁ : ((1, slope t 1) : ℂ × ℂ) = (1, 0) + (0, slope t 1) := by simp
  have e₂ : ((v, 0) : ℂ × ℂ) = v.re • (1, 0) + v.im • (I, 0) := by ext <;> simp
  have e₃ : slope t v = v.re • slope t 1 + v.im • slope t I := by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  have h₄ : t ![(1, slope t 1), (v, 0)] = v.im * (t ![(1, 0), (I, 0)] -
      t ![(0, 1), (0, I)] * (conj (slope t 1) * slope t I).im) := by
    have h₅ : twoForm t (1, 0) (v, 0) = v.im * t ![(1, 0), (I, 0)] := by
      rw [e₂, map_add, map_smul, map_smul, twoForm_self, twoForm_apply]
      simp
    rw [← twoForm_apply, e₁, map_add, LinearMap.add_apply, h₅, twoForm_swap, twoForm_apply, hs, e₃]
    simp
    ring
  rw [h₂, ← twoForm_apply, map_add, twoForm_apply, twoForm_apply, apply_vertical hs, sub_self,
    mul_zero, zero_im, mul_zero, add_zero, h₄] at h₃
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h₃ h₁)

/-- The product of the alternating part of a bilinear form with a two-form. -/
def wedge (B : ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ) (t : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) : ℝ :=
  (B (1, 0) (I, 0) - B (I, 0) (1, 0)) * t ![(0, 1), (0, I)] -
    (B (1, 0) (0, 1) - B (0, 1) (1, 0)) * t ![(I, 0), (0, I)] +
    (B (1, 0) (0, I) - B (0, I) (1, 0)) * t ![(I, 0), (0, 1)] +
    (B (I, 0) (0, 1) - B (0, 1) (I, 0)) * t ![(1, 0), (0, I)] -
    (B (I, 0) (0, I) - B (0, I) (I, 0)) * t ![(1, 0), (0, 1)] +
    (B (0, 1) (0, I) - B (0, I) (0, 1)) * t ![(1, 0), (I, 0)]

/-- The product is an integral over the graph and a vertical term. -/
theorem wedge_eq (hs : ∀ v w, t ![(v, 0), (0, w)] =
      t ![(0, 1), (0, I)] * (conj w * slope t v).im) (B : ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ) :
    wedge B t = t ![(0, 1), (0, I)] *
        (B (1, slope t 1) (I, slope t I) - B (I, slope t I) (1, slope t 1)) +
      (t ![(1, 0), (I, 0)] - t ![(0, 1), (0, I)] * (conj (slope t 1) * slope t I).im) *
        (B (0, 1) (0, I) - B (0, I) (0, 1)) := by
  have e (v w : ℂ) : ((v, w) : ℂ × ℂ) = (v, 0) + (w.re • (0, 1) + w.im • (0, I)) := by
    ext <;> simp
  rw [wedge, hs 1 1, hs 1 I, hs I 1, hs I I, e 1 (slope t 1), e I (slope t I)]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  simp
  ring

/-- The slope is measurable. -/
theorem stronglyMeasurable_slope {X : Type*} [MeasurableSpace X]
    {T : X → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} (hT : StronglyMeasurable T) :
    StronglyMeasurable fun x => slope (T x) := by
  have h₁ (a b : ℂ × ℂ) : StronglyMeasurable fun x => T x ![a, b] :=
    (ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![a, b]).continuous.comp_stronglyMeasurable hT
  have h₂ (L : ℂ →L[ℝ] ℝ) {f g : X → ℝ} (hf : StronglyMeasurable f) (hg : StronglyMeasurable g) :
      StronglyMeasurable fun x => L.smulRight (⟨f x, g x⟩ : ℂ) := by
    have hc : Continuous fun q : ℝ × ℝ => L.smulRight (⟨q.1, q.2⟩ : ℂ) :=
      (ContinuousLinearMap.smulRightL ℝ ℂ ℂ L).continuous.comp equivRealProdCLM.symm.continuous
    exact hc.comp_stronglyMeasurable (hf.prodMk hg)
  exact (h₁ _ _).measurable.inv.stronglyMeasurable.smul
    ((h₂ _ (h₁ _ _).neg (h₁ _ _)).add (h₂ _ (h₁ _ _).neg (h₁ _ _)))

end EmbeddedContact
