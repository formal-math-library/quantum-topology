/-
The cut-off functions of a neck and their algebra.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.Basic
import Canon.Lemmas.FloerAnalysis.GLUA.SplicedCutoffs

/-!
# Cut-offs on a neck

Smooth functions of the time that are bounded with their derivative form an algebra, and those
that vanish outside a set of times form an ideal in it.  At the neck length `R` the steps at the
scale `R` split the overlap `[-R / 2, R / 2]` of the two ends, with slopes of order `1 / R`.

## Main definitions

* `BorderedFloer.Strips.Gluing.slowFunctions`: the algebra.
* `BorderedFloer.Strips.Gluing.supportedIn`: the ideal of a set of times.
* `BorderedFloer.Strips.Gluing.neckWeight`, `neckLeft`, `neckRight`: the three cut-offs.

## Main results

* `BorderedFloer.Strips.Gluing.isSplit_neck`: they split the two ends.
* `BorderedFloer.Strips.Gluing.exists_slope_cutSet`: values and slopes of the functions that
  gluing multiplies by.
-/

open scoped ContDiff
open Set FloerAnalysis.GLUA

noncomputable section

namespace BorderedFloer.Strips.Gluing

/-- The smooth functions of the time that are bounded together with their derivative. -/
def slowFunctions : Subalgebra ℝ (ℝ → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ ∃ C, ∀ t, |f t| ≤ C ∧ |deriv f t| ≤ C}
  mul_mem' := by
    rintro f g ⟨hf, C, hC⟩ ⟨hg, D, hD⟩
    refine ⟨hf.mul hg, C * D + C * D, fun t => ?_⟩
    have hCn : 0 ≤ C := (abs_nonneg _).trans (hC t).1
    have hDn : 0 ≤ D := (abs_nonneg _).trans (hD t).1
    have hd : deriv (f * g) t = deriv f t * g t + f t * deriv g t :=
      deriv_mul (hf.differentiable (by simp) t) (hg.differentiable (by simp) t)
    rw [hd, Pi.mul_apply, abs_mul]
    refine ⟨?_, (abs_add_le _ _).trans ?_⟩
    · nlinarith [mul_le_mul (hC t).1 (hD t).1 (abs_nonneg _) hCn, mul_nonneg hCn hDn]
    · rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul (hC t).2 (hD t).1 (abs_nonneg _) hCn)
        (mul_le_mul (hC t).1 (hD t).2 (abs_nonneg _) hCn)
  add_mem' := by
    rintro f g ⟨hf, C, hC⟩ ⟨hg, D, hD⟩
    refine ⟨hf.add hg, C + D, fun t => ?_⟩
    have hd : deriv (f + g) t = deriv f t + deriv g t :=
      deriv_add (hf.differentiable (by simp) t) (hg.differentiable (by simp) t)
    rw [hd, Pi.add_apply]
    exact ⟨(abs_add_le _ _).trans (add_le_add (hC t).1 (hD t).1),
      (abs_add_le _ _).trans (add_le_add (hC t).2 (hD t).2)⟩
  algebraMap_mem' r := by
    refine ⟨contDiff_const, |r|, fun t => ⟨le_rfl, ?_⟩⟩
    rw [show (algebraMap ℝ (ℝ → ℝ) r : ℝ → ℝ) = fun _ => r from rfl, deriv_const, abs_zero]
    exact abs_nonneg _

/-- The functions that vanish outside the times in `S`. -/
def supportedIn (S : Set ℝ) : Ideal slowFunctions where
  carrier := {f | ∀ t ∉ S, (f : ℝ → ℝ) t = 0}
  add_mem' := fun {f g} hf hg t ht => by
    show (f : ℝ → ℝ) t + (g : ℝ → ℝ) t = 0
    rw [hf t ht, hg t ht, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c f hf t ht => by
    show (c : ℝ → ℝ) t * (f : ℝ → ℝ) t = 0
    rw [hf t ht, mul_zero]

theorem mem_supportedIn {S : Set ℝ} {f : slowFunctions} :
    f ∈ supportedIn S ↔ ∀ t ∉ S, (f : ℝ → ℝ) t = 0 :=
  Iff.rfl

/-- A step at the scale `R` is a slow function. -/
theorem upperCut_mem_slowFunctions (a R : ℝ) : upperCut a R ∈ slowFunctions := by
  obtain ⟨C, -, hC⟩ := exists_slope_upperCut
  exact ⟨contDiff_upperCut a R, max 1 (C / |R|),
    fun t => ⟨(abs_upperCut_le a R t).trans (le_max_left _ _),
      (hC a R t).trans (le_max_right _ _)⟩⟩

/-- The step at the scale `R` among the slow functions. -/
def step (a R : ℝ) : slowFunctions :=
  ⟨upperCut a R, upperCut_mem_slowFunctions a R⟩

/-- The weight of the first level on a neck of length `R`. -/
def neckWeight (R : ℝ) : slowFunctions :=
  1 - step (1 / 2) R

/-- The cut-off of the first level: one where the weight is not zero. -/
def neckLeft (R : ℝ) : slowFunctions :=
  1 - step (-1 / 2) R

/-- The cut-off of the second level: one where the weight of the first is not one. -/
def neckRight (R : ℝ) : slowFunctions :=
  step (3 / 2) R

theorem step_eq_zero {a R t : ℝ} (hR : 0 < R) (h : 4 * t ≤ -a * R) :
    upperCut a R t = 0 :=
  upperCut_eq_zero (by
    rw [div_add' _ _ _ hR.ne', div_nonpos_iff]
    exact Or.inr ⟨by linarith, hR.le⟩)

theorem step_eq_one {a R t : ℝ} (hR : 0 < R) (h : (1 - a) * R ≤ 4 * t) :
    upperCut a R t = 1 :=
  upperCut_eq_one (by
    rw [div_add' _ _ _ hR.ne', one_le_div hR]
    linarith)

theorem coe_step (a R t : ℝ) : (step a R : ℝ → ℝ) t = upperCut a R t :=
  rfl

theorem coe_one_sub (f : slowFunctions) (t : ℝ) :
    ((1 - f : slowFunctions) : ℝ → ℝ) t = 1 - (f : ℝ → ℝ) t :=
  rfl

/-- The cut-offs split the ends `[-R / 2, ∞)` and `(-∞, R / 2]`. -/
theorem isSplit_neck {R : ℝ} (hR : 0 < R) :
    IsSplit (supportedIn (Ici (-R / 2))) (supportedIn (Iic (R / 2)))
      (neckWeight R) (neckLeft R) (neckRight R) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [neckWeight, sub_sub_cancel, mem_supportedIn]
    intro t ht
    rw [mem_Ici, not_le] at ht
    exact step_eq_zero hR (by linarith)
  · rw [neckWeight, mem_supportedIn]
    intro t ht
    rw [mem_Iic, not_le] at ht
    rw [coe_one_sub, coe_step, step_eq_one hR (by linarith), sub_self]
  · rw [neckLeft, sub_sub_cancel, mem_supportedIn]
    intro t ht
    rw [mem_Ici, not_le] at ht
    exact step_eq_zero hR (by linarith)
  · rw [neckLeft, mem_supportedIn]
    intro t ht
    rw [mem_Iic, not_le] at ht
    rw [coe_one_sub, coe_step, step_eq_one hR (by linarith), sub_self]
  · rw [neckRight, mem_supportedIn]
    intro t ht
    rw [mem_Ici, not_le] at ht
    exact step_eq_zero hR (by linarith)
  · rw [neckRight, mem_supportedIn]
    intro t ht
    rw [mem_Iic, not_le] at ht
    rw [coe_one_sub, coe_step, step_eq_one hR (by linarith), sub_self]
  · refine Subtype.ext (funext fun t => ?_)
    show (1 - upperCut (-1 / 2) R t) * (1 - upperCut (1 / 2) R t) = 1 - upperCut (1 / 2) R t
    rcases le_total (4 * t) (R / 2) with h | h
    · rw [step_eq_zero (a := -1 / 2) hR (by linarith), sub_zero, one_mul]
    · rw [step_eq_one (a := 1 / 2) hR (by linarith), sub_self, mul_zero]
  · refine Subtype.ext (funext fun t => ?_)
    show upperCut (3 / 2) R t * (1 - (1 - upperCut (1 / 2) R t)) =
      1 - (1 - upperCut (1 / 2) R t)
    rcases le_total (4 * t) (-R / 2) with h | h
    · rw [step_eq_zero (a := 1 / 2) hR (by linarith)]; ring
    · rw [step_eq_one (a := 3 / 2) hR (by linarith), one_mul]

/-- The functions that gluing multiplies by have values of absolute value at most one and slopes
of order `1 / R`. -/
theorem exists_slope_cutSet :
    ∃ C, 0 ≤ C ∧ ∀ R : ℝ, ∀ f ∈ ({1 - neckWeight R, neckWeight R, neckLeft R * (1 - neckWeight R),
      neckRight R * neckWeight R} : Set slowFunctions), ∀ t,
        |(f : ℝ → ℝ) t| ≤ 1 ∧ |deriv (f : ℝ → ℝ) t| ≤ C / |R| := by
  obtain ⟨C, hC₀, hC⟩ := exists_slope_upperCut
  refine ⟨2 * C, by positivity, fun R f hf t => ?_⟩
  have hCR : C / |R| ≤ 2 * C / |R| := by
    rw [mul_div_assoc]; linarith [div_nonneg hC₀ (abs_nonneg R)]
  have hd : ∀ a, DifferentiableAt ℝ (upperCut a R) t := fun a =>
    (contDiff_upperCut a R).differentiable (by simp) t
  have hmul : ∀ {u v : ℝ → ℝ}, DifferentiableAt ℝ u t → DifferentiableAt ℝ v t →
      |u t| ≤ 1 → |v t| ≤ 1 → |deriv u t| ≤ C / |R| → |deriv v t| ≤ C / |R| →
      |u t * v t| ≤ 1 ∧ |deriv (u * v) t| ≤ 2 * C / |R| := fun {u v} du dv hu hv hu' hv' => by
    refine ⟨by rw [abs_mul]; exact mul_le_one₀ hu (abs_nonneg _) hv, ?_⟩
    rw [deriv_mul du dv, mul_div_assoc, two_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
    · exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans hu'
    · exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans hv'
  have hlow : ∀ a, |lowerCut a R t| ≤ 1 ∧ |deriv (lowerCut a R) t| ≤ C / |R| := fun a =>
    ⟨abs_lowerCut_le a R t, by rw [deriv_lowerCut, abs_neg]; exact hC a R t⟩
  have hl : ∀ a, DifferentiableAt ℝ (lowerCut a R) t := fun a => (hd a).const_sub 1
  have he : ((1 - neckWeight R : slowFunctions) : ℝ → ℝ) = upperCut (1 / 2) R := by
    rw [neckWeight, sub_sub_cancel]; rfl
  simp only [mem_insert_iff, mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · rw [he]; exact ⟨abs_upperCut_le _ R t, (hC _ R t).trans hCR⟩
  · exact ⟨(hlow (1 / 2)).1, (hlow (1 / 2)).2.trans hCR⟩
  · have := hmul (hl (-1 / 2)) (hd (1 / 2)) (hlow _).1 (abs_upperCut_le _ R t) (hlow _).2 (hC _ R t)
    rw [MulMemClass.coe_mul, he]
    exact this
  · exact hmul (hd (3 / 2)) (hl (1 / 2)) (abs_upperCut_le _ R t) (hlow _).1 (hC _ R t) (hlow _).2

end BorderedFloer.Strips.Gluing
