/-
Products of powers at merging points of the axis.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.Corrections
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Powers at merging points

The product over `j` of the powers `κ j` of `z - δ j` on the closed upper half-plane is continuous
in the points and the variable together, also where points coincide with the variable or with each
other, vanishes only at points with a positive exponent and is, outside a disc that holds the
points, the power of the sum at the origin times the exponential of the correction.  It is the
value of the curves near merged levels in the coordinate at east infinity.

## Main definitions

* `BorderedFloer.Strips.East.upperPower`: a power on the closed upper half-plane.
* `BorderedFloer.Strips.East.mergedPower`: the product of the powers at the points.

## Main results

* `BorderedFloer.Strips.East.continuousAt_mergedPower`: continuity.
* `BorderedFloer.Strips.East.mergedPower_eq_exp`: the form away from the points.
* `BorderedFloer.Strips.East.mergedPower_axis`: the rays on the axis.
-/

open Set Filter Complex SectorPuncture
open scoped Real Topology

noncomputable section

namespace BorderedFloer.Strips.East

/-- The power `a` of a point of the closed upper half-plane, with argument in `[0, π]`. -/
def upperPower (a : ℝ) (z : ℂ) : ℂ :=
  (-I * z) ^ (a : ℂ) * exp ((a : ℂ) * ((π / 2 : ℝ) * I))

variable {a : ℝ} {z : ℂ}

/-- Off the origin it is the exponential of a multiple of the upper logarithm. -/
theorem upperPower_of_ne (a : ℝ) (hz : z ≠ 0) : upperPower a z = exp (a * upperLog z) := by
  rw [upperPower, cpow_def_of_ne_zero (mul_ne_zero (neg_ne_zero.2 I_ne_zero) hz), ← exp_add,
    upperLog]
  push_cast
  ring_nf

/-- The power zero is one. -/
@[simp] theorem upperPower_zero_left (z : ℂ) : upperPower 0 z = 1 := by
  simp [upperPower]

/-- A power vanishes only at the origin, and there unless the exponent is zero. -/
theorem upperPower_eq_zero_iff : upperPower a z = 0 ↔ a ≠ 0 ∧ z = 0 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [upperPower, cpow_eq_zero_iff]
  · simp [upperPower_of_ne a hz, hz]

/-- A power with a nonnegative exponent is continuous at the closed half-plane. -/
theorem continuousAt_upperPower (ha : 0 ≤ a) (hz : 0 ≤ z.im) :
    ContinuousAt (upperPower a) z := by
  rcases ha.eq_or_lt with rfl | ha
  · simpa [funext upperPower_zero_left] using continuousAt_const (y := (1 : ℂ))
  have h : ContinuousAt (fun x : ℂ => x ^ (a : ℂ)) (-I * z) :=
    continuousAt_cpow_const_of_re_pos (Or.inl (by simpa using hz)) (by simpa using ha)
  exact (h.comp (f := fun w : ℂ => -I * w) (by fun_prop)).mul continuousAt_const

/-- Off the origin the power is holomorphic up to the axis. -/
theorem differentiableAt_upperPower (a : ℝ) (hz : 0 ≤ z.im) (h0 : z ≠ 0) :
    DifferentiableAt ℂ (upperPower a) z := by
  refine ((differentiableAt_upperLog hz h0).const_mul (a : ℂ)).cexp.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds h0] with w hw
  exact upperPower_of_ne a hw

/-- On the axis a power is a positive multiple of one or of `exp (i π a)`. -/
theorem upperPower_axis (a : ℝ) {s : ℝ} (hs : s ≠ 0) :
    upperPower a s =
      (|s| ^ a : ℝ) * exp (((if s < 0 then π * a else 0 : ℝ) : ℂ) * I) := by
  have hs' : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs
  have hpos : 0 < |s| := abs_pos.2 hs
  rw [upperPower_of_ne a hs', Real.rpow_def_of_pos hpos, ofReal_exp, ← exp_add]
  congr 1
  apply Complex.ext
  · simp [upperLog_re, mul_comm]
  · rcases lt_or_gt_of_ne hs with h | h
    · simp [h, upperLog_im_of_neg (z := (s : ℂ)) (by simp) (by simpa using h), mul_comm]
    · simp [h.not_gt, upperLog_im_of_pos (z := (s : ℂ)) (by simp) (by simpa using h)]

variable {m : ℕ} {κ δ : Fin m → ℝ}

/-- The product of the powers `κ j` of `z - δ j`. -/
def mergedPower (κ δ : Fin m → ℝ) (z : ℂ) : ℂ :=
  ∏ j, upperPower (κ j) (z - δ j)

/-- The product vanishes exactly at the points with an exponent other than zero. -/
theorem mergedPower_eq_zero_iff : mergedPower κ δ z = 0 ↔ ∃ j, κ j ≠ 0 ∧ z = δ j := by
  simp [mergedPower, Finset.prod_eq_zero_iff, upperPower_eq_zero_iff, sub_eq_zero]

/-- **Continuity in the points and the variable together.** -/
theorem continuousAt_mergedPower (hκ : ∀ j, 0 ≤ κ j) {δ : Fin m → ℝ} (hz : 0 ≤ z.im) :
    ContinuousAt (fun x : (Fin m → ℝ) × ℂ => mergedPower κ x.1 x.2) (δ, z) := by
  refine tendsto_finsetProd _ fun j _ => ?_
  exact ContinuousAt.comp (f := fun x : (Fin m → ℝ) × ℂ => x.2 - x.1 j) (x := (δ, z))
    (continuousAt_upperPower (hκ j) (by simpa using hz)) (by fun_prop)

/-- The product is holomorphic off its points. -/
theorem differentiableAt_mergedPower (hz : 0 ≤ z.im) (h : ∀ j, κ j ≠ 0 → z ≠ δ j) :
    DifferentiableAt ℂ (mergedPower κ δ) z := by
  refine DifferentiableAt.fun_finsetProd fun j _ => ?_
  by_cases hj : κ j = 0
  · simp [hj]
  · exact (differentiableAt_upperPower (κ j) (z := z - δ j) (by simpa using hz)
      (sub_ne_zero.2 (h j hj))).comp z (f := fun w : ℂ => w - δ j) (by fun_prop)

/-- **Away from the points: the merged power and the correction.** -/
theorem mergedPower_eq_exp (hz : 0 ≤ z.im) (hδ : ∀ j, |δ j| < ‖z‖) :
    mergedPower κ δ z =
      exp (((∑ j, κ j : ℝ) : ℂ) * upperLog z) * exp (correction κ δ z) := by
  rcases eq_or_ne z 0 with rfl | hz0
  · rcases isEmpty_or_nonempty (Fin m) with hm | ⟨⟨j⟩⟩
    · simp [mergedPower, correction]
    · exact absurd (hδ j) (by simp)
  rw [← exp_add, ← sum_upperLog_sub hz hδ hz0, exp_sum]
  refine Finset.prod_congr rfl fun j _ => upperPower_of_ne _ (sub_ne_zero.2 fun h => ?_)
  have := hδ j
  simp [h] at this

/-- **The rays on the axis**: the argument counts the exponents of the points above. -/
theorem mergedPower_axis (κ δ : Fin m → ℝ) {s : ℝ} (hs : ∀ j, κ j ≠ 0 → s ≠ δ j) :
    ∃ r : ℝ, 0 < r ∧ mergedPower κ δ s =
      r * exp (((π * ∑ j, if s < δ j then κ j else 0 : ℝ) : ℂ) * I) := by
  classical
  have key : ∀ j, ∃ r : ℝ, 0 < r ∧ upperPower (κ j) ((s : ℂ) - δ j) =
      r * exp (((π * if s < δ j then κ j else 0 : ℝ) : ℂ) * I) := fun j => by
    by_cases hj : κ j = 0
    · exact ⟨1, one_pos, by simp [hj]⟩
    have hne : s - δ j ≠ 0 := sub_ne_zero.2 (hs j hj)
    refine ⟨|s - δ j| ^ κ j, Real.rpow_pos_of_pos (abs_pos.2 hne) _, ?_⟩
    rw [← ofReal_sub, upperPower_axis _ hne]
    simp only [sub_neg, mul_ite, mul_zero]
  choose r hr he using key
  refine ⟨∏ j, r j, Finset.prod_pos fun j _ => hr j, ?_⟩
  rw [mergedPower, Finset.prod_congr rfl fun j _ => he j, Finset.prod_mul_distrib, ← exp_sum,
    Finset.mul_sum, ← Finset.sum_mul]
  push_cast
  ring

end BorderedFloer.Strips.East
