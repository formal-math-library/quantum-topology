import Canon.Bridge.Proofs.Gauge.SeifertChernSimons.Weights
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Two weights on the circle

Two periodic functions on the line with sum one, each supported away from the ends of an open
interval of length one and its translates.  So the integral of a periodic function over a strip
is the sum of two weighted integrals over the two strips.

## Main results

* `Gauge.circleWeight_add`, `Gauge.exists_add_mem_of_circleWeight_ne_zero`.
* `Gauge.sum_setIntegral_circleWeight`.
-/

noncomputable section

open Set MeasureTheory
open scoped Topology

namespace Gauge

/-- The two starting points of the strips. -/
def stripStart : Fin 2 → ℝ := ![0, 1 / 2]

/-- The two weights. -/
def circleWeight (j : Fin 2) (s : ℝ) : ℝ :=
  max 0 (min 1 (1 / 2 - Real.cos (2 * Real.pi * (s - stripStart j))))

theorem continuous_circleWeight (j : Fin 2) : Continuous (circleWeight j) := by
  unfold circleWeight
  fun_prop

theorem circleWeight_add_int (j : Fin 2) (s : ℝ) (n : ℤ) :
    circleWeight j (s + n) = circleWeight j s := by
  rw [circleWeight, circleWeight, show 2 * Real.pi * (s + n - stripStart j) =
    2 * Real.pi * (s - stripStart j) + n * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi]

theorem circleWeight_add (s : ℝ) : circleWeight 0 s + circleWeight 1 s = 1 := by
  have h : Real.cos (2 * Real.pi * (s - 1 / 2)) = -Real.cos (2 * Real.pi * s) := by
    rw [show 2 * Real.pi * (s - 1 / 2) = 2 * Real.pi * s - Real.pi by ring, Real.cos_sub_pi]
  simp only [circleWeight, stripStart, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, h]
  have h1 := Real.neg_one_le_cos (2 * Real.pi * s)
  have h2 := Real.cos_le_one (2 * Real.pi * s)
  generalize Real.cos (2 * Real.pi * s) = x at h1 h2
  rcases le_total x (1 / 2) with ha | ha <;> rcases le_total (-1 / 2) x with hb | hb
  · rw [min_eq_right (by linarith), min_eq_right (by linarith), max_eq_right (by linarith),
      max_eq_right (by linarith)]
    ring
  · rw [min_eq_left (by linarith), min_eq_right (by linarith), max_eq_right zero_le_one,
      max_eq_left (by linarith), add_zero]
  · rw [min_eq_right (by linarith), min_eq_left (by linarith), max_eq_left (by linarith),
      max_eq_right zero_le_one, zero_add]
  · linarith

theorem sum_circleWeight (s : ℝ) : ∑ j, circleWeight j s = 1 := by
  rw [Fin.sum_univ_two, circleWeight_add]

/-- A point of non-zero weight has a translate well inside the strip. -/
theorem exists_add_mem_of_circleWeight_ne_zero {j : Fin 2} {s : ℝ} (h : circleWeight j s ≠ 0) :
    ∃ n : ℤ, s + n ∈ Icc (stripStart j + 1 / 6) (stripStart j + 5 / 6) := by
  set r := Int.fract (s - stripStart j)
  have hc : Real.cos (2 * Real.pi * r) < 1 / 2 := by
    rw [show 2 * Real.pi * r = 2 * Real.pi * (s - stripStart j) +
        ((-⌊s - stripStart j⌋ : ℤ) : ℝ) * (2 * Real.pi) by
      simp only [r, ← Int.self_sub_floor]; push_cast; ring, Real.cos_add_int_mul_two_pi]
    by_contra hn
    refine h ?_
    rw [circleWeight, max_eq_left ((min_le_right _ _).trans (by linarith [not_lt.1 hn]))]
  have hr0 := Int.fract_nonneg (s - stripStart j)
  have hr1 := Int.fract_lt_one (s - stripStart j)
  have hpi := Real.pi_pos
  refine ⟨-⌊s - stripStart j⌋, ?_⟩
  have e : s + ((-⌊s - stripStart j⌋ : ℤ) : ℝ) = stripStart j + r := by
    simp only [r, ← Int.self_sub_floor]
    push_cast
    ring
  rw [e]
  refine ⟨?_, ?_⟩
  · by_contra hlt
    have := Real.cos_le_cos_of_nonneg_of_le_pi (x := 2 * Real.pi * r) (y := Real.pi / 3)
      (by positivity) (by linarith) (by nlinarith)
    rw [Real.cos_pi_div_three] at this
    linarith
  · by_contra hlt
    have := Real.cos_le_cos_of_nonneg_of_le_pi (x := 2 * Real.pi * (1 - r)) (y := Real.pi / 3)
      (by nlinarith) (by linarith) (by nlinarith)
    rw [Real.cos_pi_div_three, mul_one_sub, Real.cos_two_pi_sub] at this
    linarith

/-- The two strips in the `i`-th direction. -/
def strip (i : Fin 3) (j : Fin 2) : Set (Fin 3 → ℝ) :=
  {t | t i ∈ Ioo (stripStart j) (stripStart j + 1)}

theorem isOpen_strip (i : Fin 3) (j : Fin 2) : IsOpen (strip i j) :=
  isOpen_Ioo.preimage (continuous_apply i)

/-- The weights split an integral over one strip of a periodic function. -/
theorem sum_setIntegral_circleWeight {F : (Fin 3 → ℝ) → ℝ} {i : Fin 3} {C : Set (Fin 3 → ℝ)}
    (hC : MeasurableSet C) (hCi : ∀ t, t + Pi.single i 1 ∈ C ↔ t ∈ C)
    (hF : ∀ t, F (t + Pi.single i 1) = F t)
    (hint : ∀ j j' : Fin 2, IntegrableOn (fun t => circleWeight j (t i) * F t) (C ∩ strip i j')) :
    ∑ j, ∫ t in C ∩ strip i j, circleWeight j (t i) * F t = ∫ t in C ∩ strip i 0, F t := by
  have h0 : strip i 0 = {t | t i ∈ Ioo (0 : ℝ) 1} := by simp [strip, stripStart]
  have h1 : strip i 1 = {t | t i ∈ Ioo (1 / 2 : ℝ) (3 / 2)} := by
    norm_num [strip, stripStart]
  have hper : ∀ t : Fin 3 → ℝ, circleWeight 1 ((t + Pi.single i (1 : ℝ) : Fin 3 → ℝ) i) *
      F (t + Pi.single i 1) = circleWeight 1 (t i) * F t := fun t => by
    rw [hF, Pi.add_apply, Pi.single_eq_same, ← Int.cast_one, circleWeight_add_int]
  have e : ∫ t in C ∩ strip i 1, circleWeight 1 (t i) * F t =
      ∫ t in C ∩ strip i 0, circleWeight 1 (t i) * F t := by
    rw [h0, h1]
    exact setIntegral_periodic_strip hC hCi hper (h0 ▸ hint 1 0) (h1 ▸ hint 1 1)
  rw [Fin.sum_univ_two, e, ← integral_add (hint 0 0) (hint 1 0)]
  refine setIntegral_congr_fun (hC.inter (isOpen_strip i 0).measurableSet) fun t _ => ?_
  simp only [← add_mul, circleWeight_add, one_mul]

end Gauge

end
