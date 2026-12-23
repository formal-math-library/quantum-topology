/-
Smooth runs through values at given knots.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.FingerPath
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Smooth runs through values at knots

A run takes given values at given increasing times and goes from each to the next along the segment
between them, standing still to infinite order at every knot; it stands before the first and after
the last.  So it stands wherever a value is repeated, and its velocity is a nonnegative multiple of
the difference of the two values.

## Main definitions and results

* `FarFloer.HaydenSundberg.knotRun`, `FarFloer.HaydenSundberg.contDiff_knotRun`.
* `FarFloer.HaydenSundberg.knotRun_eq_of_mem`, `FarFloer.HaydenSundberg.exists_deriv_knotRun`.
* `FarFloer.HaydenSundberg.knotRun_mem_of_convex`.
-/

open Finset Set
open scoped ContDiff

noncomputable section

namespace FarFloer.HaydenSundberg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t : ℕ → ℝ} {v : ℕ → E} {n k : ℕ}
  {u : ℝ}

/-- The run through the values `v 0, …, v n` at the times `t 0, …, t n`. -/
def knotRun (t : ℕ → ℝ) (v : ℕ → E) (n : ℕ) (u : ℝ) : E :=
  v 0 + ∑ i ∈ range n, Real.smoothTransition ((u - t i) / (t (i + 1) - t i)) • (v (i + 1) - v i)

/-- The run is smooth. -/
theorem contDiff_knotRun : ContDiff ℝ ∞ (knotRun t v n) :=
  contDiff_const.add (ContDiff.sum fun _ _ =>
    (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _)).smul contDiff_const)

variable (ht : ∀ i < n, t i < t (i + 1))
include ht

/-- The knots increase. -/
theorem knot_le {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : t i ≤ t j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (ht j (by omega)).le

/-- Before the first knot the run stands at the first value. -/
theorem knotRun_of_le (hu : u ≤ t 0) : knotRun t v n u = v 0 := by
  rw [knotRun, Finset.sum_eq_zero fun i hi => ?_, add_zero]
  have hi' := Finset.mem_range.1 hi
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (by linarith [knot_le ht (Nat.zero_le i) hi'.le]) (by linarith [ht i hi'])), zero_smul]

/-- After the last knot it stands at the last value. -/
theorem knotRun_of_ge (hu : t n ≤ u) : knotRun t v n u = v n := by
  rw [knotRun, Finset.sum_congr rfl fun i hi => ?_, Finset.sum_range_sub, add_sub_cancel]
  have hi' := Finset.mem_range.1 hi
  rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith [ht i hi'])).2
    (by linarith [knot_le ht (show i + 1 ≤ n from hi') le_rfl])), one_smul]

/-- **Between two knots the run is on the segment of their values.** -/
theorem knotRun_eq_of_mem (hk : k < n) (h : t k ≤ u) (h' : u ≤ t (k + 1)) :
    knotRun t v n u =
      v k + Real.smoothTransition ((u - t k) / (t (k + 1) - t k)) • (v (k + 1) - v k) := by
  have hbelow : ∑ i ∈ range k, Real.smoothTransition ((u - t i) / (t (i + 1) - t i)) •
      (v (i + 1) - v i) = v k - v 0 := by
    rw [← Finset.sum_range_sub]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith [ht i (by omega)])).2
      (by linarith [knot_le ht (show i + 1 ≤ k by omega) hk.le])), one_smul]
  have habove : ∑ i ∈ Finset.Ico (k + 1) n,
      Real.smoothTransition ((u - t i) / (t (i + 1) - t i)) • (v (i + 1) - v i) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨hi, hi'⟩ := Finset.mem_Ico.1 hi
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by linarith [knot_le ht hi hi'.le]) (by linarith [ht i hi'])), zero_smul]
  rw [knotRun, ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hk), Finset.sum_range_succ,
    hbelow, habove]
  abel

/-- Where a value is repeated the run stands. -/
theorem knotRun_eq_of_eq (hk : k < n) (hv : v (k + 1) = v k) (h : t k ≤ u) (h' : u ≤ t (k + 1)) :
    knotRun t v n u = v k := by
  rw [knotRun_eq_of_mem ht hk h h', hv, sub_self, smul_zero, add_zero]

/-- Between two knots the run is a point of the segment of their values. -/
theorem knotRun_mem_segment (hk : k < n) (h : t k ≤ u) (h' : u ≤ t (k + 1)) :
    knotRun t v n u ∈ segment ℝ (v k) (v (k + 1)) := by
  rw [knotRun_eq_of_mem ht hk h h', segment_eq_image']
  exact ⟨_, ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, rfl⟩

/-- **Over a block of knots the run stays in a convex set that holds their values.** -/
theorem knotRun_mem_of_convex {s : Set E} (hs : Convex ℝ s) {a b : ℕ} (hb : b ≤ n)
    (hv : ∀ i, a ≤ i → i ≤ b → v i ∈ s) (hab : a ≤ b) (h : t a ≤ u) (h' : u ≤ t b) :
    knotRun t v n u ∈ s := by
  induction b, hab using Nat.le_induction with
  | base =>
    rcases Nat.lt_or_ge a n with han | han
    · rw [knotRun_eq_of_mem ht han h (h'.trans (ht a han).le),
        Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
          (by linarith [ht a han])), zero_smul, add_zero]
      exact hv a le_rfl le_rfl
    · obtain rfl : a = n := le_antisymm hb han
      rw [knotRun_of_ge ht h]
      exact hv a le_rfl le_rfl
  | succ b hab ih =>
    rcases le_or_gt u (t b) with hu | hu
    · exact ih (by omega) (fun i h₁ h₂ => hv i h₁ (by omega)) hu
    · exact hs.segment_subset (hv b hab (by omega)) (hv (b + 1) (by omega) le_rfl)
        (knotRun_mem_segment ht (by omega) hu.le h')

/-- Everywhere the run is on one of its segments. -/
theorem exists_knotRun_mem_segment (hn : 0 < n) (u : ℝ) :
    ∃ i < n, knotRun t v n u ∈ segment ℝ (v i) (v (i + 1)) := by
  classical
  rcases le_or_gt u (t 0) with h | h
  · exact ⟨0, hn, by rw [knotRun_of_le ht h]; exact left_mem_segment ℝ _ _⟩
  rcases le_or_gt (t n) u with h' | h'
  · refine ⟨n - 1, by omega, ?_⟩
    rw [knotRun_of_ge ht h', show n - 1 + 1 = n by omega]
    exact right_mem_segment ℝ _ _
  have hex : ∃ j, u ≤ t j := ⟨n, h'.le⟩
  have hj0 : Nat.find hex ≠ 0 := fun e => (not_le.2 h) (by simpa [e] using Nat.find_spec hex)
  have hjn : Nat.find hex ≤ n := Nat.find_le h'.le
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  refine ⟨i, by omega, knotRun_mem_segment ht (by omega) ?_ ?_⟩
  · exact (not_le.1 (Nat.find_min hex (show i < Nat.find hex by omega))).le
  · simpa [hi] using Nat.find_spec hex

/-- **Between two knots the velocity is a nonnegative multiple of the difference of their
values.** -/
theorem exists_deriv_knotRun (hk : k < n) (h : t k ≤ u) (h' : u ≤ t (k + 1)) :
    ∃ a ≥ (0 : ℝ), HasDerivAt (knotRun t v n) (a • (v (k + 1) - v k)) u := by
  have hd : ∀ i, HasDerivAt (fun x => Real.smoothTransition ((x - t i) / (t (i + 1) - t i)))
      (deriv Real.smoothTransition ((u - t i) / (t (i + 1) - t i)) / (t (i + 1) - t i)) u := by
    intro i
    simpa [div_eq_mul_inv, Function.comp_def] using
      ((((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)) _).hasDerivAt.comp u
        (((hasDerivAt_id u).sub_const (t i)).div_const (t (i + 1) - t i)))
  refine ⟨deriv Real.smoothTransition ((u - t k) / (t (k + 1) - t k)) / (t (k + 1) - t k),
    div_nonneg Real.smoothTransition.monotone.deriv_nonneg (by linarith [ht k hk]), ?_⟩
  refine ((HasDerivAt.fun_sum fun i _ => (hd i).smul_const (v (i + 1) - v i)).const_add
    (v 0)).congr_deriv ?_
  refine Finset.sum_eq_single k (fun i hi hik => ?_) fun hni => absurd (Finset.mem_range.2 hk) hni
  have hi' := Finset.mem_range.1 hi
  have hflat : deriv Real.smoothTransition ((u - t i) / (t (i + 1) - t i)) = 0 := by
    rcases lt_or_gt_of_ne hik with hlt | hlt
    · have hx : 1 ≤ (u - t i) / (t (i + 1) - t i) := (one_le_div (by linarith [ht i hi'])).2
        (by linarith [knot_le ht (show i + 1 ≤ k by omega) hk.le])
      exact IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun y => by
        rw [Real.smoothTransition.one_of_one_le hx]; exact Real.smoothTransition.le_one y)
    · have hx : (u - t i) / (t (i + 1) - t i) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (by linarith [knot_le ht (show k + 1 ≤ i by omega) hi'.le]) (by linarith [ht i hi'])
      exact IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun y => by
        rw [Real.smoothTransition.zero_of_nonpos hx]; exact Real.smoothTransition.nonneg y)
  rw [hflat, zero_div, zero_smul]

end FarFloer.HaydenSundberg

end
