/-
The shift of a label and the labels of a class in a window.
-/
import Canon.Lemmas.KnotFloer.PlusCone.SurgeryEuler
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Labels and their shifts

The labels of the class `i` of `P / q` are the integers `N` congruent to `i` modulo `P`; the shift
of the label `N` is that of its cone at `⌊N / P⌋`.  It vanishes on `[0, P)` and grows by twice the
block `⌊N / q⌋` from `N` to `N + P`.

## Main definitions

* `FarFloer.Cosmetic.labelShift`: the shift of a label.

## Main results

* `FarFloer.Cosmetic.labelShift_eq_zero`, `FarFloer.Cosmetic.labelShift_add`: the recurrence.
* `FarFloer.Cosmetic.sum_labels`: a class as a residue of a window.
-/

noncomputable section

open KnotFloer Finset

namespace FarFloer.Cosmetic

open KnotFloer.SurgeryFormula

/-- The shift of the label `N` in the cone of its class. -/
def labelShift (P q N : ℤ) : ℤ :=
  coneShift (fun m => (N % P + P * m) / q) 1 (N / P)

variable {P q : ℤ}

/-- The shift of the label `i + P n` of the class `i`. -/
theorem labelShift_class (hP : 0 < P) {i : ℤ} (hi : 0 ≤ i) (hiP : i < P) (n : ℤ) :
    labelShift P q (i + P * n) = coneShift (fun m => (i + P * m) / q) 1 n := by
  rw [labelShift, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hi hiP,
    Int.add_mul_ediv_left _ _ hP.ne', Int.ediv_eq_zero_of_lt hi hiP, zero_add]

/-- It vanishes on `[0, P)`. -/
theorem labelShift_eq_zero {N : ℤ} (h : 0 ≤ N) (h' : N < P) : labelShift P q N = 0 := by
  rw [labelShift, Int.ediv_eq_zero_of_lt h h']
  simp [coneShift]

/-- **The recurrence.** -/
theorem labelShift_add (hP : 0 < P) (N : ℤ) :
    labelShift P q (N + P) = labelShift P q N + 2 * (N / q) := by
  have h1 : (N + P) % P = N % P := Int.add_emod_right N P
  have h2 : (N + P) / P = N / P + 1 := Int.add_ediv_of_dvd_right (dvd_refl P) |>.trans (by
    rw [Int.ediv_self hP.ne'])
  rw [labelShift, h1, h2, coneShift_succ, Int.emod_add_mul_ediv]
  rfl

/-- **A class is a residue of the window**: a sum over the labels `i + P n` of what vanishes at
the blocks outside `[-B, B)` is a sum over the residue of `i` in `[-q B, q B)`. -/
theorem sum_labels {β : Type*} [AddCommMonoid β] (hP : 1 ≤ P) (hq : 0 < q) {i : ℤ} (hi : 0 ≤ i)
    (hiP : i < P) {B : ℤ} (F : ℤ → β) (hF : ∀ N, N / q ∉ Ico (-B) B → F N = 0) :
    ∑ n ∈ Ico (-(q * B)) (q * B), F (i + P * n) =
      ∑ N ∈ Ico (-(q * B)) (q * B) with N % P = i, F N := by
  refine Finset.sum_bij_ne_zero (fun n _ _ => i + P * n) (fun n _ hn => ?_)
    (fun a _ _ b _ _ h => mul_left_cancel₀ (by omega : P ≠ 0) (add_left_cancel h))
    (fun N hN hne => ?_) fun _ _ _ => rfl
  · have hs : (i + P * n) / q ∈ Ico (-B) B := by_contra fun h => hn (hF _ h)
    rw [mem_Ico] at hs
    refine mem_filter.2 ⟨mem_Ico.2 ⟨?_, ?_⟩, ?_⟩
    · linarith [(Int.le_ediv_iff_mul_le hq).1 hs.1]
    · linarith [(Int.ediv_lt_iff_lt_mul hq).1 hs.2]
    · rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hi hiP]
  · obtain ⟨hN, hNi⟩ := mem_filter.1 hN
    rw [mem_Ico] at hN
    have hrec : i + P * (N / P) = N := by rw [← hNi]; exact Int.emod_add_mul_ediv N P
    refine ⟨N / P, mem_Ico.2 ⟨?_, ?_⟩, by rwa [hrec], hrec⟩
    · refine (Int.le_ediv_iff_mul_le (by omega)).2 ?_
      nlinarith
    · refine (Int.ediv_lt_iff_lt_mul (by omega)).2 ?_
      nlinarith

end FarFloer.Cosmetic

end
