/-
Finitely many real numbers are moved a little to pairwise different values.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Interval.Set.Infinite

/-!
# Injective perturbations of finite families of real numbers

A finite family of real numbers need not be injective, but it becomes injective after an
arbitrarily small change: the family `i ↦ x i + l * e i`, for an enumeration `e` of the indices,
is injective for all but finitely many slopes `l`.

## Main results

* `Skein.exists_injective_perturbation`: finitely many real numbers can be moved by less than
  `ε` to pairwise different values.
-/

open Set

namespace Skein

/-- Finitely many real numbers can be moved by less than `ε` to pairwise different values. -/
theorem exists_injective_perturbation {ι : Type*} [Finite ι] (x : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : ι → ℝ, Function.Injective y ∧ ∀ i, |y i - x i| < ε := by
  classical
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  -- the slopes at which two members of the moved family meet
  let bad : Set ℝ := range fun p : ι × ι =>
    (x p.2 - x p.1) / (((e p.1 : ℕ) : ℝ) - ((e p.2 : ℕ) : ℝ))
  have hbad : bad.Finite := finite_range _
  obtain ⟨l, hl, hlbad⟩ :=
    (Ioo_infinite (div_pos hε hN)).exists_notMem_finite hbad
  have hl0 : 0 < l := hl.1
  have hlε : l * ((N : ℝ) + 1) < ε := (lt_div_iff₀ hN).1 hl.2
  refine ⟨fun i => x i + l * ((e i : ℕ) : ℝ), fun i i' h => ?_, fun i => ?_⟩
  · by_contra hne
    have hd : ((e i : ℕ) : ℝ) - ((e i' : ℕ) : ℝ) ≠ 0 := by
      rw [sub_ne_zero]
      exact fun h' => hne (e.injective (Fin.ext (Nat.cast_injective h')))
    refine hlbad ⟨(i, i'), ?_⟩
    show (x i' - x i) / (((e i : ℕ) : ℝ) - ((e i' : ℕ) : ℝ)) = l
    rw [div_eq_iff hd]
    have h' : x i + l * ((e i : ℕ) : ℝ) = x i' + l * ((e i' : ℕ) : ℝ) := h
    linarith
  · have hi : ((e i : ℕ) : ℝ) < (N : ℝ) + 1 := by
      have : ((e i : ℕ) : ℝ) < (N : ℝ) := Nat.cast_lt.2 (e i).2
      linarith
    have h0 : (0 : ℝ) ≤ ((e i : ℕ) : ℝ) := Nat.cast_nonneg _
    have h1 : l * ((e i : ℕ) : ℝ) ≤ l * ((N : ℝ) + 1) := mul_le_mul_of_nonneg_left hi.le hl0.le
    show |x i + l * ((e i : ℕ) : ℝ) - x i| < ε
    rw [add_sub_cancel_left, abs_of_nonneg (mul_nonneg hl0.le h0)]
    linarith

end Skein
