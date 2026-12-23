/-
The arcs of a circle cut at finitely many points.
-/
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The arcs of a circle cut at finitely many points

A circle of length `2π` is cut at the points `s 0 < s 1 < ⋯ < s c = s 0 + 2π`.  The open arcs
`(s e.castSucc, s e.succ)`, for `e : Fin c`, and the cut points `s e.succ` are pairwise different
points of the circle: no two of them differ by an integer multiple of `2π`.

## Main statements

* `PeriodicArcs.exists_rotate_eq`: the end of an arc is the start of the next one, up to the
  period.
* `PeriodicArcs.not_exists_int_of_mem_Ioo`, `PeriodicArcs.not_exists_int_of_mem_Ioo_succ`,
  `PeriodicArcs.not_exists_int_succ`: points of different arcs, points of arcs and cut points, and
  different cut points are different points of the circle.
* `PeriodicArcs.deriv_ne_zero_of_mem_Ioo`: a function whose critical points are the cut points
  has no critical point inside an arc.
-/

open scoped ContDiff Topology
open Set Filter

namespace PeriodicArcs

variable {h : ℝ → ℝ} {c : ℕ} {s : Fin (c + 1) → ℝ}

/-- Two real numbers that differ by an integer multiple of `2π` and by less than `2π` in
absolute value are equal. -/
theorem eq_of_sub_eq_int_mul {a b : ℝ} {k : ℤ} (hk : a - b = k * (2 * Real.pi))
    (h₁ : -(2 * Real.pi) < a - b) (h₂ : a - b < 2 * Real.pi) : a = b := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hk0 : k = 0 := by
    have h3 : (-1 : ℝ) < k := by
      by_contra hcon
      have : (k : ℝ) * (2 * Real.pi) ≤ -1 * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right (not_lt.mp hcon) hpi.le
      linarith
    have h4 : (k : ℝ) < 1 := by
      by_contra hcon
      have : 1 * (2 * Real.pi) ≤ (k : ℝ) * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right (not_lt.mp hcon) hpi.le
      linarith
    have h5 : -1 < k := by exact_mod_cast h3
    have h6 : k < 1 := by exact_mod_cast h4
    omega
  rw [hk0, Int.cast_zero, zero_mul] at hk
  linarith

/-- Every cut point lies between the first cut point and its translate by the period. -/
theorem le_and_le_add (hs : StrictMono s) (hlast : s (Fin.last c) = s 0 + 2 * Real.pi)
    (i : Fin (c + 1)) : s 0 ≤ s i ∧ s i ≤ s 0 + 2 * Real.pi :=
  ⟨hs.monotone (Fin.zero_le i), hlast ▸ hs.monotone (Fin.le_last i)⟩

/-- The end of the arc number `e` is the start of the next arc in the cyclic order, up to the
period. -/
theorem exists_rotate_eq (hlast : s (Fin.last c) = s 0 + 2 * Real.pi) (e : Fin c) :
    ∃ k : ℤ, s e.succ = s (finRotate c e).castSucc + k * (2 * Real.pi) := by
  cases c with
  | zero => exact e.elim0
  | succ n =>
    by_cases he : e = Fin.last n
    · refine ⟨1, ?_⟩
      subst he
      rw [finRotate_last, Fin.succ_last, Fin.castSucc_zero, hlast, Int.cast_one, one_mul]
    · refine ⟨0, ?_⟩
      have hrot : (finRotate (n + 1) e).castSucc = e.succ := by
        ext
        rw [Fin.val_castSucc, coe_finRotate_of_ne_last he, Fin.val_succ]
      rw [hrot, Int.cast_zero, zero_mul, add_zero]

/-- Points of two different open arcs are different points of the circle. -/
theorem not_exists_int_of_mem_Ioo (hs : StrictMono s)
    (hlast : s (Fin.last c) = s 0 + 2 * Real.pi) {e f : Fin c} (hef : e ≠ f) {x x' : ℝ}
    (hx : x ∈ Ioo (s e.castSucc) (s e.succ)) (hx' : x' ∈ Ioo (s f.castSucc) (s f.succ)) :
    ¬ ∃ k : ℤ, x - x' = k * (2 * Real.pi) := by
  rintro ⟨k, hk⟩
  have h1 := le_and_le_add hs hlast e.castSucc
  have h2 := le_and_le_add hs hlast e.succ
  have h3 := le_and_le_add hs hlast f.castSucc
  have h4 := le_and_le_add hs hlast f.succ
  have hxx : x = x' :=
    eq_of_sub_eq_int_mul hk (by linarith [hx.1, hx'.2]) (by linarith [hx.2, hx'.1])
  rcases lt_or_gt_of_ne hef with hlt | hlt
  · have h5 : s e.succ ≤ s f.castSucc := hs.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
    linarith [hx.2, hx'.1]
  · have h5 : s f.succ ≤ s e.castSucc := hs.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
    linarith [hx.1, hx'.2]

/-- A point of an open arc is not an end of an arc, as a point of the circle. -/
theorem not_exists_int_of_mem_Ioo_succ (hs : StrictMono s)
    (hlast : s (Fin.last c) = s 0 + 2 * Real.pi) (g e : Fin c) {x : ℝ}
    (hx : x ∈ Ioo (s g.castSucc) (s g.succ)) :
    ¬ ∃ k : ℤ, x - s e.succ = k * (2 * Real.pi) := by
  rintro ⟨k, hk⟩
  have h1 := le_and_le_add hs hlast g.castSucc
  have h2 := le_and_le_add hs hlast g.succ
  have h3 := le_and_le_add hs hlast e.succ
  have h4 : s 0 < s e.succ := hs (Fin.succ_pos e)
  have hxe : x = s e.succ :=
    eq_of_sub_eq_int_mul hk (by linarith [hx.1]) (by linarith [hx.2])
  rw [hxe] at hx
  have h5 : g.castSucc < e.succ := hs.lt_iff_lt.mp hx.1
  have h6 : e.succ < g.succ := hs.lt_iff_lt.mp hx.2
  rw [Fin.castSucc_lt_succ_iff] at h5
  rw [Fin.succ_lt_succ_iff] at h6
  exact absurd h6 (not_lt.mpr h5)

/-- The ends of two different arcs are different points of the circle. -/
theorem not_exists_int_succ (hs : StrictMono s)
    (hlast : s (Fin.last c) = s 0 + 2 * Real.pi) {e e' : Fin c} (hee : e ≠ e') :
    ¬ ∃ k : ℤ, s e.succ - s e'.succ = k * (2 * Real.pi) := by
  rintro ⟨k, hk⟩
  have h1 := le_and_le_add hs hlast e.succ
  have h2 := le_and_le_add hs hlast e'.succ
  have h3 : s 0 < s e.succ := hs (Fin.succ_pos e)
  have h4 : s 0 < s e'.succ := hs (Fin.succ_pos e')
  have hss : s e.succ = s e'.succ :=
    eq_of_sub_eq_int_mul hk (by linarith) (by linarith)
  exact hee (Fin.succ_injective c (hs.injective hss))

/-- There is no critical point inside an arc. -/
theorem deriv_ne_zero_of_mem_Ioo (hs : StrictMono s)
    (hlast : s (Fin.last c) = s 0 + 2 * Real.pi)
    (hcrit : ∀ x, deriv h x = 0 ↔ ∃ (e : Fin c) (k : ℤ), x = s e.castSucc + k * (2 * Real.pi))
    (e : Fin c) {x : ℝ} (hx : x ∈ Ioo (s e.castSucc) (s e.succ)) : deriv h x ≠ 0 := by
  intro h0
  obtain ⟨e', k, hk⟩ := (hcrit x).mp h0
  cases c with
  | zero => exact e.elim0
  | succ n =>
    by_cases he' : e' = 0
    · subst he'
      refine not_exists_int_of_mem_Ioo_succ hs hlast e (Fin.last n) hx ⟨k - 1, ?_⟩
      rw [Fin.succ_last, hlast, hk, Fin.castSucc_zero]
      push_cast
      ring
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero he'
      refine not_exists_int_of_mem_Ioo_succ hs hlast e j.castSucc hx ⟨k, ?_⟩
      rw [hk, Fin.succ_castSucc]
      ring

end PeriodicArcs
