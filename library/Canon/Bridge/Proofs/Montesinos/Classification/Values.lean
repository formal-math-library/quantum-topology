/-
The values of the row of a Montesinos link: their sum and the excess of their denominators.
-/
import Canon.Lemmas.Montesinos.Polygon.Euler
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Cast.CharZero

/-!
# The values of a Montesinos row

The row of `M(e; r₁, …, rₖ)` has the values `(βⱼ, αⱼ)` followed by `(e, 1)`.  Their sum is the
Euler number `e + ∑ rⱼ`, and the excess of their denominators is `∑ (1 - 1/αⱼ) - 2`.

## Main results

* `Montesinos.sum_values`, `Montesinos.excess_eq`, `Montesinos.excess_eq_hyperbolicExcess`
-/

noncomputable section

open Montesinos.Turning

namespace Montesinos

/-- The values of the row of `M(e; r)`. -/
abbrev rowValues (e : ℤ) (r : List ℚ) : List (ℤ × ℤ) :=
  r.map (fun x : ℚ => (x.num, (x.den : ℤ))) ++ [(e, 1)]

/-- The denominators of a list, indexed cyclically. -/
def denominator (r : List ℚ) (i : ZMod r.length) : ℕ :=
  (r.getD i.val 0).den

/-- The excess `∑ (1 - 1/αⱼ) - 2` of a list. -/
def hyperbolicExcess (r : List ℚ) : ℝ :=
  (r.map fun x => 1 - 1 / (x.den : ℝ)).sum - 2

/-- The row has one value more. -/
theorem length_rowValues (e : ℤ) (r : List ℚ) : (rowValues e r).length = r.length + 1 := by
  simp

/-- The value of a tangle. -/
theorem getElem_rowValues {e : ℤ} {r : List ℚ} {j : ℕ} (hj : j < r.length) :
    (rowValues e r)[j]'(by simp; omega) = (r[j].num, (r[j].den : ℤ)) := by
  simp [List.getElem_append_left, hj]

/-- The value of the band. -/
theorem getElem_rowValues_last {e : ℤ} {r : List ℚ} :
    (rowValues e r)[r.length]'(by simp) = (e, 1) := by
  simp

/-- The denominators are positive. -/
theorem one_le_rowValues (e : ℤ) (r : List ℚ) {v : ℤ × ℤ} (hv : v ∈ rowValues e r) :
    1 ≤ v.2 := by
  rcases List.mem_append.1 hv with h | h
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 h
    have := x.den_pos
    simp only
    omega
  · simp [List.mem_singleton.1 h]

/-- The sum of the values is the Euler number. -/
theorem sum_values (e : ℤ) (r : List ℚ) :
    ∑ j : Fin (rowValues e r).length, ((rowValues e r)[j].1 : ℝ) / ((rowValues e r)[j].2 : ℝ) =
      (((e : ℚ) + r.sum : ℚ) : ℝ) := by
  have h : ∀ l : List (ℤ × ℤ), ∑ j : Fin l.length, (l[j].1 : ℝ) / (l[j].2 : ℝ) =
      (l.map fun v => (v.1 : ℝ) / (v.2 : ℝ)).sum := fun l => by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.sum_cons, ← ih]
      exact Fin.sum_univ_succ (fun j : Fin (l.length + 1) =>
        ((a :: l)[(j : ℕ)].1 : ℝ) / ((a :: l)[(j : ℕ)].2 : ℝ))
  rw [h]
  simp only [List.map_append, List.map_map, List.map_singleton, List.sum_append,
    List.sum_singleton, Int.cast_one, div_one, Rat.cast_add, Rat.cast_intCast]
  rw [add_comm, add_right_inj]
  induction r with
  | nil => simp
  | cons x r ih =>
    simp only [List.map_cons, List.sum_cons, Rat.cast_add, ih, Function.comp_apply,
      Int.cast_natCast]
    simp only [Rat.cast_def]

/-- The excess of the denominators of the row. -/
theorem excess_eq {e : ℤ} {r : List ℚ} {q : ℕ → ℕ}
    (hq : ∀ j : Fin (rowValues e r).length, (q j : ℤ) = (rowValues e r)[j].2) :
    excess (rowValues e r).length q = hyperbolicExcess r := by
  rw [length_rowValues, excess, Finset.sum_range_succ, hyperbolicExcess]
  have hlast : q r.length = 1 := by
    have h := hq ⟨r.length, by simp⟩
    rw [Fin.getElem_fin, getElem_rowValues_last] at h
    change (q r.length : ℤ) = 1 at h
    exact_mod_cast h
  rw [hlast, Nat.cast_one, div_one, sub_self, add_zero, sub_left_inj,
    ← Fin.sum_univ_eq_sum_range (fun j => 1 - 1 / (q j : ℝ)),
    show (r.map fun x => 1 - 1 / (x.den : ℝ)) = List.ofFn fun j : Fin r.length =>
      1 - 1 / (r[(j : ℕ)].den : ℝ) from List.ext_getElem (by simp) (by simp),
    List.sum_ofFn]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := hq ⟨j, by simp⟩
  rw [Fin.getElem_fin, getElem_rowValues j.2] at h
  change (q j : ℤ) = (r[(j : ℕ)].den : ℤ) at h
  rw [show q j = r[(j : ℕ)].den from by exact_mod_cast h]

/-- The denominators of the standard chain are those of the row. -/
theorem chainDenominator_eq (e : ℤ) (r : List ℚ) (j : Fin (rowValues e r).length) :
    (PolygonPlane.chainDenominator r.length (denominator r) j : ℤ) = (rowValues e r)[j].2 := by
  obtain ⟨j, hj⟩ := j
  have hj' : j < r.length + 1 := by simpa using hj
  rw [PolygonPlane.chainDenominator, Nat.mod_eq_of_lt hj', Fin.getElem_fin]
  split_ifs with h
  · have : NeZero r.length := ⟨by omega⟩
    rw [getElem_rowValues h, denominator, ZMod.val_natCast, Nat.mod_eq_of_lt h]
    simp [h]
  · obtain rfl : j = r.length := by omega
    rw [getElem_rowValues_last]
    rfl

/-- A positive excess is that of the polygon. -/
theorem excess_eq_hyperbolicExcess {r : List ℚ} [NeZero r.length] :
    ∑ i, (1 - 1 / (denominator r i : ℝ)) - 2 = hyperbolicExcess r := by
  rw [← excess_eq (e := 0) (chainDenominator_eq 0 r), length_rowValues,
    PolygonPlane.excess_chainDenominator]

end Montesinos

end
