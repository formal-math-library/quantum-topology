/-
The loops around the marked points of the sphere as words in the intervals between these points.
-/
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Words in the intervals between marked points

Points `0, …, N - 1` of a line cut it into intervals.  A loop around the point `j` crosses the
interval on its left and comes back through the interval on its right.

## Main results

* `DefectTQFT.RTDefect.ker_crossWord`: the only relation between these loops on the sphere is that
  their product is trivial.
-/

noncomputable section

namespace DefectTQFT.RTDefect

variable {N : ℕ}

/-- The letter of the interval between `i - 1` and `i`.  The two outer intervals meet at infinity
and have no letter. -/
def gap (N i : ℕ) : FreeGroup (Fin (N - 1)) :=
  if h : 0 < i ∧ i < N then .of ⟨i - 1, by omega⟩ else 1

/-- The word in the intervals of a word in the loops around the points. -/
def crossWord (N : ℕ) : FreeGroup (Fin N) →* FreeGroup (Fin (N - 1)) :=
  FreeGroup.lift fun j => gap N j * (gap N (j + 1))⁻¹

@[simp]
theorem gap_zero : gap N 0 = 1 := by simp [gap]

@[simp]
theorem gap_self : gap N N = 1 := by simp [gap]

@[simp]
theorem crossWord_of (j : Fin N) : crossWord N (.of j) = gap N j * (gap N (j + 1))⁻¹ :=
  FreeGroup.lift_apply_of

/-- The first loops together cross the first interval and come back behind them. -/
theorem crossWord_prod_take {i : ℕ} (hi : i ≤ N) :
    crossWord N (((List.finRange N).take i).map FreeGroup.of).prod = (gap N i)⁻¹ := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h : i < (List.finRange N).length := by simpa using Nat.lt_of_succ_le hi
    rw [List.take_succ_eq_append_getElem h, List.map_append, List.prod_append, map_mul,
      ih (by omega)]
    simp

/-- A loop around a point after the loops before it. -/
theorem prod_take_succ (j : Fin N) : (((List.finRange N).take (j + 1)).map FreeGroup.of).prod =
    (((List.finRange N).take j).map FreeGroup.of).prod * FreeGroup.of j := by
  rw [List.take_succ_eq_append_getElem (by simp), List.map_append, List.prod_append]
  simp

/-- Every word in the intervals comes from loops. -/
theorem crossWord_surjective (N : ℕ) : Function.Surjective (crossWord N) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← FreeGroup.closure_range_of, Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  refine ⟨(((List.finRange N).take (i + 1)).map FreeGroup.of).prod⁻¹, ?_⟩
  rw [map_inv, crossWord_prod_take (by omega), inv_inv, gap, dif_pos (by omega)]
  rfl

/-- **The loops around the points** satisfy one relation on the sphere: their product is trivial. -/
theorem ker_crossWord (N : ℕ) : (crossWord N).ker =
    Subgroup.normalClosure {((List.finRange N).map FreeGroup.of).prod} := by
  set K := Subgroup.normalClosure {((List.finRange N).map FreeGroup.of).prod} with hK
  let s : FreeGroup (Fin (N - 1)) →* FreeGroup (Fin N) :=
    FreeGroup.lift fun i => (((List.finRange N).take (i + 1)).map FreeGroup.of).prod⁻¹
  have hprod : QuotientGroup.mk' K ((List.finRange N).map FreeGroup.of).prod = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)
  have hs {i : ℕ} (hi : i ≤ N) : QuotientGroup.mk' K (s (gap N i)) =
      (QuotientGroup.mk' K (((List.finRange N).take i).map FreeGroup.of).prod)⁻¹ := by
    rw [gap]
    split_ifs with h
    · rw [show s (.of _) = _ from FreeGroup.lift_apply_of, map_inv]
      simp [Nat.sub_add_cancel (show 1 ≤ i from h.1)]
    · obtain rfl | rfl : i = 0 ∨ i = N := by omega
      · simp
      · rw [List.take_of_length_le (by simp), hprod]
        simp
  refine le_antisymm (fun g hg => ?_) (Subgroup.normalClosure_le_normal ?_)
  · have h : (QuotientGroup.mk' K).comp (s.comp (crossWord N)) = QuotientGroup.mk' K := by
      refine FreeGroup.ext_hom _ _ fun j => ?_
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, crossWord_of, map_mul, map_mul, map_inv,
        map_inv, hs j.2.le, hs j.2, prod_take_succ, map_mul, inv_inv, inv_mul_cancel_left]
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, ← h, MonoidHom.comp_apply,
      MonoidHom.comp_apply, MonoidHom.mem_ker.1 hg, map_one, map_one]
  · rintro _ rfl
    have h := crossWord_prod_take (N := N) le_rfl
    rwa [List.take_of_length_le (by simp), gap_self, inv_one] at h

end DefectTQFT.RTDefect
