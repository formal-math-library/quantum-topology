/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

/-!
# The flips of a crossing, in a window

A crossing exchanges two neighbouring slits `a b` and `c e` between the neighbours `p` and `q`.
Ten triangles with these corners and the bottom and the top of the page change by nine flips; at
the end they are the first ten with the two slits exchanged.  Every triangle lists its corners
anticlockwise from the lowest one in the order `bot`, `a`, `c`, `q`, `p`, `b`, `e`, `top`.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.Local`, `window`: the corners and the ten triangles
  after some flips.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.sum_circuit_window`: the boundary does not change.
-/

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Stages

/-- The corners of the window of a crossing. -/
inductive Local where
  | bot | top | a | b | c | e | p | q
  deriving DecidableEq

instance : Fintype Local :=
  ⟨{.bot, .top, .a, .b, .c, .e, .p, .q}, fun x => by cases x <;> simp⟩

/-- The ten triangles before the crossing. -/
def windowStart : Fin 10 → Fin 3 → Local :=
  ![![.bot, .a, .p], ![.a, .top, .p], ![.bot, .b, .a], ![.a, .b, .top], ![.bot, .c, .b],
    ![.c, .top, .b], ![.bot, .e, .c], ![.c, .e, .top], ![.bot, .q, .e], ![.q, .top, .e]]

/-- The two triangles made by a flip, with their places. -/
def flipped : Fin 9 → (Fin 10 × (Fin 3 → Local)) × (Fin 10 × (Fin 3 → Local))
  | 0 => ((6, ![.c, .b, .e]), (4, ![.bot, .e, .b]))
  | 1 => ((3, ![.a, .b, .c]), (5, ![.a, .c, .top]))
  | 2 => ((1, ![.c, .top, .p]), (5, ![.a, .c, .p]))
  | 3 => ((8, ![.bot, .q, .b]), (4, ![.q, .e, .b]))
  | 4 => ((6, ![.a, .b, .e]), (3, ![.a, .e, .c]))
  | 5 => ((4, ![.b, .top, .e]), (9, ![.q, .top, .b]))
  | 6 => ((6, ![.a, .b, .top]), (4, ![.a, .top, .e]))
  | 7 => ((0, ![.bot, .a, .c]), (5, ![.bot, .c, .p]))
  | 8 => ((0, ![.bot, .e, .c]), (3, ![.bot, .a, .e]))

/-- The ten triangles after `k` flips. -/
def window : ℕ → Fin 10 → Fin 3 → Local
  | 0 => windowStart
  | k + 1 => if h : k < 9 then
      Function.update (Function.update (window k) (flipped ⟨k, h⟩).1.1 (flipped ⟨k, h⟩).1.2)
        (flipped ⟨k, h⟩).2.1 (flipped ⟨k, h⟩).2.2
    else window k

/-- The exchange of the two slits. -/
def exchange : Local → Local
  | .a => .c
  | .c => .a
  | .b => .e
  | .e => .b
  | x => x

/-- The places of the last ten triangles among the first. -/
def closingPlace : Fin 10 → Fin 10 :=
  ![2, 1, 6, 4, 5, 0, 7, 3, 8, 9]

/-- The number of times a pair of corners is an edge, less the times it is one backwards. -/
def netEdges (t : Fin 10 → Fin 3 → Local) (x y : Local) : ℤ :=
  ∑ j, ∑ l : Fin 3, ((if t j l = x ∧ t j (l + 1) = y then 1 else 0) -
    if t j l = y ∧ t j (l + 1) = x then 1 else 0)

theorem netEdges_window : ∀ k : Fin 10, ∀ x y,
    netEdges (window k) x y = netEdges windowStart x y := by
  -- one triangle enters and leaves at a time, so only the four triangles of a flip are computed
  let one : (Fin 3 → Local) → Local → Local → ℤ := fun v x y =>
    ∑ l : Fin 3, ((if v l = x ∧ v (l + 1) = y then 1 else 0) -
      if v l = y ∧ v (l + 1) = x then 1 else 0)
  have hupd : ∀ t i v x y,
      netEdges (Function.update t i v) x y + one (t i) x y = netEdges t x y + one v x y := by
    intro t i v x y
    have h : ∀ s : Fin 10 → Fin 3 → Local,
        netEdges s x y = one (s i) x y + ∑ j ∈ Finset.univ.erase i, one (s j) x y := fun s =>
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    rw [h (Function.update t i v), h t, Function.update_self, Finset.sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
    ring
  have hflip : ∀ k : Fin 9, (flipped k).2.1 ≠ (flipped k).1.1 ∧ ∀ x y,
      one (window k (flipped k).1.1) x y + one (window k (flipped k).2.1) x y =
        one (flipped k).1.2 x y + one (flipped k).2.2 x y := by decide +kernel
  intro k x y
  obtain ⟨n, hn⟩ := k
  induction n with
  | zero => rfl
  | succ m ih =>
    have hm : m < 9 := Nat.lt_of_succ_lt_succ hn
    have h₁ := hupd (window m) (flipped ⟨m, hm⟩).1.1 (flipped ⟨m, hm⟩).1.2 x y
    have h₂ := hupd (Function.update (window m) (flipped ⟨m, hm⟩).1.1 (flipped ⟨m, hm⟩).1.2)
      (flipped ⟨m, hm⟩).2.1 (flipped ⟨m, hm⟩).2.2 x y
    rw [Function.update_of_ne (hflip ⟨m, hm⟩).1] at h₂
    simp only [window, dif_pos hm]
    have h₃ := (hflip ⟨m, hm⟩).2 x y
    have h₄ := ih (Nat.lt_of_succ_lt hn)
    simp only at h₄ h₃ ⊢
    omega

/-- **The flips keep the boundary of the window.** -/
theorem sum_circuit_window (k : Fin 10) (f : Local → Local → ℤ) (hf : ∀ x y, f y x = -f x y) :
    ∑ j, ∑ l : Fin 3, f (window k j l) (window k j (l + 1)) =
      ∑ j, ∑ l : Fin 3, f (windowStart j l) (windowStart j (l + 1)) := by
  have key : ∀ t : Fin 10 → Fin 3 → Local,
      2 * ∑ j, ∑ l : Fin 3, f (t j l) (t j (l + 1)) = ∑ x, ∑ y, netEdges t x y * f x y := by
    intro t
    have hpick : ∀ u v, ∑ x, ∑ y, (if u = x ∧ v = y then f x y else 0) = f u v := fun u v => by
      rw [Fintype.sum_eq_single u fun x hx => by simp [Ne.symm hx],
        Fintype.sum_eq_single v fun y hy => by simp [Ne.symm hy]]
      simp
    calc 2 * ∑ j, ∑ l : Fin 3, f (t j l) (t j (l + 1))
        = ∑ j, ∑ l : Fin 3, ∑ x, ∑ y, ((if t j l = x ∧ t j (l + 1) = y then f x y else 0) -
            if t j (l + 1) = x ∧ t j l = y then f x y else 0) := by
          simp only [Finset.sum_sub_distrib, hpick, Finset.mul_sum]
          simp only [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
          rw [hf (t j l) (t j (l + 1))]
          ring
      _ = _ := by
          simp only [netEdges, Finset.sum_mul, sub_mul, ite_mul, one_mul, zero_mul]
          rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
          simp only [and_comm]
  refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
  simp only [key, netEdges_window]

end DefectTQFT.SurgeryHQFT.OpenBook.Stages

end
