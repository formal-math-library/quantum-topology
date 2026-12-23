/-
The states of the lines are fixed by what the slab regions receive.
-/
import Canon.Lemmas.BorderedKnot.Regions.Flows

/-!
# The load of a slab region

The load of a slab region is the number of its free intervals on the line above and of its
occupied ones on the line below.  In a knot diagram the states of the lines are fixed by the
loads, since the difference of two families with the same loads is a cycle that vanishes at the
left of a line.

## Main results

* `BorderedKnot.Regions.eq_of_load_eq`: the loads fix the states.
-/

namespace BorderedKnot.Regions

open Diagram Diagram.Sliced BorderedKnot.StateSum Finset

variable {w : List (List Elementary)} {o : List (List Bool)}

/-- The load of the region `n` of a slab with the piece `e` at `p`, between the states `y` above
and `x` below it. -/
def load (e : Elementary) (p mt mb : ℕ) (y x : Finset ℕ) (n : ℕ) : ℕ :=
  ((range (mt + 1)).filter fun a => topNode e p a = n ∧ a ∉ y).card +
    ((range (mb + 1)).filter fun a => botNode e p a = n ∧ a ∈ x).card

/-- The load of a region of the row `j`. -/
def rowLoad (w : List (List Elementary)) (x : ℕ → Finset ℕ) (j n : ℕ) : ℕ :=
  load (piece w j) (place w j) (simpleEnds (layer w j) true) (simpleEnds (layer w (j + 1)) true)
    (x j) (x (j + 1)) n

/-- The difference of two families of states, on the intervals between the rows. -/
def stateDiff (w : List (List Elementary)) (x x' : ℕ → Finset ℕ) (e : Edge w) : ℚ :=
  (if e.2.val ∈ x (e.1.val + 1) then 1 else 0) - if e.2.val ∈ x' (e.1.val + 1) then 1 else 0

/-- A sum over the intervals of one line as a count. -/
theorem sum_fibre (m n : ℕ) (f : ℕ → ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ a : Fin (m + 1), if f a.val = n then (if P a.val then (1 : ℚ) else 0) else 0) =
      (((range (m + 1)).filter fun a => f a = n ∧ P a).card : ℚ) := by
  rw [Fin.sum_univ_eq_sum_range (fun a => if f a = n then (if P a then (1 : ℚ) else 0) else 0)]
  simp [← ite_and, sum_boole]

/-- The free and the occupied intervals of a line in a fibre. -/
theorem card_fibre_add (m n : ℕ) (f : ℕ → ℕ) (y : Finset ℕ) :
    ((range (m + 1)).filter fun a => f a = n ∧ a ∈ y).card +
      ((range (m + 1)).filter fun a => f a = n ∧ a ∉ y).card =
        ((range (m + 1)).filter fun a => f a = n).card := by
  rw [← card_union_of_disjoint]
  · congr 1
    ext a
    simp only [mem_union, mem_filter]
    tauto
  · exact disjoint_filter.2 fun a _ h₁ h₂ => h₂.2 h₁.2

/-- The occupied intervals of a line in a region above it, as a sum over the intervals. -/
theorem sum_upperEnd (hd : IsRowDiagram w o) (z z' : ℕ → Finset ℕ) {j n : ℕ} (hj : j < w.length)
    (hn : n < slabCount w j) (hlast : z w.length = z' w.length) :
    (∑ e : Edge w, if upperEnd hd e = ⟨⟨j, hj⟩, ⟨n, hn⟩⟩ then stateDiff w z z' e else 0) =
      (((range (simpleEnds (layer w (j + 1)) true + 1)).filter fun a =>
          botNode (piece w j) (place w j) a = n ∧ a ∈ z (j + 1)).card : ℚ) -
        ((range (simpleEnds (layer w (j + 1)) true + 1)).filter fun a =>
          botNode (piece w j) (place w j) a = n ∧ a ∈ z' (j + 1)).card := by
  classical
  rw [Fintype.sum_sigma]
  by_cases h : j + 1 < w.length
  · rw [sum_eq_single ⟨j, by omega⟩, ← sum_fibre, ← sum_fibre, ← sum_sub_distrib]
    · refine sum_congr rfl fun a _ => ?_
      simp only [upperEnd, stateDiff, Sigma.mk.injEq, heq_eq_eq, Fin.ext_iff, true_and]
      split_ifs <;> norm_num
    · intro i _ hi
      refine sum_eq_zero fun a _ => if_neg fun e => hi ?_
      exact Fin.ext (Fin.ext_iff.1 (Sigma.ext_iff.1 e).1 : i.val = j)
    · simp
  · rw [show j + 1 = w.length by omega, hlast, sub_self]
    refine sum_eq_zero fun i _ => sum_eq_zero fun a _ => if_neg fun e => ?_
    have : i.val = j := Fin.ext_iff.1 (Sigma.ext_iff.1 e).1
    omega

/-- The occupied intervals of a line in a region below it, as a sum over the intervals. -/
theorem sum_lowerEnd (hd : IsRowDiagram w o) (z z' : ℕ → Finset ℕ) {j n : ℕ} (hj : j < w.length)
    (hn : n < slabCount w j) (hfirst : z 0 = z' 0) :
    (∑ e : Edge w, if lowerEnd hd e = ⟨⟨j, hj⟩, ⟨n, hn⟩⟩ then stateDiff w z z' e else 0) =
      (((range (simpleEnds (layer w j) true + 1)).filter fun a =>
          topNode (piece w j) (place w j) a = n ∧ a ∈ z j).card : ℚ) -
        ((range (simpleEnds (layer w j) true + 1)).filter fun a =>
          topNode (piece w j) (place w j) a = n ∧ a ∈ z' j).card := by
  classical
  rw [Fintype.sum_sigma]
  rcases j with _ | j
  · rw [hfirst, sub_self]
    refine sum_eq_zero fun i _ => sum_eq_zero fun a _ => if_neg fun e => ?_
    have := Fin.ext_iff.1 (Sigma.ext_iff.1 e).1
    simp [lowerEnd] at this
  · rw [sum_eq_single ⟨j, by omega⟩, ← sum_fibre, ← sum_fibre, ← sum_sub_distrib]
    · refine sum_congr rfl fun a _ => ?_
      simp only [lowerEnd, stateDiff, Sigma.mk.injEq, heq_eq_eq, Fin.ext_iff, true_and]
      split_ifs <;> norm_num
    · intro i _ hi
      refine sum_eq_zero fun a _ => if_neg fun e => hi ?_
      have := Fin.ext_iff.1 (Sigma.ext_iff.1 e).1
      exact Fin.ext (by simpa [lowerEnd] using this)
    · simp

/-- **The loads fix the states.**  In a knot diagram two families of states of the lines with the
same first and last state, that agree at the left of the first interior line and give every slab
region the same load, are equal on all intervals. -/
theorem eq_of_load_eq (hd : IsRowDiagram w o)
    (hknot : ∀ g h : Entering w o, (stepPerm hd ∅).SameCycle g h) {z z' : ℕ → Finset ℕ}
    (hfirst : z 0 = z' 0) (hlast : z w.length = z' w.length) (hleft : 0 ∈ z 1 ↔ 0 ∈ z' 1)
    (hload : ∀ j < w.length, ∀ n < slabCount w j, rowLoad w z j n = rowLoad w z' j n) {j : ℕ}
    (h₁ : 1 ≤ j) (hj : j < w.length) {a : ℕ} (ha : a ≤ simpleEnds (layer w j) true) :
    a ∈ z j ↔ a ∈ z' j := by
  classical
  have hy : Regions.divergence (upperEnd hd) (lowerEnd hd) (stateDiff w z z') = 0 := by
    funext v
    obtain ⟨⟨j, hj⟩, ⟨n, hn⟩⟩ := v
    rw [divergence_apply, sum_upperEnd hd z z' hj hn hlast, sum_lowerEnd hd z z' hj hn hfirst,
      Pi.zero_apply]
    have h := hload j hj n hn
    have k₁ := card_fibre_add (simpleEnds (layer w j) true) n
      (topNode (piece w j) (place w j)) (z j)
    have k₂ := card_fibre_add (simpleEnds (layer w j) true) n
      (topNode (piece w j) (place w j)) (z' j)
    unfold rowLoad load at h
    replace h := congrArg (fun t : ℕ => (t : ℚ)) h
    replace k₁ := congrArg (fun t : ℕ => (t : ℚ)) k₁
    replace k₂ := congrArg (fun t : ℕ => (t : ℚ)) k₂
    simp only [Nat.cast_add] at h k₁ k₂
    linarith
  have h₀ : stateDiff w z z' ⟨⟨0, by omega⟩, ⟨0, Nat.succ_pos _⟩⟩ = 0 := by
    simp [stateDiff, hleft]
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have h := congrFun (eq_zero_of_divergence_eq_zero hd hknot hy h₀)
    ⟨⟨i, by omega⟩, ⟨a, Nat.lt_succ_of_le ha⟩⟩
  simp only [stateDiff, Pi.zero_apply] at h
  split_ifs at h with h₂ h₃ h₃ <;> simp_all

end BorderedKnot.Regions
