/-
Strands from the top to the bottom cross evenly if they keep their order.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.BesideEnds
import Canon.Lemmas.FiniteTypeFoundations.QTangle.WritheParity

/-!
# The order of strands and the parity of their crossings

In a diagram whose strands all run from the top line to the bottom line, two strands cross an even
number of times exactly when the one on the left at the top is on the left at the bottom.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.even_writhe_iff`.
-/

noncomputable section

namespace FiniteTypeFoundations

variable {X : Type} [DecidableEq X] {a b : X}

/-- There is no pair if one of the two does not occur. -/
theorem orderParity_eq_zero {l : List X} (h : a ∉ l ∨ b ∉ l) : orderParity a b l = 0 := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [orderParity, ih (h.imp (fun h h' => h (List.mem_cons_of_mem _ h'))
      fun h h' => h (List.mem_cons_of_mem _ h')), add_zero]
    refine ite_eq_right_iff.2 fun e => ?_
    rw [List.count_eq_zero_of_not_mem fun h' => h.elim (fun h => h (e ▸ List.mem_cons_self))
      fun h => h (List.mem_cons_of_mem _ h'), Nat.cast_zero]

/-- The parity of the order of two members of a list without repetitions. -/
theorem orderParity_eq_ite (hab : a ≠ b) {l : List X} (hl : l.Nodup) {i j : ℕ}
    (hi : l[i]? = some a) (hj : l[j]? = some b) :
    orderParity a b l = if i < j then 1 else 0 := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons c l ih =>
    obtain ⟨hc, hl⟩ := List.nodup_cons.1 hl
    rw [orderParity]
    rcases i with _ | i
    · obtain rfl : c = a := by simpa using hi
      rw [orderParity_eq_zero (Or.inl hc), if_pos rfl, add_zero]
      rcases j with _ | j
      · exact absurd (by simpa using hj) hab
      · rw [List.getElem?_cons_succ] at hj
        rw [List.count_eq_one_of_mem hl (List.mem_of_getElem? hj), if_pos (Nat.succ_pos j)]
        rfl
    · rw [List.getElem?_cons_succ] at hi
      have ha := List.mem_of_getElem? hi
      rw [if_neg (ne_of_mem_of_not_mem ha hc).symm, zero_add]
      rcases j with _ | j
      · obtain rfl : c = b := by simpa using hj
        rw [orderParity_eq_zero (Or.inr hc), if_neg (Nat.not_lt_zero _)]
      · rw [ih hl hi (by simpa using hj)]
        simp

namespace QTangleDecomposition

variable (D : QTangleDecomposition X)

omit [DecidableEq X] in
/-- A strand that leaves at the bottom enters at its point on the top line. -/
theorem entryPlace_eq_of_mem {x : X} (hb : (D.exitPlace x).1 = false) {k : ℕ}
    (hk : (0, k) ∈ D.walk x) : D.entryPlace x = (true, k) := by
  rcases hu : D.isUp (0, k) with _ | _
  · exact D.entryPlace_of_mem (side := true) hk hu
  · exact absurd ((congrArg Prod.fst (D.exitPlace_of_mem (side := true) hk hu)).symm.trans hb)
      Bool.false_ne_true.symm

omit [DecidableEq X] in
/-- A strand that enters at the top leaves at its point on the bottom line. -/
theorem exitPlace_eq_of_mem {x : X} (ht : (D.entryPlace x).1 = true) {k : ℕ}
    (hk : (D.levels.length, k) ∈ D.walk x) : D.exitPlace x = (false, k) := by
  rcases hu : D.isUp (D.levels.length, k) with _ | _
  · exact D.exitPlace_of_mem (side := false) hk hu
  · exact absurd ((congrArg Prod.fst (D.entryPlace_of_mem (side := false) hk hu)).symm.trans ht)
      Bool.false_ne_true

/-- **Strands from the top to the bottom cross evenly** exactly when they keep their order. -/
theorem even_writhe_iff (hc : ∀ x, D.closed x = false) (ht : ∀ x, (D.entryPlace x).1 = true)
    (hb : ∀ x, (D.exitPlace x).1 = false) (hab : a ≠ b) : Even (D.writhe a b) ↔
      ((D.entryPlace a).2 < (D.entryPlace b).2 ↔ (D.exitPlace a).2 < (D.exitPlace b).2) := by
  have key : ∀ (j : Fin (D.levels.length + 1)) (F : X → ℕ), (∀ x, ((j : ℕ), F x) ∈ D.walk x) →
      (∀ x k, ((j : ℕ), k) ∈ D.walk x → k = F x) →
        orderParity a b (D.cutComponents j) = if F a < F b then 1 else 0 := by
    intro j F h1 h2
    refine orderParity_eq_ite hab (List.nodup_iff_getElem?_ne_getElem?.2 fun k l hkl hl e => ?_)
      (D.getElem?_cutComponents (h1 a)) (D.getElem?_cutComponents (h1 b))
    have hl' := List.getElem?_eq_getElem hl
    exact hkl.ne ((h2 _ _ (D.mem_walk_of_getElem?_cutComponents (e.trans hl'))).trans
      (h2 _ _ (D.mem_walk_of_getElem?_cutComponents hl')).symm)
  rw [← ZMod.intCast_eq_zero_iff_even, D.cast_writhe_eq_orderParity hab,
    key 0 (fun x => (D.entryPlace x).2) (fun x => ?_) (fun x k hk => ?_),
    key (Fin.last _) (fun x => (D.exitPlace x).2) (fun x => ?_) (fun x k hk => ?_)]
  · by_cases h1 : (D.entryPlace a).2 < (D.entryPlace b).2 <;>
      by_cases h2 : (D.exitPlace a).2 < (D.exitPlace b).2 <;> simp [h1, h2]
    decide
  · have h := D.walk_last_mem x
    rwa [D.last_eq_of_exitPlace (hc x), if_neg (by simp [hb x])] at h
  · rw [D.exitPlace_eq_of_mem (ht x) hk]
  · have h := D.walk_head_mem x
    rwa [D.head_eq_of_entryPlace (hc x), if_pos (ht x)] at h
  · rw [D.entryPlace_eq_of_mem (hb x) hk]

end QTangleDecomposition

end FiniteTypeFoundations

end
