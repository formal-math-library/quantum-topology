import Canon.Lemmas.Complexity.Window.Tableau

/-!
# The step of a window machine, read off the tables of the tableau

The tableau of a window machine (`Canon.Lemmas.Complexity.Window.Tableau`) knows the transition
through the tables `Complexity.WindowMachine.tabNs` and `Complexity.WindowMachine.tabRep`, indexed
by the numbers of the windows. This file compares the tables with the step of the machine.

The number `w` of the window of a configuration `c` is described by its digits
(`Complexity.WindowMachine.IsWinNum`): its remainder modulo the number of states is the control
state, and the following digits in the base `numSymbols + 1` are the contents of the top `window`
cells of the stacks, `0` for an empty cell and the letter plus one otherwise.

* `Complexity.WindowMachine.IsWinNum.winStack_eq_take`: the window that the number stands for is
  the top of the stack.
* `Complexity.WindowMachine.IsValid.step_eq_tab`: after a step, the control state is `tabNs w`
  and the stack `k` is `tabRep w k` followed by the former stack without its top `window`
  letters.
-/

namespace Complexity

/-- The members of a list at the places below `n`, in order, are its first `n` members. -/
theorem filterMap_range_getElem? {α : Type*} (l : List α) (n : ℕ) :
    (List.range n).filterMap (fun i => l[i]?) = l.take n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filterMap_append, ih, List.take_add_one]
    cases h : l[n]? <;> simp [h]

/-- Without its first `n` letters, a list is its first `B` letters without their first `n`,
followed by the list without its first `B` letters, when `n ≤ B`. -/
theorem drop_take_append_drop {α : Type*} (l : List α) {n B : ℕ} (h : n ≤ B) :
    (l.take B).drop n ++ l.drop B = l.drop n := by
  conv_rhs => rw [← List.take_append_drop B l]
  rw [List.drop_append]
  congr 1
  rw [List.length_take]
  rcases Nat.le_total B l.length with hB | hB
  · rw [Nat.min_eq_left hB, Nat.sub_eq_zero_of_le h, List.drop_zero]
  · rw [List.drop_eq_nil_of_le hB, List.drop_nil]

namespace WindowMachine

variable {W : WindowMachine}

/-- The number `w` is the number of the window of the configuration `c`: its remainder modulo
the number of states is the control state, and for every stack `k` and every place `i` of the
window the digit of `w / numStates` at the place `k * window + i`, in the base `numSymbols + 1`,
is `0` when the stack has no letter at the place `i` and this letter plus one otherwise. -/
def IsWinNum (W : WindowMachine) (c : ℕ × List (List ℕ)) (w : ℕ) : Prop :=
  w % W.numStates = c.1 ∧ ∀ k < W.numStacks, ∀ i < W.window,
    w / (W.numStates * (W.numSymbols + 1) ^ (k * W.window + i)) % (W.numSymbols + 1) =
      ((c.2.getD k [])[i]?).elim 0 (· + 1)

/-- The window that a window number of a configuration stands for is the top of the stack, down
to the depth of the window. -/
theorem IsWinNum.winStack_eq_take {c : ℕ × List (List ℕ)} {w : ℕ} (hw : W.IsWinNum c w) {k : ℕ}
    (hk : k < W.numStacks) : W.winStack w k = (c.2.getD k []).take W.window := by
  rw [← filterMap_range_getElem?]
  unfold winStack
  refine List.filterMap_congr fun i hi => ?_
  rw [hw.2 k hk i (List.mem_range.1 hi)]
  cases h : (c.2.getD k [])[i]? <;> simp

/-- The windows that a window number of a configuration of the machine stands for are the
windows of the configuration. -/
theorem IsWinNum.map_winStack {c : ℕ × List (List ℕ)} {w : ℕ} (hw : W.IsWinNum c w)
    (hc : W.IsCfg c) :
    (List.range W.numStacks).map (W.winStack w) = c.2.map (List.take W.window) := by
  refine List.ext_getElem (by rw [List.length_map, List.length_range, List.length_map, hc.2.1])
    fun k h1 h2 => ?_
  rw [List.length_map, List.length_range] at h1
  rw [List.getElem_map, List.getElem_range, List.getElem_map, hw.winStack_eq_take h1,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hc.2.1]; exact h1),
    Option.getD_some]

/-- The value of the transition on a window number of a configuration of the machine is its
value on the configuration. -/
theorem IsWinNum.winAct_eq {c : ℕ × List (List ℕ)} {w : ℕ} (hw : W.IsWinNum c w)
    (hc : W.IsCfg c) : W.winAct w = W.trans c.1 (c.2.map (List.take W.window)) := by
  unfold winAct
  rw [hw.1, hw.map_winStack hc]

/-- **The step of a valid machine, read off the tables.** Let `w` be a window number of a
configuration `c` of the machine. After a step from `c` the control state is `tabNs w`, there
are as many stacks as before, and the stack `k` is the list `tabRep w k` followed by the former
stack without its top `window` letters. -/
theorem IsValid.step_eq_tab (hW : W.IsValid) {c : ℕ × List (List ℕ)} (hc : W.IsCfg c) {w : ℕ}
    (hw : W.IsWinNum c w) :
    (W.step c).1 = W.tabNs w ∧ (W.step c).2.length = W.numStacks ∧
      ∀ k < W.numStacks,
        (W.step c).2.getD k [] = W.tabRep w k ++ (c.2.getD k []).drop W.window := by
  obtain ⟨-, h2, h3⟩ := hW c.1 hc.1 _ hc.windows.1 hc.windows.2
  refine ⟨?_, (hW.isCfg_step hc).2.1, fun k hk => ?_⟩
  · unfold tabNs
    rw [hw.winAct_eq hc]
    rfl
  · have hk1 : k < c.2.length := by rw [hc.2.1]; exact hk
    have hk2 : k < (W.trans c.1 (c.2.map (List.take W.window))).2.length := by rw [h2]; exact hk
    have hle := (h3 _ (List.getElem_mem hk2)).1
    unfold tabRep
    rw [hw.winAct_eq hc, hw.winStack_eq_take hk]
    change (List.zipWith _ _ _).getD k [] = _
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_zipWith, List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2]
    simp only [Option.getD_some, List.append_assoc]
    rw [drop_take_append_drop _ hle]

end WindowMachine

end Complexity
