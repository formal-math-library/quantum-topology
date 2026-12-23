import Mathlib.Data.List.Zip
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring

/-!
# Window machines

A window machine has finitely many stacks of natural numbers and a control state. One step reads
the control state and the top letters of every stack, down to a fixed depth (the window), and
then, on every stack, removes some letters from the top and puts some letters on the top. It is
the common form of the steps of multi-stack machines whose programs are finite: such a step
looks at and changes a bounded part of every stack.

A window machine is plain data over natural numbers, so that a circuit for its steps can be
written by arithmetic on the numbers of the wires.

* `Complexity.WindowMachine`: the machine.
* `Complexity.WindowMachine.step`: one step on a configuration, a control state with a list of
  stacks.
* `Complexity.WindowMachine.IsCfg`: the configurations whose control state, number of stacks and
  letters are those of the machine.
* `Complexity.WindowMachine.IsValid`: on the windows of such configurations the transition gives
  a control state of the machine and, for every stack, at most as many removals and new letters
  as the depth of the window.
* `Complexity.WindowMachine.IsValid.isCfg_iterate_step`,
  `Complexity.WindowMachine.IsValid.length_iterate_step_le`: the steps of a valid machine keep
  the configurations of the machine, and a stack grows by at most the depth of the window in one
  step.
-/

namespace Complexity

/-- A member of `List.zipWith f l l'` is a value of `f` on a member of `l` and a member of
`l'`. -/
theorem exists_mem_of_mem_zipWith {α β γ : Type*} {f : α → β → γ} :
    ∀ {l : List α} {l' : List β} {c : γ}, c ∈ List.zipWith f l l' →
      ∃ a b, a ∈ l ∧ b ∈ l' ∧ f a b = c
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: l, b :: l', c, h => by
    rw [List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨a, b, List.mem_cons_self, List.mem_cons_self, rfl⟩
    · obtain ⟨a', b', ha, hb, rfl⟩ := exists_mem_of_mem_zipWith h
      exact ⟨a', b', List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb, rfl⟩

/-- A window machine: `numStacks` stacks whose letters are the natural numbers below
`numSymbols`, control states below `numStates`, and a transition that sends a control state and
the list of the windows of the stacks, each the top letters of a stack down to the depth
`window`, to a new control state and, for every stack, a number of letters to remove from the
top and a list of letters to put on the top afterwards (its first member ends on top). -/
structure WindowMachine where
  /-- The number of stacks. -/
  numStacks : ℕ
  /-- The letters of the stacks are the numbers below `numSymbols`. -/
  numSymbols : ℕ
  /-- The control states are the numbers below `numStates`. -/
  numStates : ℕ
  /-- The depth down to which a step reads the stacks. -/
  window : ℕ
  /-- The transition: from a control state and the windows of the stacks to a control state and,
  for every stack, the number of letters removed and the letters put on top. -/
  trans : ℕ → List (List ℕ) → ℕ × List (ℕ × List ℕ)

namespace WindowMachine

variable (W : WindowMachine)

/-- One step of a window machine on a configuration, a control state and a list of stacks (the
first member of a stack is its top): the transition is applied to the control state and the
windows; every stack loses the letters that its action removes and then receives the letters
that its action puts on top. -/
def step (c : ℕ × List (List ℕ)) : ℕ × List (List ℕ) :=
  ((W.trans c.1 (c.2.map (List.take W.window))).1,
    List.zipWith (fun S a => a.2 ++ S.drop a.1) c.2
      (W.trans c.1 (c.2.map (List.take W.window))).2)

/-- The configurations of a window machine: the control state is one of its states, there are as
many stacks as the machine has, and every letter is one of its letters. -/
def IsCfg (c : ℕ × List (List ℕ)) : Prop :=
  c.1 < W.numStates ∧ c.2.length = W.numStacks ∧ ∀ S ∈ c.2, ∀ γ ∈ S, γ < W.numSymbols

/-- A window machine is valid when its transition, on a control state of the machine and on
windows of letters of the machine, one for each stack and none deeper than the window, gives a
control state of the machine and one action for each stack, which removes at most `window`
letters and puts at most `window` letters of the machine on top. -/
def IsValid : Prop :=
  ∀ q < W.numStates, ∀ u : List (List ℕ), u.length = W.numStacks →
    (∀ S ∈ u, S.length ≤ W.window ∧ ∀ γ ∈ S, γ < W.numSymbols) →
      (W.trans q u).1 < W.numStates ∧ (W.trans q u).2.length = W.numStacks ∧
        ∀ a ∈ (W.trans q u).2,
          a.1 ≤ W.window ∧ a.2.length ≤ W.window ∧ ∀ γ ∈ a.2, γ < W.numSymbols

variable {W}

/-- The windows of a configuration of the machine are windows of letters of the machine, one for
each stack and none deeper than the window. -/
theorem IsCfg.windows {c : ℕ × List (List ℕ)} (hc : W.IsCfg c) :
    (c.2.map (List.take W.window)).length = W.numStacks ∧
      ∀ S ∈ c.2.map (List.take W.window),
        S.length ≤ W.window ∧ ∀ γ ∈ S, γ < W.numSymbols := by
  refine ⟨by rw [List.length_map, hc.2.1], fun S hS => ?_⟩
  obtain ⟨S', hS', rfl⟩ := List.mem_map.1 hS
  exact ⟨by rw [List.length_take]; exact Nat.min_le_left _ _,
    fun γ hγ => hc.2.2 S' hS' γ (List.mem_of_mem_take hγ)⟩

/-- A step of a valid machine sends a configuration of the machine to a configuration of the
machine. -/
theorem IsValid.isCfg_step (hW : W.IsValid) {c : ℕ × List (List ℕ)} (hc : W.IsCfg c) :
    W.IsCfg (W.step c) := by
  obtain ⟨h1, h2, h3⟩ := hW c.1 hc.1 _ hc.windows.1 hc.windows.2
  refine ⟨h1, ?_, fun S hS γ hγ => ?_⟩
  · change (List.zipWith _ _ _).length = _
    rw [List.length_zipWith, h2, hc.2.1, Nat.min_self]
  · change S ∈ List.zipWith _ _ _ at hS
    obtain ⟨S₀, a, hS₀, ha, rfl⟩ := exists_mem_of_mem_zipWith hS
    rcases List.mem_append.1 hγ with h | h
    · exact (h3 a ha).2.2 γ h
    · exact hc.2.2 S₀ hS₀ γ (List.mem_of_mem_drop h)

/-- The steps of a valid machine keep the configurations of the machine. -/
theorem IsValid.isCfg_iterate_step (hW : W.IsValid) {c : ℕ × List (List ℕ)} (hc : W.IsCfg c)
    (t : ℕ) : W.IsCfg (W.step^[t] c) := by
  induction t with
  | zero => exact hc
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact hW.isCfg_step ih

/-- In one step of a valid machine a stack grows by at most the depth of the window. -/
theorem IsValid.length_step_le (hW : W.IsValid) {c : ℕ × List (List ℕ)} (hc : W.IsCfg c)
    (k : ℕ) : ((W.step c).2.getD k []).length ≤ (c.2.getD k []).length + W.window := by
  obtain ⟨-, h2, h3⟩ := hW c.1 hc.1 _ hc.windows.1 hc.windows.2
  change ((List.zipWith _ _ _).getD k []).length ≤ _
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_zipWith]
  by_cases hk : k < W.numStacks
  · have hk1 : k < c.2.length := by rw [hc.2.1]; exact hk
    have hk2 : k < (W.trans c.1 (c.2.map (List.take W.window))).2.length := by rw [h2]; exact hk
    rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2]
    simp only [Option.getD_some, List.length_append, List.length_drop]
    have := (h3 _ (List.getElem_mem hk2)).2.1
    omega
  · have hk1 : c.2.length ≤ k := by rw [hc.2.1]; omega
    rw [List.getElem?_eq_none hk1]
    simp

/-- After `t` steps of a valid machine a stack has grown by at most `t` times the depth of the
window. -/
theorem IsValid.length_iterate_step_le (hW : W.IsValid) {c : ℕ × List (List ℕ)}
    (hc : W.IsCfg c) (k t : ℕ) :
    ((W.step^[t] c).2.getD k []).length ≤ (c.2.getD k []).length + t * W.window := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    refine (hW.length_step_le (hW.isCfg_iterate_step hc t) k).trans ?_
    have e : (t + 1) * W.window = t * W.window + W.window := by ring
    omega

end WindowMachine

end Complexity
