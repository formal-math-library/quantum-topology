import Canon.Lemmas.Complexity.Window.Tableau

/-!
# The input row of the tableau of a window machine

The tableau of a window machine (`Complexity.WindowMachine.tableauOps`) starts from a layer of
wires that holds a configuration. This file writes that layer for a start configuration whose
control state is `q₀` and whose only nonempty stack, the stack `i₀`, holds a word made of
constant letters `u` followed by `e` letters, each of which is `a₁` or `a₀` according to the
value of a wire `cert + j` outside the tableau.

* `Complexity.WindowMachine.inputWord`: the word on the stack `i₀`.
* `Complexity.WindowMachine.inputTerms`: the terms of the assignment of each wire of the layer.
* `Complexity.WindowMachine.inputOps`: the program that writes the layer.
* `Complexity.WindowMachine.runOps_inputOps`: after the program, run on wires of the layer that
  hold `false`, the layer holds the start configuration, and no other wire has changed.
* `Complexity.WindowMachine.forall_mem_inputOps`: the controlled negations of the program.
-/

namespace Complexity

namespace WindowMachine

open Quantum.Wire

variable (W : WindowMachine)

/-- The word that the input row writes on the input stack: the constant letters `u`, then, for
each `j < e`, the letter `a₁` if the wire `cert + j` holds `true` and the letter `a₀`
otherwise. -/
def inputWord (u : List ℕ) (a₀ a₁ cert e : ℕ) (s : ℕ → Bool) : List ℕ :=
  u ++ (List.range e).map fun j => if s (cert + j) then a₁ else a₀

/-- The terms of the wire that tells whether the cell `i` of the input stack holds the letter
`γ`: the constant `true` for the letter `u[i]` of a cell `i < u.length`; in the cell
`u.length + j`, `j < e`, the wire `cert + j` for the letter `a₁` and its negation for the
letter `a₀`; no term otherwise. -/
def cellTerms (u : List ℕ) (a₀ a₁ cert e i γ : ℕ) : List (List ℕ) :=
  if i < u.length then (if u.getD i 0 = γ then [[]] else [])
  else if i < u.length + e then
    (if γ = a₁ then [[cert + (i - u.length)]]
      else if γ = a₀ then [[], [cert + (i - u.length)]] else [])
  else []

/-- The terms of the `j`-th wire of the input row: the constant `true` for the wire of the
control state `q₀`, the terms of `cellTerms` for the wires of the cells of the stack `i₀`, and
no term for the other wires. -/
def inputTerms (H q₀ i₀ : ℕ) (u : List ℕ) (a₀ a₁ cert e j : ℕ) : List (List ℕ) :=
  if j < W.numStates then (if j = q₀ then [[]] else [])
  else if (j - W.numStates) / W.numSymbols / H = i₀ then
    cellTerms u a₀ a₁ cert e ((j - W.numStates) / W.numSymbols % H)
      ((j - W.numStates) % W.numSymbols)
  else []

/-- The assignments of the input row: one for each wire of the layer of the moment `0`. -/
def inputAssign (base H q₀ i₀ : ℕ) (u : List ℕ) (a₀ a₁ cert e : ℕ) :
    List (ℕ × List (List ℕ)) :=
  (List.range (W.layerSize H)).map fun j => (base + j, W.inputTerms H q₀ i₀ u a₀ a₁ cert e j)

/-- The program of the input row: the controlled negations of its assignments. -/
def inputOps (base H q₀ i₀ : ℕ) (u : List ℕ) (a₀ a₁ cert e : ℕ) : List (List ℕ) :=
  (W.inputAssign base H q₀ i₀ u a₀ a₁ cert e).flatMap assignOps

/-- The value of the terms of a cell: whether the cell `i` of the word of `inputWord` holds the
letter `γ`. -/
theorem termsVal_cellTerms (u : List ℕ) {a₀ a₁ : ℕ} (hne : a₀ ≠ a₁) (cert e i γ : ℕ)
    (s : ℕ → Bool) :
    termsVal (cellTerms u a₀ a₁ cert e i γ) s =
      decide ((inputWord u a₀ a₁ cert e s)[i]? = some γ) := by
  unfold cellTerms inputWord
  by_cases h1 : i < u.length
  · rw [if_pos h1, List.getElem?_append_left h1, List.getD_eq_getElem _ _ h1,
      List.getElem?_eq_getElem h1]
    by_cases h2 : u[i] = γ
    · rw [if_pos h2, h2]
      simp
    · rw [if_neg h2]
      simp [h2]
  · rw [if_neg h1, List.getElem?_append_right (Nat.le_of_not_lt h1)]
    by_cases h2 : i < u.length + e
    · have h3 : i - u.length < e := by omega
      rw [if_pos h2, List.getElem?_map, List.getElem?_range h3]
      by_cases h4 : γ = a₁
      · subst h4
        cases hs : s (cert + (i - u.length)) <;> simp [hs, hne]
      · rw [if_neg h4]
        by_cases h5 : γ = a₀
        · subst h5
          cases hs : s (cert + (i - u.length)) <;> simp [hs, Ne.symm h4]
        · rw [if_neg h5]
          cases hs : s (cert + (i - u.length)) <;> simp [hs, Ne.symm h4, Ne.symm h5]
    · have h3 : e ≤ i - u.length := by omega
      rw [if_neg h2, List.getElem?_map, List.getElem?_eq_none (by simpa using h3)]
      simp

/-- The control wires of the terms of a cell are wires `cert + j` with `j < e`, and a term has
at most one of them. -/
theorem forall_mem_cellTerms (u : List ℕ) (a₀ a₁ cert e i γ : ℕ) :
    ∀ ctl ∈ cellTerms u a₀ a₁ cert e i γ,
      ctl.length ≤ 1 ∧ ∀ c ∈ ctl, cert ≤ c ∧ c < cert + e := by
  intro ctl hctl
  have hnil : ([] : List ℕ).length ≤ 1 ∧ ∀ c ∈ ([] : List ℕ), cert ≤ c ∧ c < cert + e :=
    ⟨Nat.zero_le 1, fun c hc => absurd hc List.not_mem_nil⟩
  have hone : i < u.length + e → ¬i < u.length →
      [cert + (i - u.length)].length ≤ 1 ∧
        ∀ c ∈ [cert + (i - u.length)], cert ≤ c ∧ c < cert + e := by
    intro h1 h2
    refine ⟨le_refl 1, fun c hc => ?_⟩
    rw [List.mem_singleton] at hc
    omega
  unfold cellTerms at hctl
  split_ifs at hctl with h1 h2 h3 h4 h5
  · rw [List.mem_singleton] at hctl
    exact hctl ▸ hnil
  · exact absurd hctl List.not_mem_nil
  · rw [List.mem_singleton] at hctl
    exact hctl ▸ hone h3 h1
  · rcases List.mem_cons.1 hctl with rfl | hctl
    · exact hnil
    · rw [List.mem_singleton] at hctl
      exact hctl ▸ hone h3 h1
  · exact absurd hctl List.not_mem_nil
  · exact absurd hctl List.not_mem_nil

/-- The control wires of the terms of the input row are wires `cert + j` with `j < e`, and a
term has at most one of them. -/
theorem forall_mem_inputTerms (H q₀ i₀ : ℕ) (u : List ℕ) (a₀ a₁ cert e j : ℕ) :
    ∀ ctl ∈ W.inputTerms H q₀ i₀ u a₀ a₁ cert e j,
      ctl.length ≤ 1 ∧ ∀ c ∈ ctl, cert ≤ c ∧ c < cert + e := by
  intro ctl hctl
  unfold inputTerms at hctl
  split_ifs at hctl with h1 h2 h3
  · rw [List.mem_singleton] at hctl
    exact hctl ▸ ⟨Nat.zero_le 1, fun c hc => absurd hc List.not_mem_nil⟩
  · exact absurd hctl List.not_mem_nil
  · exact forall_mem_cellTerms u a₀ a₁ cert e _ _ ctl hctl
  · exact absurd hctl List.not_mem_nil

/-- The assignments of the input row are a block on the wires of the layer of the moment `0`,
when the wires `cert + j`, `j < e`, lie before the tableau. -/
theorem isBlock_inputAssign (base H q₀ i₀ : ℕ) (u : List ℕ) (a₀ a₁ : ℕ) {cert e : ℕ}
    (hcert : cert + e ≤ base) :
    IsBlock base (base + W.layerSize H) (W.inputAssign base H q₀ i₀ u a₀ a₁ cert e) := by
  refine ⟨?_, fun a ha => ?_⟩
  · unfold inputAssign
    rw [List.map_map]
    exact List.nodup_range.map fun i j h => Nat.add_left_cancel h
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    rw [List.mem_range] at hj
    refine ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hj _, fun ctl hctl => ?_⟩
    obtain ⟨h1, h2⟩ := W.forall_mem_inputTerms H q₀ i₀ u a₀ a₁ cert e j ctl hctl
    refine ⟨fun i hi => lt_of_lt_of_le (h2 i hi).2 hcert, ?_, h1.trans (by norm_num)⟩
    match ctl, h1 with
    | [], _ => exact List.nodup_nil
    | [c], _ => exact List.nodup_singleton c
    | _ :: _ :: _, h => exact absurd h (by simp)

/-- After the program of the input row, run on values that are `false` on the layer of the
moment `0`, the `j`-th wire of the layer holds the value of its terms. -/
theorem runOps_inputOps_add (base H q₀ i₀ : ℕ) (u : List ℕ) (a₀ a₁ : ℕ) {cert e : ℕ}
    (hcert : cert + e ≤ base) (s : ℕ → Bool) (hs : ∀ j < W.layerSize H, s (base + j) = false)
    {j : ℕ} (hj : j < W.layerSize H) :
    runOps (W.inputOps base H q₀ i₀ u a₀ a₁ cert e) s (base + j) =
      termsVal (W.inputTerms H q₀ i₀ u a₀ a₁ cert e j) s := by
  have hblock := W.isBlock_inputAssign base H q₀ i₀ u a₀ a₁ hcert
  obtain ⟨h1, h2⟩ := runOps_flatMap_assignOps_of_isLayered hblock.isLayered s
  have hmem : (base + j, W.inputTerms H q₀ i₀ u a₀ a₁ cert e j) ∈
      W.inputAssign base H q₀ i₀ u a₀ a₁ cert e :=
    List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩
  have h := h1 _ hmem
  rw [hs j hj, Bool.false_xor] at h
  rw [inputOps, h]
  refine termsVal_congr fun ctl hctl i hi => h2 i fun a ha => ?_
  have h3 := (W.forall_mem_inputTerms H q₀ i₀ u a₀ a₁ cert e j ctl hctl).2 i hi
  have h4 := (hblock.2 a ha).1
  omega

/-- The program of the input row changes no wire outside the layer of the moment `0`. -/
theorem runOps_inputOps_of_not_mem (base H q₀ i₀ : ℕ) (u : List ℕ) (a₀ a₁ : ℕ) {cert e : ℕ}
    (hcert : cert + e ≤ base) (s : ℕ → Bool) {j : ℕ}
    (hj : j < base ∨ base + W.layerSize H ≤ j) :
    runOps (W.inputOps base H q₀ i₀ u a₀ a₁ cert e) s j = s j :=
  runOps_flatMap_assignOps_of_not_mem (W.isBlock_inputAssign base H q₀ i₀ u a₀ a₁ hcert).isLayered
    s hj

/-- The wire of a control state at the moment `0`. -/
theorem ctrlWire_zero (base H q : ℕ) : W.ctrlWire base H 0 q = base + q := by
  simp [ctrlWire]

/-- The wire of a letter in a cell at the moment `0`. -/
theorem cellWire_zero (base H k i γ : ℕ) :
    W.cellWire base H 0 k i γ = base + (W.numStates + (k * H + i) * W.numSymbols + γ) := by
  simp only [cellWire, Nat.zero_mul, Nat.add_zero, Nat.add_assoc]

/-- The wire of a letter in a cell lies in its layer. -/
theorem cell_lt_layerSize {H k i γ : ℕ} (hk : k < W.numStacks) (hi : i < H)
    (hγ : γ < W.numSymbols) :
    W.numStates + (k * H + i) * W.numSymbols + γ < W.layerSize H := by
  have h1 : k * H + i + 1 ≤ W.numStacks * H := by
    have : (k + 1) * H ≤ W.numStacks * H := Nat.mul_le_mul_right H hk
    rw [Nat.succ_mul] at this
    omega
  have h2 : (k * H + i + 1) * W.numSymbols ≤ W.numStacks * H * W.numSymbols :=
    Nat.mul_le_mul_right _ h1
  rw [Nat.succ_mul] at h2
  unfold layerSize
  omega

/-- The terms of the wire of a letter in a cell of the input row. -/
theorem inputTerms_cell (H q₀ i₀ : ℕ) (u : List ℕ) (a₀ a₁ cert e : ℕ) {k i γ : ℕ} (hi : i < H)
    (hγ : γ < W.numSymbols) :
    W.inputTerms H q₀ i₀ u a₀ a₁ cert e (W.numStates + (k * H + i) * W.numSymbols + γ) =
      if k = i₀ then cellTerms u a₀ a₁ cert e i γ else [] := by
  have h0 : W.numStates + (k * H + i) * W.numSymbols + γ - W.numStates =
      γ + W.numSymbols * (k * H + i) := by
    rw [Nat.mul_comm]
    omega
  have hA : 0 < W.numSymbols := by omega
  have hH : 0 < H := by omega
  have h1 : (γ + W.numSymbols * (k * H + i)) / W.numSymbols = k * H + i := by
    rw [Nat.add_mul_div_left _ _ hA, Nat.div_eq_of_lt hγ, Nat.zero_add]
  have h2 : (γ + W.numSymbols * (k * H + i)) % W.numSymbols = γ := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hγ]
  have h3 : (k * H + i) / H = k := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hH, Nat.div_eq_of_lt hi, Nat.zero_add]
  have h4 : (k * H + i) % H = i := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  unfold inputTerms
  rw [if_neg (by omega), h0, h1, h2, h3, h4]

/-- **The input row.** Let the wires `cert + j`, `j < e`, lie before the tableau, and let the
layer of the moment `0` hold `false`. After the program of the input row the layer holds the
configuration with the control state `q₀` whose stack `i₀` holds the word of `inputWord` and
whose other stacks are empty, and no wire outside the layer has changed. -/
theorem runOps_inputOps (base H : ℕ) {q₀ i₀ : ℕ} (hi₀ : i₀ < W.numStacks) (u : List ℕ)
    {a₀ a₁ : ℕ} (hne : a₀ ≠ a₁) {cert e : ℕ} (hcert : cert + e ≤ base) (s : ℕ → Bool)
    (hs : ∀ j < W.layerSize H, s (base + j) = false) :
    (∀ q < W.numStates, runOps (W.inputOps base H q₀ i₀ u a₀ a₁ cert e) s
        (W.ctrlWire base H 0 q) = decide (q = q₀)) ∧
    (∀ k < W.numStacks, ∀ i < H, ∀ γ < W.numSymbols,
      runOps (W.inputOps base H q₀ i₀ u a₀ a₁ cert e) s (W.cellWire base H 0 k i γ) =
        decide ((((List.replicate W.numStacks ([] : List ℕ)).set i₀
          (inputWord u a₀ a₁ cert e s)).getD k [])[i]? = some γ)) ∧
    ∀ j, (j < base ∨ base + W.layerSize H ≤ j) →
      runOps (W.inputOps base H q₀ i₀ u a₀ a₁ cert e) s j = s j := by
  refine ⟨fun q hq => ?_, fun k hk i hi γ hγ => ?_,
    fun j hj => W.runOps_inputOps_of_not_mem base H q₀ i₀ u a₀ a₁ hcert s hj⟩
  · rw [ctrlWire_zero, W.runOps_inputOps_add base H q₀ i₀ u a₀ a₁ hcert s hs
      (lt_of_lt_of_le hq (Nat.le_add_right _ _))]
    unfold inputTerms
    rw [if_pos hq]
    by_cases h : q = q₀
    · rw [if_pos h, decide_eq_true h]
      rfl
    · rw [if_neg h, decide_eq_false h]
      rfl
  · rw [cellWire_zero, W.runOps_inputOps_add base H q₀ i₀ u a₀ a₁ hcert s hs
      (W.cell_lt_layerSize hk hi hγ), W.inputTerms_cell H q₀ i₀ u a₀ a₁ cert e hi hγ]
    by_cases h : k = i₀
    · subst h
      rw [if_pos rfl, termsVal_cellTerms u hne]
      congr 3
      simp [List.getD_eq_getElem?_getD, hk]
    · rw [if_neg h]
      have h0 : ((List.replicate W.numStacks ([] : List ℕ)).set i₀
          (inputWord u a₀ a₁ cert e s)).getD k [] = [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]
        simp [hk]
      rw [h0]
      rfl

/-- The controlled negations of the program of the input row: each has at least one and at
most three wires, all distinct, not before `cert` and in or before the layer of the moment
`0`. -/
theorem forall_mem_inputOps (base H q₀ i₀ : ℕ) (u : List ℕ) (a₀ a₁ : ℕ) {cert e : ℕ}
    (hcert : cert + e ≤ base) :
    ∀ op ∈ W.inputOps base H q₀ i₀ u a₀ a₁ cert e,
      op ≠ [] ∧ op.length ≤ 3 ∧ op.Nodup ∧ ∀ a ∈ op, cert ≤ a ∧ a < base + W.layerSize H := by
  intro op hop
  have hblock := W.isBlock_inputAssign base H q₀ i₀ u a₀ a₁ hcert
  obtain ⟨h1, h2, h3, h4, -⟩ := hblock.isLayered.forall_mem_flatMap_assignOps
    (fun a ha ctl hctl => ⟨((hblock.2 a ha).2.2 ctl hctl).2.1, ((hblock.2 a ha).2.2 ctl hctl).2.2⟩)
    op hop
  refine ⟨h1, h2, h3, fun a ha => ⟨?_, h4 a ha⟩⟩
  obtain ⟨b, hb, hop⟩ := List.mem_flatMap.1 hop
  obtain ⟨ctl, hctl, rfl⟩ := List.mem_map.1 hop
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb
  rcases List.mem_append.1 ha with ha | ha
  · exact ((W.forall_mem_inputTerms H q₀ i₀ u a₀ a₁ cert e j ctl hctl).2 a ha).1
  · rw [List.mem_singleton] at ha
    rw [ha]
    change cert ≤ base + j
    omega

end WindowMachine

end Complexity
