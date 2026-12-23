import Canon.Lemmas.Complexity.Tableau.Digits
import Canon.Lemmas.Complexity.Window.StepTable

/-!
# The run of the tableau of a window machine

The program `Complexity.WindowMachine.tableauOps` of the tableau of `T` steps of a valid window
machine, run on wires whose layer of the moment `0` holds a configuration of the machine and
whose later layers hold `false`, leaves in the layer of the moment `T` the configuration after
`T` steps (`Complexity.WindowMachine.runOps_tableauOps`), when the stacks have more cells than
the height that a stack can reach. Its controlled negations have at most three distinct wires,
all wires of the tableau (`Complexity.WindowMachine.forall_mem_tableauOps`).
-/

namespace Complexity

namespace WindowMachine

open Quantum.Wire Tableau

variable (W : WindowMachine)

/-- The distance between two layers does not depend on the first wire of the tableau. -/
theorem rowSize_layout (base H : ℕ) : (W.layout base H).rowSize = W.stride H := by
  have hlev : ∀ q, (W.layout base H).levelStart q = (W.layout 0 H).levelStart q := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih =>
      change (W.layout base H).levelStart q + _ = (W.layout 0 H).levelStart q + _
      rw [ih]
      rfl
  unfold stride Layout.rowSize
  rw [hlev]
  rfl

/-- The wire of a control state in the layout of the tableau. -/
theorem stateWire_layout (base H t q : ℕ) :
    (W.layout base H).stateWire t q = W.ctrlWire base H t q := by
  unfold Layout.stateWire Layout.rowStart ctrlWire
  rw [rowSize_layout]
  rfl

/-- The wire of a letter in a cell in the layout of the tableau. -/
theorem cellWire_layout (base H t k i γ : ℕ) :
    (W.layout base H).cellWire t k i γ = W.cellWire base H t k i γ := by
  unfold Layout.cellWire Layout.rowStart cellWire
  rw [rowSize_layout]
  rfl

/-- The end of the state and the cells of the last row is the end of the tableau. -/
theorem rowStart_add_mainSize (base H T : ℕ) :
    (W.layout base H).rowStart T + (W.layout base H).mainSize = base + W.tableauSize H T := by
  unfold Layout.rowStart tableauSize
  rw [rowSize_layout]
  change base + T * W.stride H + W.layerSize H = _
  omega

/-- The controlled negations of the tableau: each has at least one and at most three wires, all
distinct wires of the tableau, when the stacks have at least as many cells as the window. -/
theorem forall_mem_tableauOps (base H T : ℕ) (hH : W.window ≤ H) :
    ∀ op ∈ W.tableauOps base H T, op ≠ [] ∧ op.length ≤ 3 ∧ op.Nodup ∧
      ∀ a ∈ op, base ≤ a ∧ a < base + W.tableauSize H T := by
  intro op hop
  have hst := (W.layout base H).isStage_assigns (Or.inr hH) W.tabNs W.tabRep T
  obtain ⟨h1, h2, h3, h4, -⟩ := hst.1.forall_mem_flatMap_assignOps
    (fun a ha ctl hctl => ⟨(hst.2 a ha ctl hctl).1, (hst.2 a ha ctl hctl).2.1⟩) op hop
  refine ⟨h1, h2, h3, fun a ha => ⟨?_, W.rowStart_add_mainSize base H T ▸ h4 a ha⟩⟩
  obtain ⟨b, hb, hop'⟩ := List.mem_flatMap.1 hop
  obtain ⟨ctl, hctl, rfl⟩ := List.mem_map.1 hop'
  rcases List.mem_append.1 ha with ha | ha
  · exact (hst.2 b hb ctl hctl).2.2 a ha
  · rw [List.mem_singleton] at ha
    rw [ha]
    exact (Nat.le_add_right _ _).trans (hst.1.2 b hb).1

variable {W}

/-- The number of the window of a configuration of the machine, in the layout of the tableau,
is a window number of the configuration. -/
theorem isWinNum_winIdx {c : ℕ × List (List ℕ)} (hc : W.IsCfg c) (base H : ℕ) :
    W.IsWinNum c ((W.layout base H).winIdx c.1 fun k => c.2.getD k []) := by
  have hlet : ∀ k < (W.layout base H).κ, ∀ a ∈ c.2.getD k [], a < (W.layout base H).A := by
    intro k hk a ha
    have hk' : k < c.2.length := by
      rw [hc.2.1]
      exact hk
    rw [List.getD_eq_getElem _ _ hk'] at ha
    exact hc.2.2 _ (List.getElem_mem hk') a ha
  refine ⟨Layout.idx_mod (L := W.layout base H) hc.1 _, fun k hk i hi => ?_⟩
  have hp : k * W.window + i < W.numStacks * W.window := by
    have : (k + 1) * W.window ≤ W.numStacks * W.window := Nat.mul_le_mul_right _ hk
    rw [Nat.succ_mul] at this
    omega
  have h := Layout.idx_div_mod (L := W.layout base H) (σ := c.1)
    (S := fun k => c.2.getD k []) hc.1 hlet (p := k * W.window + i)
    ((W.layout base H).κ * (W.layout base H).B) hp le_rfl
  have hdiv : (k * W.window + i) / W.window = k := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hi,
      Nat.zero_add]
  have hmod : (k * W.window + i) % W.window = i := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  have hdigit : (W.layout base H).digit (fun k => c.2.getD k []) (k * W.window + i) =
      ((c.2.getD k [])[i]?).elim 0 (· + 1) := by
    change ((c.2.getD ((k * W.window + i) / W.window) [])[(k * W.window + i) % W.window]?).elim 0
      (· + 1) = _
    rw [hdiv, hmod]
  rw [← hdigit, ← h]
  rfl

/-- **The run of the tableau.** Let the layer of the moment `0` hold a configuration `c` of a
valid machine, no stack of which can grow to `H` letters in `T + 1` steps, and let the later
layers hold `false`. After the program of the tableau of `T` steps the layer of the moment `T`
holds the configuration after `T` steps, and no wire outside the later layers has changed. -/
theorem runOps_tableauOps (hW : W.IsValid) (base H T : ℕ) {c : ℕ × List (List ℕ)}
    (hc : W.IsCfg c) (hH : ∀ S ∈ c.2, S.length + (T + 1) * W.window < H) (s : ℕ → Bool)
    (hq : ∀ q < W.numStates, s (W.ctrlWire base H 0 q) = decide (q = c.1))
    (hcell : ∀ k < W.numStacks, ∀ i < H, ∀ γ < W.numSymbols,
      s (W.cellWire base H 0 k i γ) = decide ((c.2.getD k [])[i]? = some γ))
    (hzero : ∀ j, base + W.layerSize H ≤ j → j < base + W.tableauSize H T → s j = false) :
    (∀ q < W.numStates, runOps (W.tableauOps base H T) s (W.ctrlWire base H T q) =
        decide (q = (W.step^[T] c).1)) ∧
    (∀ k < W.numStacks, ∀ i < H, ∀ γ < W.numSymbols,
      runOps (W.tableauOps base H T) s (W.cellWire base H T k i γ) =
        decide (((W.step^[T] c).2.getD k [])[i]? = some γ)) ∧
    ∀ j, (j < base + W.layerSize H ∨ base + W.tableauSize H T ≤ j) →
      runOps (W.tableauOps base H T) s j = s j := by
  have hBH : (W.layout base H).κ = 0 ∨ (W.layout base H).B ≤ (W.layout base H).H := by
    rcases Nat.eq_zero_or_pos W.numStacks with h0 | h0
    · exact Or.inl h0
    · right
      have h0' : 0 < c.2.length := by
        rw [hc.2.1]
        exact h0
      have h1 := hH _ (List.getElem_mem h0')
      have h2 : W.window ≤ (T + 1) * W.window := Nat.le_mul_of_pos_left _ (Nat.succ_pos T)
      change W.window ≤ H
      omega
  have hst := (W.layout base H).isStage_assigns hBH W.tabNs W.tabRep T
  have hlo : (W.layout base H).base + (W.layout base H).mainSize = base + W.layerSize H := rfl
  have hhi := W.rowStart_add_mainSize base H T
  obtain ⟨h1, h2⟩ := runOps_flatMap_assignOps_of_isLayered hst.1 s
  have hsol : ∀ x ∈ (W.layout base H).assigns W.tabNs W.tabRep T,
      runOps (W.tableauOps base H T) s x.1 = termsVal x.2 (runOps (W.tableauOps base H T) s) := by
    intro x hx
    have hx' := hst.1.2 x hx
    have h := h1 x hx
    rw [hzero x.1 (by omega) (by omega), Bool.false_xor] at h
    exact h
  have hkeep : ∀ j, (j < base + W.layerSize H ∨ base + W.tableauSize H T ≤ j) →
      runOps (W.tableauOps base H T) s j = s j := by
    intro j hj
    refine h2 j fun a ha => ?_
    have := hst.1.2 a ha
    omega
  -- the rows of the tableau hold the configurations of the run
  have key : ∀ t, t ≤ T →
      (∀ u < W.numStates, runOps (W.tableauOps base H T) s ((W.layout base H).stateWire t u) =
        decide (u = (W.step^[t] c).1)) ∧
      ∀ k < W.numStacks, ∀ i < H, ∀ a < W.numSymbols,
        runOps (W.tableauOps base H T) s ((W.layout base H).cellWire t k i a) =
          decide (((W.step^[t] c).2.getD k [])[i]? = some a) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨fun u hu => ?_, fun k hk i hi a ha => ?_⟩
      · rw [stateWire_layout, hkeep _ (Or.inl ?_), hq u hu]
        · rfl
        · unfold ctrlWire layerSize
          omega
      · rw [cellWire_layout, hkeep _ (Or.inl ?_), hcell k hk i hi a ha]
        · rfl
        · have h3 := (W.layout base H).cellWire_lt (t := 0) hk hi ha
          rw [cellWire_layout] at h3
          have h4 : (W.layout base H).rowStart 0 + (W.layout base H).mainSize =
              base + W.layerSize H := by
            simp [Layout.rowStart, hlo.symm]
          omega
    | succ t ih =>
      intro ht
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hct : W.IsCfg (W.step^[t] c) := hW.isCfg_iterate_step hc t
      have hsolt : ∀ x ∈ (W.layout base H).stepAssign W.tabNs W.tabRep t,
          runOps (W.tableauOps base H T) s x.1 =
            termsVal x.2 (runOps (W.tableauOps base H T) s) := fun x hx =>
        hsol x (List.mem_flatMap.2 ⟨t, List.mem_range.2 (by omega), hx⟩)
      have hlet : ∀ k < (W.layout base H).κ, ∀ a ∈ (W.step^[t] c).2.getD k [],
          a < (W.layout base H).A := by
        intro k hk a ha
        have hk' : k < (W.step^[t] c).2.length := by
          rw [hct.2.1]
          exact hk
        rw [List.getD_eq_getElem _ _ hk'] at ha
        exact hct.2.2 _ (List.getElem_mem hk') a ha
      have hlen : ∀ k < (W.layout base H).κ,
          ((W.step^[t] c).2.getD k []).length ≤ (W.layout base H).H := by
        intro k hk
        have h3 := hW.length_iterate_step_le hc k t
        have hk' : k < c.2.length := by
          rw [hc.2.1]
          exact hk
        have h4 := hH _ (List.getElem_mem hk')
        rw [List.getD_eq_getElem _ _ hk'] at h3
        have h5 : t * W.window ≤ (T + 1) * W.window := Nat.mul_le_mul_right _ (by omega)
        change _ ≤ H
        omega
      obtain ⟨hs1, hs2⟩ := Layout.stepAssign_of_solution (L := W.layout base H)
        (S := fun k => (W.step^[t] c).2.getD k []) hBH hsolt hct.1 hlet hlen ih1 ih2
      obtain ⟨e1, -, e3⟩ := hW.step_eq_tab hct (isWinNum_winIdx hct base H)
      rw [Function.iterate_succ_apply']
      refine ⟨fun u hu => ?_, fun k hk i hi a ha => ?_⟩
      · rw [hs1 u hu, e1]
      · rw [hs2 k hk i hi a ha, e3 k hk]
        rfl
  obtain ⟨k1, k2⟩ := key T le_rfl
  refine ⟨fun q hq' => ?_, fun k hk i hi γ hγ => ?_, hkeep⟩
  · rw [← stateWire_layout]
    exact k1 q hq'
  · rw [← cellWire_layout]
    exact k2 k hk i hi γ hγ

end WindowMachine

end Complexity
