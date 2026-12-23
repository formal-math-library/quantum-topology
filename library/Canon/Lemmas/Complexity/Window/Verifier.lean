import Canon.Lemmas.Complexity.Window.InputRow
import Canon.Lemmas.Complexity.Window.TableauRun

/-!
# The run of a window machine as a reversible program

The program `Complexity.WindowMachine.verifierOps` runs a window machine for `T` steps on a word
made of constant letters `u` followed by `e` letters, each one of two letters according to the
value of one of the wires `1, …, e`, and then copies to a fresh wire whether the top letter of a
chosen stack is a chosen letter. It consists of the input row
(`Complexity.WindowMachine.inputOps`), the tableau (`Complexity.WindowMachine.tableauOps`) and
one controlled negation.

* `Complexity.WindowMachine.verifierHeight`, `Complexity.WindowMachine.verifierOut`: the number
  of cells of a stack and the wire of the answer.
* `Complexity.WindowMachine.runOps_verifierOps`: the value of the wire of the answer.
* `Complexity.WindowMachine.forall_mem_verifierOps`: the controlled negations of the program.
-/

namespace Complexity

namespace WindowMachine

open Quantum.Wire

variable (W : WindowMachine)

/-- The number of cells of a stack in the tableau of `T` steps on a word of `n` constant letters
and `e` other letters: more than the length that a stack can reach. -/
def verifierHeight (n e T : ℕ) : ℕ :=
  n + e + (T + 1) * W.window + 1

/-- The wire of the answer: the first wire behind the tableau, which starts at the wire
`e + 1`. -/
def verifierOut (n e T : ℕ) : ℕ :=
  e + 1 + W.tableauSize (W.verifierHeight n e T) T

/-- The program that runs the machine, from the control state `q₀`, for `T` steps on the word of
`inputWord` on the stack `i₀`, read from the wires `1, …, e`, and then negates the wire of the
answer when the top letter of the stack `i₁` is `b`. -/
def verifierOps (q₀ i₀ i₁ a₀ a₁ b : ℕ) (u : List ℕ) (e T : ℕ) : List (List ℕ) :=
  W.inputOps (e + 1) (W.verifierHeight u.length e T) q₀ i₀ u a₀ a₁ 1 e ++
    W.tableauOps (e + 1) (W.verifierHeight u.length e T) T ++
      [[W.cellWire (e + 1) (W.verifierHeight u.length e T) T i₁ 0 b,
        W.verifierOut u.length e T]]

/-- The wire of a letter in a cell of the last layer lies before the wire of the answer. -/
theorem cellWire_lt_verifierOut {n e T k i γ : ℕ} (hk : k < W.numStacks)
    (hi : i < W.verifierHeight n e T) (hγ : γ < W.numSymbols) :
    W.cellWire (e + 1) (W.verifierHeight n e T) T k i γ < W.verifierOut n e T := by
  have h := W.cell_lt_layerSize hk hi hγ
  unfold cellWire verifierOut tableauSize
  omega

variable {W}

/-- **The answer of the program of a run.** For a valid machine, a control state `q₀`, stacks
`i₀` and `i₁` and letters of the machine, and values of the wires that are `false` above the
wire `e`, the program leaves on the wire of the answer whether, after `T` steps from the control
state `q₀` with the word of `inputWord` on the stack `i₀`, the top letter of the stack `i₁` is
`b`. -/
theorem runOps_verifierOps (hW : W.IsValid) {q₀ i₀ i₁ a₀ a₁ b : ℕ} (hq₀ : q₀ < W.numStates)
    (hi₀ : i₀ < W.numStacks) (hi₁ : i₁ < W.numStacks) (ha₀ : a₀ < W.numSymbols)
    (ha₁ : a₁ < W.numSymbols) (hne : a₀ ≠ a₁) (hb : b < W.numSymbols) {u : List ℕ}
    (hu : ∀ a ∈ u, a < W.numSymbols) (e T : ℕ) (s : ℕ → Bool) (hs : ∀ j, e < j → s j = false) :
    runOps (W.verifierOps q₀ i₀ i₁ a₀ a₁ b u e T) s (W.verifierOut u.length e T) =
      decide (((W.step^[T] (q₀, (List.replicate W.numStacks ([] : List ℕ)).set i₀
        (inputWord u a₀ a₁ 1 e s))).2.getD i₁ [])[0]? = some b) := by
  set H := W.verifierHeight u.length e T with hH
  have hH0 : 0 < H := by
    rw [hH, verifierHeight]
    omega
  have hle : W.layerSize H ≤ W.tableauSize H T := Nat.le_add_left _ _
  obtain ⟨hq, hcell, hrest⟩ := W.runOps_inputOps (e + 1) H (q₀ := q₀) hi₀ u hne
    (cert := 1) (e := e) (by omega) s fun j _ => hs _ (by omega)
  -- the start configuration
  have hlen : (inputWord u a₀ a₁ 1 e s).length = u.length + e := by
    simp [inputWord]
  have hc : W.IsCfg (q₀, (List.replicate W.numStacks ([] : List ℕ)).set i₀
      (inputWord u a₀ a₁ 1 e s)) := by
    refine ⟨hq₀, by simp, fun S hS γ hγ => ?_⟩
    rcases List.mem_or_eq_of_mem_set hS with hS | rfl
    · rw [List.eq_of_mem_replicate hS] at hγ
      exact absurd hγ List.not_mem_nil
    · rcases List.mem_append.1 hγ with hγ | hγ
      · exact hu γ hγ
      · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hγ
        split_ifs
        · exact ha₁
        · exact ha₀
  have hheight : ∀ S ∈ (q₀, (List.replicate W.numStacks ([] : List ℕ)).set i₀
      (inputWord u a₀ a₁ 1 e s)).2, S.length + (T + 1) * W.window < H := by
    intro S hS
    rw [hH, verifierHeight]
    rcases List.mem_or_eq_of_mem_set hS with hS | rfl
    · rw [List.eq_of_mem_replicate hS, List.length_nil]
      omega
    · rw [hlen]
      omega
  obtain ⟨-, h2, h3⟩ := runOps_tableauOps hW (e + 1) H T hc hheight
    (runOps (W.inputOps (e + 1) H q₀ i₀ u a₀ a₁ 1 e) s) hq hcell
    fun j hj _ => by rw [hrest j (Or.inr hj), hs j (by omega)]
  have hout : W.verifierOut u.length e T = e + 1 + W.tableauSize H T := rfl
  rw [verifierOps, runOps_append, runOps_append, runOps_cons, runOps_nil, applyOp_pair,
    Function.update_self, h2 i₁ hi₁ 0 hH0 b hb, hout, h3 _ (Or.inr (le_refl _)),
    hrest _ (Or.inr (by omega)), hs _ (by omega), Bool.false_xor]

variable (W)

/-- The controlled negations of the program of a run: each has at least one and at most three
wires, all distinct, none of them the wire `0` or behind the wire of the answer. -/
theorem forall_mem_verifierOps (q₀ i₀ : ℕ) {i₁ : ℕ} (hi₁ : i₁ < W.numStacks) (a₀ a₁ : ℕ) {b : ℕ}
    (hb : b < W.numSymbols) (u : List ℕ) (e T : ℕ) :
    ∀ op ∈ W.verifierOps q₀ i₀ i₁ a₀ a₁ b u e T, op ≠ [] ∧ op.length ≤ 3 ∧ op.Nodup ∧
      ∀ a ∈ op, 1 ≤ a ∧ a ≤ W.verifierOut u.length e T := by
  intro op hop
  have hH0 : 0 < W.verifierHeight u.length e T := by
    rw [verifierHeight]
    omega
  have hwin : W.window ≤ W.verifierHeight u.length e T := by
    rw [verifierHeight, Nat.succ_mul]
    omega
  have hle : W.layerSize (W.verifierHeight u.length e T) ≤
      W.tableauSize (W.verifierHeight u.length e T) T := Nat.le_add_left _ _
  have hout : W.verifierOut u.length e T =
      e + 1 + W.tableauSize (W.verifierHeight u.length e T) T := rfl
  rw [verifierOps, List.mem_append, List.mem_append, List.mem_singleton] at hop
  rcases hop with (hop | hop) | rfl
  · obtain ⟨h1, h2, h3, h4⟩ := W.forall_mem_inputOps (e + 1) (W.verifierHeight u.length e T)
      q₀ i₀ u a₀ a₁ (cert := 1) (e := e) (by omega) op hop
    exact ⟨h1, h2, h3, fun a ha => ⟨(h4 a ha).1, by have := (h4 a ha).2; omega⟩⟩
  · obtain ⟨h1, h2, h3, h4⟩ := W.forall_mem_tableauOps (e + 1) (W.verifierHeight u.length e T) T
      hwin op hop
    exact ⟨h1, h2, h3, fun a ha => ⟨by have := (h4 a ha).1; omega,
      by have := (h4 a ha).2; omega⟩⟩
  · have hlt := W.cellWire_lt_verifierOut (n := u.length) (e := e) (T := T) hi₁ hH0 hb
    have hge : 1 ≤ W.cellWire (e + 1) (W.verifierHeight u.length e T) T i₁ 0 b := by
      unfold cellWire
      omega
    refine ⟨by simp, by simp, ?_, fun a ha => ?_⟩
    · rw [List.nodup_cons]
      exact ⟨fun h => hlt.ne (List.mem_singleton.1 h), List.nodup_singleton _⟩
    · rcases List.mem_cons.1 ha with rfl | ha
      · exact ⟨hge, hlt.le⟩
      · rw [List.mem_singleton] at ha
        rw [ha]
        exact ⟨hge.trans hlt.le, le_refl _⟩

end WindowMachine

end Complexity
