import Canon.Lemmas.Complexity.CircuitAcceptance.Defs
import Canon.Lemmas.Quantum.Register.Measure

/-!
# Idle qubits do not change the acceptance probability

A circuit that uses `width G c` qubits may be run on any larger register: the further qubits
stay in the state `0`, and the first qubit is measured as `1` with the same probability.

* `Complexity.CircuitAcceptance.circuitMatrix_eq_place`: on a larger register the matrix of the
  circuit is the matrix on the smaller register, placed on the first qubits.
* `Complexity.CircuitAcceptance.measureProb_place_zero`: a matrix placed on the first qubits
  and the matrix itself give the same probability to measure `1` at the first qubit, from the
  all-zero state.
* `Complexity.CircuitAcceptance.accAt_eq_acc`: the acceptance probability on `W` qubits is the
  acceptance probability, once `W` is at least the number of qubits that the circuit uses.
-/

namespace Complexity.CircuitAcceptance

open Quantum Quantum.Register

variable {N : ℕ}

/-- The number of qubits used by a circuit with a first step `s`: the larger of the number of
qubits that `s` reaches and the number used by the other steps. -/
theorem width_cons (G : Fin N → Gate) (s : Fin N × ℕ) (c : List (Fin N × ℕ)) :
    width G (s :: c) = max (s.2 + (G s.1).1) (width G c) :=
  rfl

/-- A circuit uses at least one qubit. -/
theorem one_le_width (G : Fin N → Gate) (c : List (Fin N × ℕ)) : 1 ≤ width G c := by
  induction c with
  | nil => exact le_rfl
  | cons s c ih => exact le_max_of_le_right ih

/-- A circuit all of whose steps fit into `W ≥ 1` qubits uses at most `W` qubits. -/
theorem width_le (G : Fin N → Gate) {c : List (Fin N × ℕ)} {W : ℕ} (hW : 1 ≤ W)
    (h : ∀ s ∈ c, s.2 + (G s.1).1 ≤ W) : width G c ≤ W := by
  induction c with
  | nil => exact hW
  | cons t c ih =>
    rw [width_cons]
    exact max_le (h t List.mem_cons_self) (ih fun s hs => h s (List.mem_cons_of_mem _ hs))

/-- The matrix of a step that fits into the register is the matrix of its gate, placed. -/
theorem stepMatrix_eq_place_of_le (G : Fin N → Gate) (n : ℕ) (s : Fin N × ℕ)
    (h : s.2 + (G s.1).1 ≤ n) : stepMatrix G n s = place (G s.1).2.1 n s.2 h :=
  dif_pos h

/-- On a register of `W ≥ w` qubits, the matrix of a circuit that uses at most `w` qubits is its
matrix on `w` qubits, placed on the first `w` qubits. -/
theorem circuitMatrix_eq_place (G : Fin N → Gate) (c : List (Fin N × ℕ)) {w W : ℕ}
    (hw : width G c ≤ w) (hW : 0 + w ≤ W) :
    circuitMatrix G W c = place (circuitMatrix G w c) W 0 hW := by
  induction c with
  | nil => exact (place_one hW).symm
  | cons s c ih =>
    rw [width_cons] at hw
    have h1 : s.2 + (G s.1).1 ≤ w := le_trans (le_max_left _ _) hw
    have h2 : s.2 + (G s.1).1 ≤ W := by omega
    change circuitMatrix G W c * stepMatrix G W s =
      place (circuitMatrix G w c * stepMatrix G w s) W 0 hW
    rw [ih (le_trans (le_max_right _ _) hw), place_mul, stepMatrix_eq_place_of_le G W s h2,
      stepMatrix_eq_place_of_le G w s h1, place_place]
    congr 2
    exact (zero_add _).symm

/-- From the all-zero state, a matrix on `w ≥ 1` qubits that is placed on the first qubits of a
larger register gives `1` at the first qubit with the same probability as the matrix itself. -/
theorem measureProb_place_zero {w W : ℕ} (U : Matrix (Fin w → Bool) (Fin w → Bool) ℂ)
    (hW : 0 + w ≤ W) (hw : 1 ≤ w) :
    measureProb (place U W 0 hW) (fun _ => false) {y | (List.ofFn y).take 1 = [true]} =
      measureProb U (fun _ => false) {y | (List.ofFn y).take 1 = [true]} := by
  have hW0 : 0 < W := by omega
  have hw0 : 0 < w := by omega
  unfold measureProb
  have hsum : ∀ y : Fin W → Bool,
      Set.indicator {y : Fin W → Bool | (List.ofFn y).take 1 = [true]}
        (fun y => Complex.normSq (place U W 0 hW y fun _ => false)) y =
      if ∀ i : Fin W, (i : ℕ) < 0 ∨ 0 + w ≤ (i : ℕ) → (fun _ => false : Fin W → Bool) i = y i then
        (if y ⟨0, hW0⟩ = true then
          Complex.normSq (U (window hW y) (window hW fun _ => false)) else 0)
      else 0 := by
    intro y
    have e : (∀ i : Fin W, (i : ℕ) < 0 ∨ 0 + w ≤ (i : ℕ) → y i = false) ↔
        ∀ i : Fin W, (i : ℕ) < 0 ∨ 0 + w ≤ (i : ℕ) → (fun _ => false : Fin W → Bool) i = y i := by
      simp only [eq_comm]
    have hm : y ∈ {y : Fin W → Bool | (List.ofFn y).take 1 = [true]} ↔ y ⟨0, hW0⟩ = true := by
      change (List.ofFn y).take 1 = [true] ↔ _
      rw [take_one_ofFn hW0]
      simp
    rw [Set.indicator_apply, place_apply, if_congr e rfl rfl, if_congr hm rfl rfl]
    by_cases hy : ∀ i : Fin W, (i : ℕ) < 0 ∨ 0 + w ≤ (i : ℕ) →
        (fun _ => false : Fin W → Bool) i = y i
    · rw [if_pos hy, if_pos hy]
    · rw [if_neg hy, if_neg hy]
      simp
  rw [Finset.sum_congr rfl fun y _ => hsum y, sum_agree hW]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hm : u ∈ {y : Fin w → Bool | (List.ofFn y).take 1 = [true]} ↔ u ⟨0, hw0⟩ = true := by
    change (List.ofFn u).take 1 = [true] ↔ _
    rw [take_one_ofFn hw0]
    simp
  have hs : splice 0 (fun _ => false : Fin W → Bool) u ⟨0, hW0⟩ = u ⟨0, hw0⟩ := by
    simp [splice, hw0]
  rw [Set.indicator_apply, if_congr hm rfl rfl, window_splice, hs]
  rfl

/-- The acceptance probability of a circuit on `W` qubits is its acceptance probability, as soon
as `W` is at least the number of qubits that the circuit uses: idle qubits change nothing. -/
theorem accAt_eq_acc (G : Fin N → Gate) (c : List (Fin N × ℕ)) {W : ℕ} (hW : width G c ≤ W) :
    accAt G W c = acc G c := by
  have hW' : 0 + width G c ≤ W := by omega
  unfold acc accAt
  rw [circuitMatrix_eq_place G c le_rfl hW', measureProb_place_zero _ hW' (one_le_width G c)]

end Complexity.CircuitAcceptance
