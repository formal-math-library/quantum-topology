import Canon.Lemmas.Complexity.CircuitAcceptance.Circuit
import Canon.Lemmas.Complexity.CircuitAcceptance.Idle

/-!
# Hardwiring the input of a circuit

A circuit that is run on the basis state of an input `x` followed by zeros accepts with the
same probability as the circuit with the input hardwired: NOT gates at the qubits where `x` has
a `1`, then the steps of the circuit that fit into the register, run on the all-zero state.

* `Complexity.CircuitAcceptance.writeAt`: a bit string with the bits from the place `j` on
  negated where a word has `true`.
* `Complexity.CircuitAcceptance.circuitMatrix_hardwire`: the NOT gates of `hardwire` send the
  basis state of `z` to the basis state of `writeAt j x z`.
* `Complexity.CircuitAcceptance.circuitMatrix_filter`: the steps that do not fit into the
  register may be left out.
* `Complexity.CircuitAcceptance.acc_reduct`: the acceptance probability of the circuit
  `reduct … x c` is the probability that `c`, on `W` qubits in the basis state of `x` followed by
  zeros, gives `1` at the first qubit.
-/

namespace Complexity.CircuitAcceptance

open Quantum Quantum.Register

variable {N : ℕ}

/-- The bit string `z` with the bit at each place `j + m` negated when the letter `m` of the
word `x` is `true`. -/
def writeAt {W : ℕ} (j : ℕ) (x : List Bool) (z : Fin W → Bool) : Fin W → Bool :=
  fun i => if j ≤ (i : ℕ) then xor (z i) (x.getD ((i : ℕ) - j) false) else z i

/-- The empty word changes no bit. -/
theorem writeAt_nil {W : ℕ} (j : ℕ) (z : Fin W → Bool) : writeAt j [] z = z := by
  funext i
  simp [writeAt]

/-- A first letter `false` leaves the bit at the place `j` as it is. -/
theorem writeAt_false_cons {W : ℕ} (j : ℕ) (x : List Bool) (z : Fin W → Bool) :
    writeAt j (false :: x) z = writeAt (j + 1) x z := by
  funext i
  unfold writeAt
  by_cases h1 : j + 1 ≤ (i : ℕ)
  · have h2 : (i : ℕ) - j = ((i : ℕ) - (j + 1)) + 1 := by omega
    rw [if_pos (by omega), if_pos h1, h2, List.getD_cons_succ]
  · rw [if_neg h1]
    by_cases h3 : j ≤ (i : ℕ)
    · have h2 : (i : ℕ) - j = 0 := by omega
      rw [if_pos h3, h2]
      simp
    · rw [if_neg h3]

/-- A first letter `true` negates the bit at the place `j`. -/
theorem writeAt_true_cons {W : ℕ} (j : ℕ) (hj : j < W) (x : List Bool) (z : Fin W → Bool) :
    writeAt j (true :: x) z = writeAt (j + 1) x (Function.update z ⟨j, hj⟩ (!z ⟨j, hj⟩)) := by
  funext i
  unfold writeAt
  by_cases h1 : j + 1 ≤ (i : ℕ)
  · have h2 : (i : ℕ) - j = ((i : ℕ) - (j + 1)) + 1 := by omega
    have h4 : i ≠ ⟨j, hj⟩ := fun h => by
      rw [h] at h1
      exact absurd h1 (by simp)
    rw [if_pos (by omega), if_pos h1, h2, List.getD_cons_succ, Function.update_of_ne h4]
  · rw [if_neg h1]
    by_cases h3 : j ≤ (i : ℕ)
    · have h4 : i = ⟨j, hj⟩ := Fin.ext (by simp; omega)
      subst h4
      simp
    · have h4 : i ≠ ⟨j, hj⟩ := fun h => by
        rw [h] at h3
        exact h3 le_rfl
      rw [if_neg h3, Function.update_of_ne h4]

/-- Written from the place `0` onto the all-zero bit string, a word gives the bit string of its
letters, followed by zeros. -/
theorem writeAt_zero_false {W : ℕ} (x : List Bool) :
    writeAt 0 x (fun _ => false : Fin W → Bool) = fun i : Fin W => x.getD i false := by
  funext i
  simp [writeAt]

/-- The matrix of a step whose gate is known and fits into the register. -/
theorem stepMatrix_eq_place_of_eq (G : Fin N → Gate) {i : Fin N} {g : Gate} (hg : G i = g)
    (n p : ℕ) (h : p + g.1 ≤ n) : stepMatrix G n (i, p) = place g.2.1 n p h := by
  subst hg
  exact dif_pos h

/-- A NOT gate at the qubit `j` sends the basis state of `z` to the basis state of `z` with the
bit `j` negated. -/
theorem stepMatrix_not (G : Fin N → Gate) {iX : Fin N} (hX : G iX = notGate) {W j : ℕ}
    (hj : j < W) (y z : Fin W → Bool) :
    stepMatrix G W (iX, j) y z =
      if y = Function.update z ⟨j, hj⟩ (!z ⟨j, hj⟩) then 1 else 0 := by
  have h : j + 1 ≤ W := Nat.succ_le_of_lt hj
  rw [stepMatrix_eq_place_of_eq G hX W j h]
  change (if ∀ i : Fin W, (i : ℕ) < j ∨ j + 1 ≤ (i : ℕ) → y i = z i then
    (if window h y = notPerm (window h z) then (1 : ℂ) else 0) else 0) = _
  have hwin : window h y = notPerm (window h z) ↔ y ⟨j, hj⟩ = !z ⟨j, hj⟩ := by
    constructor
    · intro hw
      exact congrFun hw 0
    · intro hw
      funext m
      obtain rfl : m = 0 := Subsingleton.elim _ _
      exact hw
  by_cases hy : y = Function.update z ⟨j, hj⟩ (!z ⟨j, hj⟩)
  · rw [if_pos hy, if_pos, if_pos]
    · rw [hwin, hy, Function.update_self]
    · intro i hi
      have h4 : i ≠ ⟨j, hj⟩ := fun h => by
        rw [h] at hi
        simp at hi
      rw [hy, Function.update_of_ne h4]
  · rw [if_neg hy]
    split_ifs with h1 h2
    · exfalso
      apply hy
      funext i
      by_cases h4 : i = ⟨j, hj⟩
      · subst h4
        rw [Function.update_self]
        exact hwin.1 h2
      · rw [Function.update_of_ne h4]
        exact h1 i (by
          have : (i : ℕ) ≠ j := fun h => h4 (Fin.ext h)
          omega)
    · rfl
    · rfl

/-- The NOT gates that hardwire the word `x` from the qubit `j` on send the basis state of `z`
to the basis state of `writeAt j x z`. -/
theorem circuitMatrix_hardwire (G : Fin N → Gate) {iX : Fin N} (hX : G iX = notGate) {W : ℕ}
    (x : List Bool) (j : ℕ) (hj : j + x.length ≤ W) (y z : Fin W → Bool) :
    circuitMatrix G W (hardwire iX j x) y z = if y = writeAt j x z then 1 else 0 := by
  induction x generalizing j z with
  | nil =>
    rw [writeAt_nil]
    exact Matrix.one_apply
  | cons b x ih =>
    rw [List.length_cons] at hj
    cases b
    · rw [writeAt_false_cons]
      exact ih (j + 1) (by omega) z
    · have hjW : j < W := by omega
      rw [writeAt_true_cons j hjW]
      change (circuitMatrix G W (hardwire iX (j + 1) x) * stepMatrix G W (iX, j)) y z = _
      rw [Matrix.mul_apply, Finset.sum_eq_single (Function.update z ⟨j, hjW⟩ (!z ⟨j, hjW⟩))]
      · rw [stepMatrix_not G hX hjW, if_pos rfl, mul_one]
        exact ih (j + 1) (by omega) _
      · intro u _ hu
        rw [stepMatrix_not G hX hjW, if_neg hu, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h

/-- The steps of `hardwire` are NOT gates at the qubits `j, …, j + |x| - 1`. -/
theorem mem_hardwire {iX : Fin N} {j : ℕ} {x : List Bool} {s : Fin N × ℕ}
    (hs : s ∈ hardwire iX j x) : s.1 = iX ∧ s.2 < j + x.length := by
  induction x generalizing j with
  | nil => simp [hardwire] at hs
  | cons b x ih =>
    rw [List.length_cons]
    cases b
    · have := ih (j := j + 1) hs
      exact ⟨this.1, by omega⟩
    · rcases List.mem_cons.1 hs with rfl | h
      · exact ⟨rfl, by simp⟩
      · have := ih (j := j + 1) h
        exact ⟨this.1, by omega⟩

/-- The steps of a circuit that do not fit into the register may be left out. -/
theorem circuitMatrix_filter (G : Fin N → Gate) (W : ℕ) (c : List (Fin N × ℕ)) :
    circuitMatrix G W (c.filter fun s => s.2 + (G s.1).1 ≤ W) = circuitMatrix G W c := by
  induction c with
  | nil => rfl
  | cons s c ih =>
    by_cases h : s.2 + (G s.1).1 ≤ W
    · rw [List.filter_cons_of_pos (by simpa using h)]
      change circuitMatrix G W _ * stepMatrix G W s = circuitMatrix G W c * stepMatrix G W s
      rw [ih]
    · rw [List.filter_cons_of_neg (by simpa using h), ih]
      change _ = circuitMatrix G W c * stepMatrix G W s
      rw [stepMatrix, dif_neg h, mul_one]

/-- Hardwiring the input: the circuit that writes the word `x` by NOT gates and then runs the
steps of `c` that fit into `W` qubits accepts with the probability that `c`, on `W` qubits in
the basis state of `x` followed by zeros, gives `1` when its first qubit is measured. -/
theorem acc_reduct (G : Fin N → Gate) {iX : Fin N} (hX : G iX = notGate) (x : List Bool) (W : ℕ)
    (hxW : x.length ≤ W) (hW : 1 ≤ W) (c : List (Fin N × ℕ)) :
    acc G (reduct (fun i => (G i).1) iX W x c) =
      measureProb (circuitMatrix G W c) (fun i => x.getD i false)
        {y | (List.ofFn y).take 1 = [true]} := by
  have hred : reduct (fun i => (G i).1) iX W x c =
      hardwire iX 0 x ++ c.filter fun s => s.2 + (G s.1).1 ≤ W := rfl
  have hw : width G (reduct (fun i => (G i).1) iX W x c) ≤ W := by
    refine width_le G hW fun s hs => ?_
    rw [hred] at hs
    rcases List.mem_append.1 hs with h | h
    · obtain ⟨h1, h2⟩ := mem_hardwire h
      have h3 : (G s.1).1 = 1 := by
        rw [h1, hX]
        rfl
      omega
    · exact of_decide_eq_true (List.mem_filter.1 h).2
  rw [← accAt_eq_acc G _ hw, hred]
  unfold accAt
  rw [circuitMatrix_append_mul, circuitMatrix_filter]
  have hcol : ∀ y : Fin W → Bool,
      (circuitMatrix G W c * circuitMatrix G W (hardwire iX 0 x)) y (fun _ => false) =
        circuitMatrix G W c y fun i => x.getD i false := by
    intro y
    rw [Matrix.mul_apply, Finset.sum_eq_single fun i : Fin W => x.getD i false]
    · rw [circuitMatrix_hardwire G hX x 0 (by omega), writeAt_zero_false, if_pos rfl, mul_one]
    · intro u _ hu
      rw [circuitMatrix_hardwire G hX x 0 (by omega), writeAt_zero_false, if_neg hu, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [measureProb, hcol]

end Complexity.CircuitAcceptance
