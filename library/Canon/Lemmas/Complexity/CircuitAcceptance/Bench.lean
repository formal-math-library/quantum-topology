import Canon.Lemmas.Complexity.CircuitAcceptance.Circuit
import Canon.Lemmas.Complexity.CircuitAcceptance.Idle

/-!
# Circuit acceptance: the bench does not disturb the ring

While the program of a circuit `c` is worked off, each copy runs the circuit `copyCircuit c` on
its register of `L + 3` qubits: the steps of `c` on the ring (the qubits from the qubit `3` on)
and all the other gates on the bench (the qubits `0, 1, 2`). The matrix of such a circuit is the
tensor product of a unitary matrix on the bench and the matrix of `c` on the ring, so that the
first qubit of the ring is measured as `1` with the acceptance probability of `c`
(`Complexity.CircuitAcceptance.measureProb_copyCircuit`).
-/

namespace Complexity.CircuitAcceptance

open Quantum Quantum.Register

variable {N : ℕ}

/-! ### Tensor products of a matrix on the bench and a matrix on the ring -/

/-- The bits of the bench: the first three bits of a bit string. -/
def benchBits {L : ℕ} (x : Fin (L + 3) → Bool) : Fin 3 → Bool :=
  window (show 0 + 3 ≤ L + 3 by omega) x

/-- The bits of the ring: the bits of a bit string after the first three. -/
def ringBits {L : ℕ} (x : Fin (L + 3) → Bool) : Fin L → Bool :=
  window (show 3 + L ≤ L + 3 by omega) x

/-- A bit string on `L + 3` qubits is a bit string on the bench and a bit string on the ring. -/
def splitEquiv (L : ℕ) : (Fin (L + 3) → Bool) ≃ (Fin 3 → Bool) × (Fin L → Bool) where
  toFun x := (benchBits x, ringBits x)
  invFun uv := fun i => if h : (i : ℕ) < 3 then uv.1 ⟨i, h⟩ else uv.2 ⟨i - 3, by omega⟩
  left_inv x := by
    funext i
    by_cases h : (i : ℕ) < 3
    · simp [benchBits, window, h]
    · simp only [benchBits, ringBits, window, h, dite_false]
      congr 1
      ext
      simp only
      omega
  right_inv uv := by
    refine Prod.ext ?_ ?_
    · funext j
      have := j.isLt
      simp [benchBits, window, this]
    · funext j
      simp [ringBits, window]

/-- Two bit strings with the same bits on the bench and on the ring are equal. -/
theorem eq_of_benchBits_of_ringBits {L : ℕ} {x y : Fin (L + 3) → Bool}
    (h₁ : benchBits x = benchBits y) (h₂ : ringBits x = ringBits y) : x = y :=
  (splitEquiv L).injective (Prod.ext h₁ h₂)

/-- The matrix `A ⊗ B` on `L + 3` qubits, for a matrix `A` on the three qubits of the bench and a
matrix `B` on the `L` qubits of the ring. -/
def benchTensor {L : ℕ} (A : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)
    (B : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) :
    Matrix (Fin (L + 3) → Bool) (Fin (L + 3) → Bool) ℂ :=
  Matrix.of fun x y => A (benchBits x) (benchBits y) * B (ringBits x) (ringBits y)

/-- The entries of `A ⊗ B`. -/
theorem benchTensor_apply {L : ℕ} (A : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)
    (B : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) (x y : Fin (L + 3) → Bool) :
    benchTensor A B x y = A (benchBits x) (benchBits y) * B (ringBits x) (ringBits y) :=
  rfl

/-- `(A ⊗ B) (A' ⊗ B') = A A' ⊗ B B'`. -/
theorem benchTensor_mul {L : ℕ} (A A' : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)
    (B B' : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) :
    benchTensor A B * benchTensor A' B' = benchTensor (A * A') (B * B') := by
  ext x z
  rw [Matrix.mul_apply, benchTensor_apply, Matrix.mul_apply, Matrix.mul_apply,
    Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
  refine Fintype.sum_equiv (splitEquiv L) _ _ fun y => ?_
  rw [benchTensor_apply, benchTensor_apply]
  change _ = A (benchBits x) (benchBits y) * A' (benchBits y) (benchBits z) *
    (B (ringBits x) (ringBits y) * B' (ringBits y) (ringBits z))
  ring

/-- `1 ⊗ 1 = 1`. -/
theorem benchTensor_one_one {L : ℕ} :
    benchTensor (1 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)
      (1 : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) = 1 := by
  ext x y
  rw [benchTensor_apply, Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [if_neg hxy]
    by_cases h₁ : benchBits x = benchBits y
    · have h₂ : ringBits x ≠ ringBits y := fun h₂ => hxy (eq_of_benchBits_of_ringBits h₁ h₂)
      rw [if_neg h₂, mul_zero]
    · rw [if_neg h₁, zero_mul]

/-- `A ⊗ 1` is the matrix `A` placed on the first three qubits. -/
theorem benchTensor_one_right {L : ℕ} (A : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) :
    benchTensor A (1 : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) =
      place A (L + 3) 0 (by omega) := by
  ext x y
  rw [benchTensor_apply, place_apply, Matrix.one_apply]
  by_cases h : ringBits x = ringBits y
  · rw [if_pos h, mul_one, if_pos]
    · rfl
    · intro i hi
      have hi3 : 3 ≤ (i : ℕ) := by omega
      have := congrFun h ⟨(i : ℕ) - 3, by omega⟩
      simp only [ringBits, window] at this
      have e : (⟨3 + ((i : ℕ) - 3), by omega⟩ : Fin (L + 3)) = i := by
        ext
        simp only
        omega
      rwa [e] at this
  · rw [if_neg h, mul_zero, if_neg]
    intro h'
    apply h
    funext j
    exact h' _ (by simp)

/-- `1 ⊗ B` is the matrix `B` placed on the qubits from the qubit `3` on. -/
theorem benchTensor_one_left {L : ℕ} (B : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) :
    benchTensor (1 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) B =
      place B (L + 3) 3 (by omega) := by
  ext x y
  rw [benchTensor_apply, place_apply, Matrix.one_apply]
  by_cases h : benchBits x = benchBits y
  · rw [if_pos h, one_mul, if_pos]
    · rfl
    · intro i hi
      have hi3 : (i : ℕ) < 3 := by
        have := i.isLt
        omega
      have := congrFun h ⟨(i : ℕ), hi3⟩
      simp only [benchBits, window] at this
      have e : (⟨0 + (i : ℕ), by omega⟩ : Fin (L + 3)) = i := by
        ext
        simp
      rwa [e] at this
  · rw [if_neg h, zero_mul, if_neg]
    intro h'
    apply h
    funext j
    exact h' _ (by simp)

/-! ### Steps on the bench and steps on the ring -/

/-- Placing at equal places gives equal matrices. -/
theorem place_congr {k n p p' : ℕ} (g : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) (hp : p = p')
    (h : p + k ≤ n) (h' : p' + k ≤ n) : place g n p h = place g n p' h' := by
  subst hp
  rfl

/-- A step at the qubit `0` whose gate has at most three qubits acts on the bench. -/
theorem stepMatrix_zero_eq_benchTensor (G : Fin N → Gate) (L : ℕ) (i : Fin N)
    (hi : (G i).1 ≤ 3) :
    stepMatrix G (L + 3) (i, 0) = benchTensor (stepMatrix G 3 (i, 0)) 1 := by
  rw [stepMatrix_eq_place_of_le G (L + 3) (i, 0) (by simp only; omega),
    stepMatrix_eq_place_of_le G 3 (i, 0) (by simp only; omega), benchTensor_one_right,
    place_place]
  rfl

/-- A step at a qubit `p + 3` acts on the ring, as the step at the qubit `p` of the ring. -/
theorem stepMatrix_add_three_eq_benchTensor (G : Fin N → Gate) (L : ℕ) (i : Fin N) (p : ℕ) :
    stepMatrix G (L + 3) (i, p + 3) = benchTensor 1 (stepMatrix G L (i, p)) := by
  by_cases h : p + (G i).1 ≤ L
  · rw [stepMatrix_eq_place_of_le G (L + 3) (i, p + 3) (by simp only; omega),
      stepMatrix_eq_place_of_le G L (i, p) h, benchTensor_one_left, place_place]
    exact place_congr _ (Nat.add_comm p 3) _ _
  · have h₁ : stepMatrix G (L + 3) (i, p + 3) = 1 := dif_neg (by simp only; omega)
    have h₂ : stepMatrix G L (i, p) = 1 := dif_neg h
    rw [h₁, h₂, benchTensor_one_one]

/-- The steps of a circuit at the qubits from the qubit `3` on, as steps on the register without
its first three qubits. -/
def ringSteps (d : List (Fin N × ℕ)) : List (Fin N × ℕ) :=
  (d.filter fun s => 3 ≤ s.2).map fun s => (s.1, s.2 - 3)

/-- The steps of a circuit at the qubit `0`. -/
def benchSteps (d : List (Fin N × ℕ)) : List (Fin N × ℕ) :=
  d.filter fun s => s.2 = 0

/-- The matrix of a circuit on `L + 3` qubits over gates of at most three qubits, all of whose
steps are at the qubit `0` or at qubits from the qubit `3` on, is the tensor product of the
matrix of its steps at the qubit `0`, on the bench, and the matrix of its other steps, on the
ring. -/
theorem circuitMatrix_eq_benchTensor (G : Fin N → Gate) (h3 : ∀ i, (G i).1 ≤ 3) (L : ℕ)
    (d : List (Fin N × ℕ)) (hd : ∀ s ∈ d, s.2 = 0 ∨ 3 ≤ s.2) :
    circuitMatrix G (L + 3) d =
      benchTensor (circuitMatrix G 3 (benchSteps d)) (circuitMatrix G L (ringSteps d)) := by
  induction d with
  | nil => exact benchTensor_one_one.symm
  | cons s d ih =>
    have ih' := ih fun t ht => hd t (List.mem_cons_of_mem _ ht)
    obtain ⟨i, p⟩ := s
    change circuitMatrix G (L + 3) d * stepMatrix G (L + 3) (i, p) = _
    rcases hd (i, p) List.mem_cons_self with h | h
    · obtain rfl : p = 0 := h
      have e₁ : benchSteps ((i, 0) :: d) = (i, 0) :: benchSteps d := by
        simp [benchSteps]
      have e₂ : ringSteps ((i, 0) :: d) = ringSteps d := by
        simp [ringSteps]
      rw [e₁, e₂, ih', stepMatrix_zero_eq_benchTensor G L i (h3 i), benchTensor_mul, mul_one]
      rfl
    · obtain ⟨q, rfl⟩ : ∃ q, p = q + 3 := ⟨p - 3, by simp only at h; omega⟩
      have e₁ : benchSteps ((i, q + 3) :: d) = benchSteps d := by
        simp [benchSteps]
      have e₂ : ringSteps ((i, q + 3) :: d) = (i, q) :: ringSteps d := by
        simp [ringSteps]
      rw [e₁, e₂, ih', stepMatrix_add_three_eq_benchTensor, benchTensor_mul, mul_one]
      rfl

/-! ### The circuit of a copy -/

/-- The steps on the ring of a concatenation. -/
theorem ringSteps_append (d d' : List (Fin N × ℕ)) :
    ringSteps (d ++ d') = ringSteps d ++ ringSteps d' := by
  simp [ringSteps]

/-- A circuit all of whose steps are at the qubit `0` has no step on the ring. -/
theorem ringSteps_eq_nil {d : List (Fin N × ℕ)} (hd : ∀ s ∈ d, s.2 = 0) : ringSteps d = [] := by
  rw [ringSteps, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro s hs
  simp [hd s hs]

/-- The letters of a repeated word are letters of the word. -/
theorem mem_of_mem_rep {α : Type} {k : ℕ} {w : List α} {a : α} (h : a ∈ rep k w) : a ∈ w := by
  obtain ⟨l, hl, ha⟩ := List.mem_flatten.mp h
  rwa [(List.mem_replicate.mp hl).2] at ha

/-- The steps on the ring of the row of gates that contains the step `s`: the step `s`, once for
each occurrence of its gate in the row. -/
theorem ringSteps_map_ite (s : Fin N × ℕ) (l : List (Fin N)) :
    ringSteps (l.map fun i' => if i' = s.1 then (s.1, s.2 + 3) else (i', 0)) =
      List.replicate (l.count s.1) s := by
  induction l with
  | nil => rfl
  | cons i' l ih =>
    rw [List.map_cons, ← List.singleton_append, ringSteps_append, ih, List.count_cons]
    by_cases h : i' = s.1
    · subst h
      simp [ringSteps, List.replicate_succ]
    · simp [ringSteps, h]

/-- The circuit of a copy, for a circuit that begins with the step `s`. -/
theorem copyCircuit_cons (s : Fin N × ℕ) (c : List (Fin N × ℕ)) :
    copyCircuit (s :: c) =
      rep s.2 ((List.finRange N).map fun i' => (i', 0)) ++
        ((List.finRange N).map fun i' => if i' = s.1 then (s.1, s.2 + 3) else (i', 0)) ++
        rep s.2 ((List.finRange N).map fun i' => (i', 0)) ++ copyCircuit c := by
  simp [copyCircuit]

/-- The steps on the ring of the circuit of a copy are the steps of the circuit. -/
theorem ringSteps_copyCircuit (c : List (Fin N × ℕ)) : ringSteps (copyCircuit c) = c := by
  induction c with
  | nil => rfl
  | cons s c ih =>
    have h₀ : ringSteps (rep s.2 ((List.finRange N).map fun i' => ((i', 0) : Fin N × ℕ))) = [] :=
      ringSteps_eq_nil fun t ht => by
        obtain ⟨i', -, rfl⟩ := List.mem_map.mp (mem_of_mem_rep ht)
        rfl
    rw [copyCircuit_cons, ringSteps_append, ringSteps_append, ringSteps_append, h₀,
      ringSteps_map_ite, ih,
      List.count_eq_one_of_mem (List.nodup_finRange N) (List.mem_finRange s.1)]
    rfl

/-- Every step of the circuit of a copy is at the qubit `0` or at a qubit from the qubit `3`
on. -/
theorem eq_zero_or_three_le_of_mem_copyCircuit {c : List (Fin N × ℕ)} {t : Fin N × ℕ}
    (ht : t ∈ copyCircuit c) : t.2 = 0 ∨ 3 ≤ t.2 := by
  induction c with
  | nil => simp [copyCircuit] at ht
  | cons s c ih =>
    rw [copyCircuit_cons] at ht
    have h₀ : ∀ t ∈ rep s.2 ((List.finRange N).map fun i' => ((i', 0) : Fin N × ℕ)),
        t.2 = 0 := fun t ht => by
      obtain ⟨i', -, rfl⟩ := List.mem_map.mp (mem_of_mem_rep ht)
      rfl
    rcases List.mem_append.mp ht with ht | ht
    · rcases List.mem_append.mp ht with ht | ht
      · rcases List.mem_append.mp ht with ht | ht
        · exact Or.inl (h₀ t ht)
        · obtain ⟨i', -, rfl⟩ := List.mem_map.mp ht
          split_ifs
          · exact Or.inr (Nat.le_add_left 3 s.2)
          · exact Or.inl rfl
      · exact Or.inl (h₀ t ht)
    · exact ih ht

/-! ### Measuring the first qubit of the ring -/

/-- From the all-zero state, the tensor product of a unitary matrix on the bench and a matrix `B`
on the ring gives `1` at the first qubit of the ring with the probability with which `B` gives
`1` at its first qubit. -/
theorem measureProb_benchTensor {L : ℕ} (hL0 : 0 < L)
    {A : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ} (hA : A ∈ Matrix.unitaryGroup (Fin 3 → Bool) ℂ)
    (B : Matrix (Fin L → Bool) (Fin L → Bool) ℂ) :
    measureProb (benchTensor A B) (fun _ => false) {y | bitAt y 3 = true} =
      measureProb B (fun _ => false) {y | (List.ofFn y).take 1 = [true]} := by
  unfold measureProb
  have h₁ : ∀ y : Fin (L + 3) → Bool,
      Set.indicator {y : Fin (L + 3) → Bool | bitAt y 3 = true}
        (fun y => Complex.normSq (benchTensor A B y fun _ => false)) y =
      Complex.normSq (A (benchBits y) fun _ => false) *
        if ringBits y ⟨0, hL0⟩ = true then Complex.normSq (B (ringBits y) fun _ => false)
        else 0 := by
    intro y
    have hm : y ∈ {y : Fin (L + 3) → Bool | bitAt y 3 = true} ↔ ringBits y ⟨0, hL0⟩ = true := by
      change bitAt y 3 = true ↔ _
      rw [bitAt, dif_pos (by omega)]
      rfl
    rw [Set.indicator_apply, if_congr hm rfl rfl, benchTensor_apply, map_mul, mul_ite, mul_zero]
    rfl
  have h₂ : ∀ v : Fin L → Bool,
      Set.indicator {y : Fin L → Bool | (List.ofFn y).take 1 = [true]}
        (fun y => Complex.normSq (B y fun _ => false)) v =
      if v ⟨0, hL0⟩ = true then Complex.normSq (B v fun _ => false) else 0 := by
    intro v
    have hm : v ∈ {y : Fin L → Bool | (List.ofFn y).take 1 = [true]} ↔ v ⟨0, hL0⟩ = true := by
      change (List.ofFn v).take 1 = [true] ↔ _
      rw [take_one_ofFn hL0]
      simp
    rw [Set.indicator_apply, if_congr hm rfl rfl]
  rw [Finset.sum_congr rfl fun y _ => h₁ y, Finset.sum_congr rfl fun v _ => h₂ v,
    ← one_mul (∑ v : Fin L → Bool, _), ← sum_normSq_col hA fun _ => false, Finset.sum_mul_sum,
    ← Finset.sum_product', Finset.univ_product_univ]
  exact Fintype.sum_equiv (splitEquiv L) _ _ fun y => rfl

/-- The circuit of a copy gives `1` at the first qubit of the ring with the acceptance
probability of the circuit: the gates on the bench do not disturb the ring. -/
theorem measureProb_copyCircuit (G : Fin N → Gate) (h3 : ∀ i, (G i).1 ≤ 3) (L : ℕ) (hL0 : 0 < L)
    (c : List (Fin N × ℕ)) (hL : ∀ s ∈ c, s.2 + 3 ≤ L) :
    measureProb (circuitMatrix G (L + 3) (copyCircuit c)) (fun _ => false)
        {y | bitAt y 3 = true} = acc G c := by
  rw [circuitMatrix_eq_benchTensor G h3 L (copyCircuit c) fun s hs =>
      eq_zero_or_three_le_of_mem_copyCircuit hs, ringSteps_copyCircuit,
    measureProb_benchTensor hL0 (circuitMatrix_unitary G 3 _)]
  refine accAt_eq_acc G c (width_le G hL0 fun s hs => ?_)
  have h₁ := hL s hs
  have h₂ := h3 s.1
  omega

end Complexity.CircuitAcceptance
