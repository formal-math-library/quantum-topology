import Canon.Lemmas.Complexity.CircuitAcceptance.Defs

/-!
# Circuit acceptance: programs, work qubits and the majority polynomial

Elementary facts about the definitions of `Canon/Lemmas/Complexity/CircuitAcceptance/Defs.lean`:

* a circuit is determined by its program (`progCode_injective`), whose length is `N + 2` times
  the number of its symbols (`length_progCode`) and exceeds the places of all its steps
  (`add_three_le_length_progCode`);
* the list `coordList L` of the work qubits has no repetition, contains every work qubit and
  has length `5 L + 21`;
* the majority of five independent trials succeeds with probability at least `3/4` when each
  trial succeeds with probability at least `2/3`, and at most `1/4` when each succeeds with
  probability at most `1/3` (`maj5_ge`, `maj5_le`).
-/

namespace Complexity.CircuitAcceptance

variable {N : ℕ}

/-! ### Programs -/

/-- The flags of a symbol are `N + 2` in number. -/
theorem length_onehot (σ : Sym N) : (onehot σ).length = N + 2 := by
  cases σ <;> simp [onehot]

/-- A symbol is determined by its flags. -/
theorem onehot_injective : Function.Injective (onehot : Sym N → List Bool) := by
  intro σ τ h
  cases σ with
  | rot => cases τ <;> simp_all [onehot]
  | unrot => cases τ <;> simp_all [onehot]
  | gate i =>
    cases τ with
    | rot => simp_all [onehot]
    | unrot => simp_all [onehot]
    | gate j =>
      simp only [onehot, List.cons.injEq, true_and] at h
      have h' := (List.map_inj_left.mp h) i (List.mem_finRange i)
      simp only [decide_eq_decide, true_iff] at h'
      rw [h']

/-- The flags of a list of symbols determine the list. -/
theorem flatMap_onehot_injective :
    Function.Injective fun l : List (Sym N) => l.flatMap onehot := by
  intro l
  induction l with
  | nil =>
    intro l' h
    cases l' with
    | nil => rfl
    | cons τ l' =>
      have := congrArg List.length h
      simp only [List.flatMap_nil, List.length_nil, List.flatMap_cons, List.length_append,
        length_onehot] at this
      omega
  | cons σ l ih =>
    intro l' h
    cases l' with
    | nil =>
      have := congrArg List.length h
      simp only [List.flatMap_nil, List.length_nil, List.flatMap_cons, List.length_append,
        length_onehot] at this
      omega
    | cons τ l' =>
      simp only [List.flatMap_cons] at h
      obtain ⟨h₁, h₂⟩ := List.append_inj h (by rw [length_onehot, length_onehot])
      rw [onehot_injective h₁, ih h₂]

/-- Two words that begin with runs of a letter `x`, followed by letters other than `x`, are equal
only if the runs, the letters after them and the rests agree. -/
theorem replicate_append_cons_inj {α : Type} {x y y' : α} (hy : y ≠ x) (hy' : y' ≠ x) :
    ∀ {a a' : ℕ} {l l' : List α},
      List.replicate a x ++ y :: l = List.replicate a' x ++ y' :: l' → a = a' ∧ y = y' ∧ l = l'
  | 0, 0, _, _, h => by simpa using h
  | 0, a' + 1, _, _, h => by
    simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append,
      List.cons.injEq] at h
    exact absurd h.1 hy
  | a + 1, 0, _, _, h => by
    simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append,
      List.cons.injEq] at h
    exact absurd h.1.symm hy'
  | a + 1, a' + 1, _, _, h => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨h₁, h₂, h₃⟩ := replicate_append_cons_inj hy hy' h
    exact ⟨by rw [h₁], h₂, h₃⟩

/-- The symbols of a circuit that begins with the step `s`. -/
theorem stream_cons (s : Fin N × ℕ) (c : List (Fin N × ℕ)) :
    stream (s :: c) =
      List.replicate s.2 .rot ++ .gate s.1 :: (List.replicate s.2 .unrot ++ stream c) := by
  simp [stream]

/-- A circuit is determined by its symbols. -/
theorem stream_injective : Function.Injective (stream : List (Fin N × ℕ) → List (Sym N)) := by
  intro c
  induction c with
  | nil =>
    intro c' h
    cases c' with
    | nil => rfl
    | cons s' c' =>
      have := congrArg List.length h
      simp [stream] at this
  | cons s c ih =>
    intro c' h
    cases c' with
    | nil =>
      have := congrArg List.length h
      simp [stream] at this
    | cons s' c' =>
      rw [stream_cons, stream_cons] at h
      obtain ⟨h₁, h₂, h₃⟩ := replicate_append_cons_inj (by simp) (by simp) h
      rw [h₁] at h₃
      have h₄ : s = s' := Prod.ext (by simpa using h₂) h₁
      rw [h₄, ih (List.append_cancel_left h₃)]

/-- A circuit is determined by its program. -/
theorem progCode_injective : Function.Injective (progCode : List (Fin N × ℕ) → List Bool) :=
  fun _ _ h => stream_injective (flatMap_onehot_injective (List.reverse_injective h))

/-- The flags of a list of symbols are `N + 2` times as many as the symbols. -/
theorem length_flatMap_onehot (l : List (Sym N)) :
    (l.flatMap onehot).length = (N + 2) * l.length := by
  induction l with
  | nil => simp
  | cons σ l ih => rw [List.flatMap_cons, List.length_append, length_onehot, ih,
      List.length_cons, Nat.mul_succ, Nat.add_comm]

/-- The length of the program of a circuit is `N + 2` times the number of its symbols. -/
theorem length_progCode (c : List (Fin N × ℕ)) :
    (progCode c).length = (N + 2) * (stream c).length := by
  rw [progCode, List.length_reverse, length_flatMap_onehot]

/-- A step at the place `p` contributes `2 p + 1` symbols. -/
theorem two_mul_add_one_le_length_stream (c : List (Fin N × ℕ)) :
    ∀ s ∈ c, 2 * s.2 + 1 ≤ (stream c).length := by
  induction c with
  | nil => simp
  | cons s' c ih =>
    intro s hs
    rw [stream_cons]
    simp only [List.length_append, List.length_cons, List.length_replicate]
    rcases List.mem_cons.mp hs with rfl | hs
    · omega
    · have := ih s hs
      omega

/-- The gates of a circuit fit into a ring one qubit longer than its program: a step at the
place `p` has `p + 3 ≤ n + 1`, where `n` is the length of the program. -/
theorem add_three_le_length_progCode (c : List (Fin N × ℕ)) :
    ∀ s ∈ c, s.2 + 3 ≤ (progCode c).length + 1 := by
  intro s hs
  have h₁ := two_mul_add_one_le_length_stream c s hs
  have h₂ : 2 * (stream c).length ≤ (N + 2) * (stream c).length :=
    Nat.mul_le_mul_right _ (by omega)
  rw [length_progCode]
  omega

/-! ### The list of the work qubits -/

/-- The list of the work qubits has length `5 L + 21`. -/
theorem length_coordList (L : ℕ) : (coordList L).length = 5 * L + 21 := by
  have h : (coordList L).length = 6 + (15 + L * 5) := by
    simp [coordList, List.length_flatMap]
  omega

/-- The qubit `q` of the register of the copy `j`, for `q` in range. -/
theorem rcoord_val (L : ℕ) (j : Fin 5) (q : Fin (L + 3)) : rcoord L j q.val = .inr (j, q) := by
  simp [rcoord, Fin.ofNat, Nat.mod_eq_of_lt q.isLt]

/-- Every work qubit is in the list of the work qubits. -/
theorem mem_coordList (L : ℕ) (e : Coord L) : e ∈ coordList L := by
  rcases e with i | ⟨j, q⟩
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨i, by simp, rfl⟩))
  · by_cases hq : q.val < 3
    · refine List.mem_append_left _ (List.mem_append_right _ ?_)
      exact List.mem_flatMap.mpr ⟨j, by simp, List.mem_map.mpr
        ⟨q.val, List.mem_range.mpr hq, rcoord_val L j q⟩⟩
    · refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨q.val - 3, ?_, ?_⟩)
      · exact List.mem_range.mpr (by have := q.isLt; omega)
      · refine List.mem_map.mpr ⟨j, by simp, ?_⟩
        rw [show q.val - 3 + 3 = q.val by omega]
        exact rcoord_val L j q

/-- No work qubit occurs twice in the list of the work qubits. -/
theorem coordList_nodup (L : ℕ) : (coordList L).Nodup := by
  have h₁ : (coordList L).toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun e => List.mem_toFinset.mpr (mem_coordList L e)
  have h₂ : (coordList L).dedup.length = (coordList L).length := by
    rw [← List.card_toFinset, h₁, Finset.card_univ, length_coordList]
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod]
    omega
  have h₃ : (coordList L).dedup = coordList L :=
    (List.dedup_sublist _).eq_of_length h₂
  rw [← h₃]
  exact List.nodup_dedup _

/-! ### The majority of five trials -/

/-- If each of five independent trials succeeds with probability at least `2/3`, at least three
of them succeed with probability at least `3/4`. -/
theorem maj5_ge {p : ℝ} (h : 1 - 1 / 3 ≤ p) (h1 : p ≤ 1) : 1 - 1 / 4 ≤ maj5 p := by
  unfold maj5
  have h2 : 0 ≤ p - 2 / 3 := by linarith
  have h3 : 0 ≤ 1 - p := by linarith
  nlinarith [mul_nonneg h2 h3, mul_nonneg (mul_nonneg h2 h3) h2, mul_nonneg (mul_nonneg h2 h3) h3,
    mul_nonneg (mul_nonneg h2 h2) (mul_nonneg h2 h2), mul_nonneg (mul_nonneg h2 h2) h2,
    mul_nonneg (mul_nonneg (mul_nonneg h2 h2) h2) h3, mul_nonneg h2 h2,
    mul_nonneg (mul_nonneg (mul_nonneg h2 h3) h2) h3]

/-- If each of five independent trials succeeds with probability at most `1/3`, at least three of
them succeed with probability at most `1/4`. -/
theorem maj5_le {p : ℝ} (h0 : 0 ≤ p) (h : p ≤ 1 / 3) : maj5 p ≤ 1 / 4 := by
  unfold maj5
  have h2 : 0 ≤ 1 / 3 - p := by linarith
  nlinarith [mul_nonneg h0 h2, mul_nonneg (mul_nonneg h0 h2) h0, mul_nonneg (mul_nonneg h0 h2) h2,
    mul_nonneg (mul_nonneg h0 h0) (mul_nonneg h0 h0), mul_nonneg (mul_nonneg h0 h0) h0,
    mul_nonneg (mul_nonneg (mul_nonneg h0 h0) h0) h2, mul_nonneg h0 h0,
    mul_nonneg (mul_nonneg (mul_nonneg h0 h2) h0) h2]

end Complexity.CircuitAcceptance
