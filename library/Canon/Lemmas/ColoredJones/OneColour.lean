import Canon.ColoredJones.StateSum
import Canon.Lemmas.ColoredJones.BraidingInverse
import Canon.Lemmas.ColoredJones.BraidingValues
import Canon.Lemmas.ColoredJones.Invariance
import Canon.Lemmas.ColoredJones.StateSumMultisum

/-!
# The quantum trace of a braid word whose strands carry one colour

When all strands of a braid word carry the colour `N`, the operator `ColoredJones.tau` of the
word has the entries of the matrix `ColoredJones.braidMatrix N m w`, and the quantum trace
`ColoredJones.quantumTraceB` of the word, the coloured Jones invariant of its closure with the
blackboard framing, is the quantum integer `[N]` times the polynomial `ColoredJones.normalized`
of the word with its first strand cut open, without the power of `T` that removes the framing.

## Main results

* `ColoredJones.tau_const_eq_braidMatrix`: the entries of the operator of a word of one colour.
* `ColoredJones.quantumTrace_const_eq_framed`: the quantum trace of a word of one colour is the
  framed polynomial `ColoredJones.framed`.
* `ColoredJones.quantumTrace_const_succ`: the quantum trace of a word of one colour is `[N]`
  times the polynomial of the word with its first strand cut open, without its writhe factor.
* `ColoredJones.quantumTrace_const_one_nil`: the unknot with the framing `0` gets `[N]`.
* `ColoredJones.quantumTrace_const_eq_unknot_mul_iff`: the quotient of the quantum trace of a
  word of one colour by its value on the unknot.
-/

open LaurentPolynomial

namespace ColoredJones

/-- A braid word does not change a colouring of the strands by one colour. -/
theorem colourAfter_const {α : Type*} {m : ℕ} (w : List (Fin (m - 1) × Bool)) (x : α) :
    colourAfter w (fun _ : Fin m => x) = fun _ => x := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [colourAfter, ih]
    rfl

/-- When all strands carry the colour `N`, the entry of the operator of a letter between label
tuples below `N` is the entry of the matrix of the letter built from the matrices of `B₊(N, N)`
and `B₋(N, N)`. -/
theorem letterEntry_const_eq_letterMatrix (N m : ℕ) (g : Fin (m - 1) × Bool)
    (a b : Fin m → Fin N) :
    letterEntry g (fun _ => N) (fun i => (a i : ℕ)) (fun i => (b i : ℕ)) =
      YangBaxter.letterMatrix (rPlus N) (rMinus N) m g b a := by
  have hiff : (∀ j : Fin m, j ≠ leftStrand g.1 → j ≠ rightStrand g.1 → (b j : ℕ) = (a j : ℕ)) ↔
      ∀ j : Fin m, j.val ≠ g.1.val → j.val ≠ g.1.val + 1 → b j = a j := by
    refine forall_congr' fun j => ?_
    have h1 : j ≠ leftStrand g.1 ↔ j.val ≠ g.1.val := by
      rw [Ne, Fin.ext_iff]
      rfl
    have h2 : j ≠ rightStrand g.1 ↔ j.val ≠ g.1.val + 1 := by
      rw [Ne, Fin.ext_iff]
      rfl
    rw [h1, h2, Fin.val_inj]
  rw [letterEntry, YangBaxter.letterMatrix]
  by_cases h : ∀ j : Fin m, j.val ≠ g.1.val → j.val ≠ g.1.val + 1 → b j = a j
  · rw [if_pos (hiff.2 h), if_pos h]
    rcases g with ⟨i, s⟩
    cases s <;> rfl
  · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]

/-- When all strands carry the colour `N`, the entry `τ(w)^b_a` of the operator of a braid word
between label tuples below `N` is the entry in row `b` and column `a` of the matrix
`ColoredJones.braidMatrix N m w`. -/
theorem tau_const_eq_braidMatrix (N m : ℕ) (w : List (Fin (m - 1) × Bool))
    (a b : Fin m → Fin N) :
    tau w (fun _ => N) (fun i => (a i : ℕ)) (fun i => (b i : ℕ)) = braidMatrix N m w b a := by
  have hinj : Function.Injective (fun (c : Fin m → Fin N) (i : Fin m) => (c i : ℕ)) := by
    intro c c' h
    funext i
    have h2 : (c i : ℕ) = (c' i : ℕ) := congrFun h i
    exact Fin.val_injective h2
  have hstates : states (fun _ : Fin m => N) = Finset.univ.map ⟨_, hinj⟩ := by
    ext c
    rw [mem_states_iff, Finset.mem_map]
    constructor
    · intro h
      exact ⟨fun i => ⟨c i, h i⟩, Finset.mem_univ _, rfl⟩
    · rintro ⟨c', _, rfl⟩ i
      exact (c' i).isLt
  induction w generalizing b with
  | nil =>
    rw [tau, braidMatrix, YangBaxter.wordMatrix, List.map_nil, List.prod_nil, Matrix.one_apply]
    by_cases h : b = a
    · subst h
      rw [if_pos rfl, if_pos rfl]
    · rw [if_neg h, if_neg (fun h' => h (hinj h').symm)]
  | cons g w ih =>
    rw [tau, colourAfter_const, hstates, Finset.sum_map, braidMatrix,
      YangBaxter.wordMatrix, List.map_cons, List.prod_cons, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_comm]
    congr 1
    · exact letterEntry_const_eq_letterMatrix N m g c b
    · exact ih c

/-- The quantum trace of a braid word all of whose strands carry the colour `N` is the framed
coloured Jones polynomial `ColoredJones.framed N m w`, for every colour and every number of
strands. -/
theorem quantumTrace_const_eq_framed (N m : ℕ) (w : List (Fin (m - 1) × Bool)) :
    quantumTraceB w (fun _ : Fin m => N) = framed N m w := by
  rw [quantumTraceB_eq_sum_tau _ _ (colourAfter_const w N), states,
    sum_piFinset_range_eq_sum_fin, framed]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [tau_const_eq_braidMatrix]
  congr 3
  simp [Finset.sum_sub_distrib, Finset.mul_sum]
  ring

/-- When all strands carry the colour `N ≥ 1`, the quantum trace of a braid word `w` on `m + 1`
strands is the quantum integer `[N]` times the polynomial `ColoredJones.normalized N (m + 1) w`
of the word with its first strand cut open, without the power `T ^ ((N² - 1) e)` that removes
the blackboard framing of the closed braid, `e` being the exponent sum of `w`. -/
theorem quantumTrace_const_succ (N m : ℕ) (hN : 1 ≤ N) (w : List (Fin (m + 1 - 1) × Bool)) :
    quantumTraceB w (fun _ : Fin (m + 1) => N) =
      QuantumGroup.qInt v N *
        (T (-(((N : ℤ) ^ 2 - 1) * wordExponent w)) * normalized N (m + 1) w) := by
  have h : quantumTraceB w (fun _ : Fin (m + 1) => N) =
      ∑ a : Fin (m + 1) → Fin N, braidMatrix N (m + 1) w a a *
        T (-(2 * ∑ i, ((N : ℤ) - 1 - 2 * ((a i : ℕ) : ℤ)))) := by
    rw [quantumTraceB_eq_sum_tau _ _ (colourAfter_const w N), states,
      sum_piFinset_range_eq_sum_fin]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [tau_const_eq_braidMatrix]
  rw [h, sum_braidMatrix_diag_eq_unnormalized N (m + 1) hN (Nat.succ_pos m) w, unnormalized_succ]
  ring

/-- The quantum trace of the empty word on one strand of colour `N`, the invariant of the
unknot with the framing `0`, is the quantum integer `[N]`. -/
theorem quantumTrace_const_one_nil (N : ℕ) :
    quantumTraceB (m := 1) [] (fun _ => N) = QuantumGroup.qInt v N := by
  rw [quantumTraceB_eq_sum_tau _ _ (colourAfter_const _ N), states,
    sum_piFinset_range_eq_sum_fin, ← sum_T_eq_qInt,
    ← Fin.sum_univ_eq_sum_range
      (fun a => (T (-(2 * ((N : ℤ) - 1 - 2 * (a : ℤ)))) : LaurentPolynomial ℤ))]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin N)) _ _ fun a => ?_
  simp [tau]

/-- The quantum integer `[N]` in `ℤ[T;T⁻¹]` at `v = T ^ 2` is not zero for `N ≥ 1`. -/
theorem qInt_v_natCast_ne_zero {N : ℕ} (hN : 1 ≤ N) : QuantumGroup.qInt v (N : ℤ) ≠ 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  exact_mod_cast qInt_v_succ_ne_zero n

/-- When all strands carry the colour `N ≥ 1`, the quantum trace of a braid word on `m + 1`
strands is the quantum trace of the unknot with the framing `0` times a Laurent polynomial `J`
exactly when `J` is the polynomial of the word with its first strand cut open, without its
writhe factor: the quotient of the invariant of the closed braid by its value on the unknot. -/
theorem quantumTrace_const_eq_unknot_mul_iff {N : ℕ} (hN : 1 ≤ N) {m : ℕ}
    (w : List (Fin (m + 1 - 1) × Bool)) (J : LaurentPolynomial ℤ) :
    quantumTraceB w (fun _ : Fin (m + 1) => N) = quantumTraceB (m := 1) [] (fun _ => N) * J ↔
      J = T (-(((N : ℤ) ^ 2 - 1) * wordExponent w)) * normalized N (m + 1) w := by
  rw [quantumTrace_const_one_nil, quantumTrace_const_succ N m hN w]
  constructor
  · intro h
    exact (mul_left_cancel₀ (qInt_v_natCast_ne_zero hN) h).symm
  · rintro rfl
    rfl

end ColoredJones
