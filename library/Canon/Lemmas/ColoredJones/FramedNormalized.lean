import Canon.ColoredJones.FramedNormalized
import Canon.Lemmas.ColoredJones.OneColour

/-!
# The coloured Jones polynomial of a closed braid with its framing, divided by the unknot

The polynomial `ColoredJones.framedNormalized N m w` is the exact quotient of the quantum trace
of the braid word `w`, all strands of colour `N`, by the quantum trace of the unknot with the
framing `0`.  This file proves that the division is exact, and expresses the quotient through
the polynomial `ColoredJones.normalized N m w`, from which the framing has been taken off, and
through the state sum of the word with its first strand cut open.

## Main results

* `ColoredJones.framedNormalized_eq_of_unknot_mul_eq`, `ColoredJones.framedNormalized_eq_of_mul_eq`:
  for a colour `N ≥ 1`, a Laurent polynomial whose product with the polynomial of the unknot is
  the polynomial of the closed braid is the quotient.
* `ColoredJones.framedNormalized_eq_T_mul_normalized`: the quotient is the normalised polynomial
  without its writhe factor, for every colour and every number of strands.
* `ColoredJones.unknot_mul_framedNormalized`, `ColoredJones.qInt_mul_framedNormalized`: the
  division is exact on at least one strand.
* `ColoredJones.framedNormalized_congr`, `ColoredJones.framedNormalized_append_comm`,
  `ColoredJones.framedNormalized_stabWord`: the quotient depends only on the braid, is invariant
  under conjugation, and a stabilisation multiplies it by the factor of one kink.
-/

open LaurentPolynomial

namespace ColoredJones

/-- For a colour `N ≥ 1`, a Laurent polynomial `P` for which the quantum trace of a word is the
quantum trace of the unknot with the framing `0` times `P` is the quotient
`ColoredJones.framedNormalized N m w`. -/
theorem framedNormalized_eq_of_unknot_mul_eq {N : ℕ} (hN : 1 ≤ N) {m : ℕ}
    {w : List (Fin (m - 1) × Bool)} {P : LaurentPolynomial ℤ}
    (hP : quantumTraceB w (fun _ => N) = quantumTraceB (m := 1) [] (fun _ => N) * P) :
    framedNormalized N m w = P := by
  have hq : quantumTraceB (m := 1) [] (fun _ => N) ≠ 0 := by
    rw [quantumTrace_const_one_nil]
    exact qInt_v_natCast_ne_zero hN
  rw [quantumTrace_const_eq_framed] at hq
  rw [quantumTrace_const_eq_framed, quantumTrace_const_eq_framed] at hP
  have h : ∃! Q : LaurentPolynomial ℤ, framed N 1 [] * Q = framed N m w :=
    ⟨P, hP.symm, fun Q hQ => mul_left_cancel₀ hq (hQ.trans hP)⟩
  unfold framedNormalized
  rw [dif_pos h]
  exact h.unique h.choose_spec.1 hP.symm

/-- For a colour `N ≥ 1`, a Laurent polynomial `P` whose product with the quantum integer `[N]`
is the framed coloured Jones polynomial of a word is the quotient
`ColoredJones.framedNormalized N m w`. -/
theorem framedNormalized_eq_of_mul_eq {N : ℕ} (hN : 1 ≤ N) {m : ℕ}
    {w : List (Fin (m - 1) × Bool)} {P : LaurentPolynomial ℤ}
    (hP : QuantumGroup.qInt v N * P = framed N m w) : framedNormalized N m w = P :=
  framedNormalized_eq_of_unknot_mul_eq hN
    (by rw [quantumTrace_const_one_nil, quantumTrace_const_eq_framed, hP])

/-- For the colour `0` and a word on at least one strand the quotient is `0`: the quantum traces
vanish and every Laurent polynomial is a quotient. -/
theorem framedNormalized_zero_succ (m : ℕ) (w : List (Fin (m + 1 - 1) × Bool)) :
    framedNormalized 0 (m + 1) w = 0 := by
  unfold framedNormalized
  rw [dif_neg]
  rintro ⟨P, -, hP⟩
  have h0 : quantumTraceB (m := 1) [] (fun _ => 0) = 0 := by
    rw [quantumTrace_const_one_nil]
    simp [QuantumGroup.qInt]
  have hw : quantumTraceB w (fun _ : Fin (m + 1) => 0) = 0 := by
    rw [quantumTrace_const_eq_framed, framed_eq_T_mul_unnormalized, unnormalized_zero, mul_zero]
  rw [quantumTrace_const_eq_framed] at h0 hw
  have h1 := hP 0 (by beta_reduce; rw [h0, hw, mul_zero])
  have h2 := hP 1 (by beta_reduce; rw [h0, hw, zero_mul])
  exact zero_ne_one (h1.trans h2.symm)

/-- On no strand the quantum trace `1` of the empty word is a multiple of the quantum trace of
the unknot for the colour `1` only: the quotient is `1` for the colour `1` and `0` for every
other colour. -/
theorem framedNormalized_no_strand (N : ℕ) (w : List (Fin (0 - 1) × Bool)) :
    framedNormalized N 0 w = if N = 1 then 1 else 0 := by
  have hu : quantumTraceB w (fun _ : Fin 0 => N) = 1 := by
    rw [quantumTrace_const_eq_framed, framed_eq_T_mul_unnormalized, unnormalized_zero_strands]
    have hw : w = [] := by
      cases w with
      | nil => rfl
      | cons x _ => exact x.1.elim0
    subst hw
    simp [wordExponent]
  split_ifs with hN
  · subst hN
    refine framedNormalized_eq_of_unknot_mul_eq le_rfl ?_
    rw [hu, quantumTrace_const_one_nil, Nat.cast_one, QuantumGroup.qInt_one, one_mul]
  · unfold framedNormalized
    rw [dif_neg]
    rintro ⟨P, hP, -⟩
    rw [← quantumTrace_const_eq_framed, ← quantumTrace_const_eq_framed, hu,
      quantumTrace_const_one_nil] at hP
    exact not_exists_qInt_mul_eq_one hN ⟨P, hP⟩

/-- **The quotient is the normalised polynomial without its writhe factor**: for every colour,
every number of strands and every word, `ColoredJones.framedNormalized N m w` is
`T ^ (-(N² - 1) e)` times `ColoredJones.normalized N m w`, where `e` is the exponent sum of the
word, the writhe of the closed braid. -/
theorem framedNormalized_eq_T_mul_normalized (N m : ℕ) (w : List (Fin (m - 1) × Bool)) :
    framedNormalized N m w = T (-(((N : ℤ) ^ 2 - 1) * wordExponent w)) * normalized N m w := by
  rcases m with _ | m
  · have hw : w = [] := by
      cases w with
      | nil => rfl
      | cons x _ => exact x.1.elim0
    subst hw
    rw [framedNormalized_no_strand, normalized_no_strand]
    simp [wordExponent]
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [framedNormalized_zero_succ, normalized_zero_succ, mul_zero]
    · exact framedNormalized_eq_of_unknot_mul_eq hN
        ((quantumTrace_const_eq_unknot_mul_iff hN w _).2 rfl)

/-- The normalised polynomial, from which the framing has been taken off, is the quotient
`ColoredJones.framedNormalized N m w` times the writhe factor `T ^ ((N² - 1) e)`. -/
theorem normalized_eq_T_mul_framedNormalized (N m : ℕ) (w : List (Fin (m - 1) × Bool)) :
    normalized N m w = T (((N : ℤ) ^ 2 - 1) * wordExponent w) * framedNormalized N m w := by
  rw [framedNormalized_eq_T_mul_normalized, ← mul_assoc, ← T_add, add_neg_cancel, T_zero,
    one_mul]

/-- **The division is exact**: on at least one strand the quantum integer `[N]` times the
quotient is the framed coloured Jones polynomial, for every colour. -/
theorem qInt_mul_framedNormalized (N : ℕ) {m : ℕ} (hm : m ≠ 0) (w : List (Fin (m - 1) × Bool)) :
    QuantumGroup.qInt v N * framedNormalized N m w = framed N m w := by
  rw [framedNormalized_eq_T_mul_normalized, framed_eq_T_mul_unnormalized,
    unnormalized_of_ne_zero N hm]
  ring

/-- **The division is exact**: on at least one strand the quantum trace of the unknot with the
framing `0` times the quotient is the quantum trace of the word, for every colour. -/
theorem unknot_mul_framedNormalized (N : ℕ) {m : ℕ} (hm : m ≠ 0)
    (w : List (Fin (m - 1) × Bool)) :
    quantumTraceB (m := 1) [] (fun _ => N) * framedNormalized N m w =
      quantumTraceB w (fun _ => N) := by
  rw [quantumTrace_const_one_nil, quantumTrace_const_eq_framed, qInt_mul_framedNormalized N hm]

/-- For a colour `N ≥ 1` and a word on at least one strand exactly one Laurent polynomial has
the quantum trace of the word as its product with the quantum trace of the unknot. -/
theorem existsUnique_unknot_mul_eq_quantumTrace {N : ℕ} (hN : 1 ≤ N) {m : ℕ} (hm : m ≠ 0)
    (w : List (Fin (m - 1) × Bool)) :
    ∃! P : LaurentPolynomial ℤ,
      quantumTraceB (m := 1) [] (fun _ => N) * P = quantumTraceB w (fun _ => N) := by
  refine ⟨framedNormalized N m w, unknot_mul_framedNormalized N hm w, fun P hP => ?_⟩
  exact (framedNormalized_eq_of_unknot_mul_eq hN hP.symm).symm

/-- The quotient `ColoredJones.framedNormalized` of a braid word depends only on the braid. -/
theorem framedNormalized_congr (N m : ℕ) {w w' : List (Fin (m - 1) × Bool)}
    (h : Braid.BraidGroup.mk m (FreeGroup.mk w) = Braid.BraidGroup.mk m (FreeGroup.mk w')) :
    framedNormalized N m w = framedNormalized N m w' := by
  rw [framedNormalized_eq_T_mul_normalized, framedNormalized_eq_T_mul_normalized,
    normalized_congr N m h, wordExponent_congr h]

/-- The quotient `ColoredJones.framedNormalized` is invariant under conjugation: the words
`w w'` and `w' w` have the same quotient. -/
theorem framedNormalized_append_comm (N m : ℕ) (w w' : List (Fin (m - 1) × Bool)) :
    framedNormalized N m (w ++ w') = framedNormalized N m (w' ++ w) := by
  have he : wordExponent (w ++ w') = wordExponent (w' ++ w) := by
    simp [wordExponent, add_comm]
  rw [framedNormalized_eq_T_mul_normalized, framedNormalized_eq_T_mul_normalized,
    normalized_append_comm, he]

/-- **A stabilisation changes the framing by one**: adding a strand and one crossing of the two
last strands, of sign `s`, to a braid word on `m + 1` strands multiplies the quotient
`ColoredJones.framedNormalized` by `T ^ (-(N² - 1))` for a positive and by `T ^ (N² - 1)` for a
negative crossing, the factor of one kink. -/
theorem framedNormalized_stabWord (N m : ℕ) (w : List (Fin (m + 1 - 1) × Bool)) (s : Bool) :
    framedNormalized N (m + 2) (stabWord w s) =
      T (-(((N : ℤ) ^ 2 - 1) * (bif s then 1 else -1))) * framedNormalized N (m + 1) w := by
  have he : wordExponent (stabWord w s) = wordExponent w + (bif s then 1 else -1) := by
    simp [wordExponent, stabWord, Function.comp_def]
  rw [framedNormalized_eq_T_mul_normalized, framedNormalized_eq_T_mul_normalized,
    normalized_stabWord, he, ← mul_assoc, ← T_add]
  congr 2
  ring

/-- **The quotient is the state sum of the word with its first strand cut open**: on at least
one strand, `ColoredJones.framedNormalized N m w` is the sum of the diagonal entries of the
operator of the word over the labellings whose first label is `0`, each with the entry of `K⁻¹`
on the closed strands. -/
theorem framedNormalized_eq_sum_open (N : ℕ) {m : ℕ} (hm : m ≠ 0)
    (w : List (Fin (m - 1) × Bool)) :
    framedNormalized N m w =
      ∑ a : Fin m → Fin N,
        if ∀ j : Fin m, j.val = 0 → (a j).val = 0 then
          braidMatrix N m w a a *
            T (-(2 * (((N : ℤ) - 1) * ((m : ℤ) - 1) - 2 * ∑ j, ((a j : ℕ) : ℤ))))
        else 0 := by
  rw [framedNormalized_eq_T_mul_normalized, normalized_eq_brokenTrace N hm, brokenTrace,
    ← mul_assoc, ← T_add, neg_add_cancel, T_zero, one_mul]

end ColoredJones
