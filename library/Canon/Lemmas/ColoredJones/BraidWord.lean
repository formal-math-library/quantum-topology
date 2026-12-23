import Canon.Lemmas.ColoredJones.ColouredBraidRep
import Canon.Lemmas.ColoredJones.StateSumMultisum

/-!
# Words of a braid and the entries of their operators

The operator `ColoredJones.tau` of a coloured braid word depends only on the braid of the word.
This file restates that fact for the set of all words of one braid, and computes the operator of
a word of one letter, for the tests of the operator of a braid.

## Main results

* `ColoredJones.exists_word_of_braid`: every braid is the braid of a word.
* `ColoredJones.existsUnique_tau_of_braid`, `ColoredJones.existsUnique_tau_of_braid_fin`: the
  entries of the words of one braid have one common value.
* `ColoredJones.tau_letter`: the operator of a word of one letter is the operator of the letter.

Everything here is a helper for proofs and tests; no notion of the library is defined in this
file.
-/

open LaurentPolynomial

namespace ColoredJones

variable {m : ℕ}

/-- Every braid is the braid of a word in the generators and their inverses. -/
theorem exists_word_of_braid (β : Braid.BraidGroup m) :
    ∃ w : List (Fin (m - 1) × Bool), Braid.BraidGroup.mk m (FreeGroup.mk w) = β := by
  obtain ⟨x, rfl⟩ := Braid.BraidGroup.mk_surjective m β
  obtain ⟨w, rfl⟩ := Quot.exists_rep x
  exact ⟨w, rfl⟩

/-- The entries `τ(w)^b_a` of the words `w` of one braid `β` have one common value, for label
tuples `a` below the colours `n` and `b` below the colours at the end of the braid. -/
theorem existsUnique_tau_of_braid (β : Braid.BraidGroup m) (n a b : Fin m → ℕ)
    (ha : a ∈ states n) (hb : b ∈ states (n ∘ ⇑(Braid.BraidGroup.toPerm m β)⁻¹)) :
    ∃! x : ℤ[T;T⁻¹], ∀ w : List (Fin (m - 1) × Bool),
      Braid.BraidGroup.mk m (FreeGroup.mk w) = β → tau w n a b = x := by
  obtain ⟨w₀, hw₀⟩ := exists_word_of_braid β
  refine ⟨tau w₀ n a b, fun w hw => ?_, fun y hy => (hy w₀ hw₀).symm⟩
  refine tau_congr (hw.trans hw₀.symm) n a b ha ?_
  rw [colourAfter_eq_comp_toPerm, hw]
  exact hb

/-- The entries `τ(w)^b_a` of the words `w` of one braid `β` have one common value, for labels
`a` of basis vectors of the source and `b` of basis vectors of the target of the operator of
`β`. -/
theorem existsUnique_tau_of_braid_fin (β : Braid.BraidGroup m) (n : Fin m → ℕ)
    (a : ∀ j, Fin (n j)) (b : ∀ j, Fin (n ((Braid.BraidGroup.toPerm m β)⁻¹ j))) :
    ∃! x : ℤ[T;T⁻¹], ∀ w : List (Fin (m - 1) × Bool),
      Braid.BraidGroup.mk m (FreeGroup.mk w) = β →
        tau w n (fun j => (a j : ℕ)) (fun j => (b j : ℕ)) = x :=
  existsUnique_tau_of_braid β n _ _ (mem_states_iff.2 fun j => (a j).isLt)
    (mem_states_iff.2 fun j => (b j).isLt)

/-- A generator is the braid of the word of its letter. -/
theorem σ_eq_mk_letter (i : Fin (m - 1)) :
    Braid.BraidGroup.σ i = Braid.BraidGroup.mk m (FreeGroup.mk [(i, true)]) :=
  (Braid.BraidGroup.mk_of i).symm

/-- The inverse of a generator is the braid of the word of its inverse letter. -/
theorem σ_inv_eq_mk_letter (i : Fin (m - 1)) :
    (Braid.BraidGroup.σ i)⁻¹ = Braid.BraidGroup.mk m (FreeGroup.mk [(i, false)]) := by
  rw [σ_eq_mk_letter, ← map_inv, FreeGroup.inv_mk]
  rfl

/-- A product of two generators is the braid of the word of their letters. -/
theorem σ_mul_σ_eq_mk (i j : Fin (m - 1)) :
    Braid.BraidGroup.σ i * Braid.BraidGroup.σ j =
      Braid.BraidGroup.mk m (FreeGroup.mk [(i, true), (j, true)]) := by
  rw [σ_eq_mk_letter, σ_eq_mk_letter, ← map_mul, FreeGroup.mul_mk]
  rfl

/-- The operator of a word of one letter is the operator of the letter. -/
theorem tau_letter (g : Fin (m - 1) × Bool) (n a b : Fin m → ℕ) (ha : a ∈ states n) :
    tau [g] n a b = letterEntry g n a b := by
  rw [tau, colourAfter, Finset.sum_eq_single a]
  · rw [tau, if_pos rfl, one_mul]
  · intro c _ hc
    rw [tau, if_neg (Ne.symm hc), zero_mul]
  · intro h
    exact absurd ha h

/-- From a label tuple that is not below the colours, the entries of the operator of a word of
one letter are zero. -/
theorem tau_letter_eq_zero (g : Fin (m - 1) × Bool) (n a b : Fin m → ℕ) (ha : a ∉ states n) :
    tau [g] n a b = 0 := by
  rw [tau, colourAfter]
  refine Finset.sum_eq_zero fun c hc => ?_
  have hne : a ≠ c := fun h => ha (h ▸ hc)
  rw [tau, if_neg hne, zero_mul]

/-- A letter does not change the label of a strand that it does not cross. -/
theorem letterEntry_eq_zero_of_ne (g : Fin (m - 1) × Bool) (n a b : Fin m → ℕ) (j : Fin m)
    (hl : j ≠ leftStrand g.1) (hr : j ≠ rightStrand g.1) (h : b j ≠ a j) :
    letterEntry g n a b = 0 := by
  rw [letterEntry, if_neg fun h' => h (h' j hl hr)]

/-- The entries of the operator of a letter on two strands. -/
theorem letterEntry_two (s : Bool) (n a b : Fin 2 → ℕ) :
    letterEntry (m := 2) (0, s) n a b =
      (if s then crossingPlus else crossingMinus) (n 0) (n 1) (a 0) (a 1) (b 0) (b 1) := by
  have h : ∀ j : Fin 2, j ≠ leftStrand (m := 2) 0 → j ≠ rightStrand (m := 2) 0 → b j = a j := by
    intro j h0 h1
    fin_cases j
    · exact absurd rfl h0
    · exact absurd rfl h1
  rw [letterEntry, if_pos h]
  rfl

end ColoredJones
