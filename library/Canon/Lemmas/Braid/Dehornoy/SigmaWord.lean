import Canon.Lemmas.Braid.Dehornoy.PropertyA

/-!
# Braids of words, letter by letter

The braid of a word as the product of its letters; the braid of the empty word, of a one-letter
word, of a word with a given first letter and of a word that repeats one letter; and the form of
Property A used against wrong definitions of `σ`-positivity: a braid is not
represented both by a `σ_i`-positive word and by the formal inverse of a `σ_j`-positive word.

Words are lists of letters; the letter `(j, true)` is the generator `σ j` and the letter
`(j, false)` is its inverse. The positivity conditions are written out on the words, so that
the lemmas do not depend on a packaging of `σ`-positive words.
-/

namespace Braid

namespace BraidGroup

variable {n : ℕ}

/-- The braid of a word is the product of its letters, where the letter `(j, true)` is the
generator `σ j` and the letter `(j, false)` is its inverse. -/
theorem mk_mk_eq_prod (w : List (Fin (n - 1) × Bool)) :
    mk n (FreeGroup.mk w) = (w.map fun p => cond p.2 (σ p.1) (σ p.1)⁻¹).prod := by
  rw [mk_eq_lift, FreeGroup.lift_mk]

/-- The empty word represents the trivial braid. -/
theorem mk_mk_nil : mk n (FreeGroup.mk ([] : List (Fin (n - 1) × Bool))) = 1 :=
  _root_.map_one _

/-- The one-letter word `σ_i` represents the generator `σ i`. -/
theorem mk_mk_singleton_true (i : Fin (n - 1)) : mk n (FreeGroup.mk [(i, true)]) = σ i :=
  rfl

/-- The one-letter word `σ_i⁻¹` represents the inverse of the generator `σ i`. -/
theorem mk_mk_singleton_false (i : Fin (n - 1)) :
    mk n (FreeGroup.mk [(i, false)]) = (σ i)⁻¹ := by
  have h : (FreeGroup.mk [(i, false)] : FreeGroup (Fin (n - 1))) = (FreeGroup.of i)⁻¹ := rfl
  rw [h, _root_.map_inv]
  rfl

/-- The braid of a word that begins with the letter `σ_i`. -/
theorem mk_mk_cons_true (i : Fin (n - 1)) (w : List (Fin (n - 1) × Bool)) :
    mk n (FreeGroup.mk ((i, true) :: w)) = σ i * mk n (FreeGroup.mk w) := by
  rw [← List.singleton_append, mk_mk_append, mk_mk_singleton_true]

/-- The braid of a word that begins with the letter `σ_i⁻¹`. -/
theorem mk_mk_cons_false (i : Fin (n - 1)) (w : List (Fin (n - 1) × Bool)) :
    mk n (FreeGroup.mk ((i, false) :: w)) = (σ i)⁻¹ * mk n (FreeGroup.mk w) := by
  rw [← List.singleton_append, mk_mk_append, mk_mk_singleton_false]

/-- The braid of the word `σ_i σ_i ⋯ σ_i` with `k` letters is the power `σ i ^ k`. -/
theorem mk_mk_replicate_true (i : Fin (n - 1)) (k : ℕ) :
    mk n (FreeGroup.mk (List.replicate k (i, true))) = σ i ^ k := by
  induction k with
  | zero => rw [List.replicate_zero, mk_mk_nil, pow_zero]
  | succ k ih => rw [List.replicate_succ, mk_mk_cons_true, ih, pow_succ']

/-- The braid of the word `σ_i⁻¹ σ_i⁻¹ ⋯ σ_i⁻¹` with `k` letters is the inverse of the power
`σ i ^ k`. -/
theorem mk_mk_replicate_false (i : Fin (n - 1)) (k : ℕ) :
    mk n (FreeGroup.mk (List.replicate k (i, false))) = (σ i ^ k)⁻¹ := by
  induction k with
  | zero => rw [List.replicate_zero, mk_mk_nil, pow_zero, inv_one]
  | succ k ih => rw [List.replicate_succ, mk_mk_cons_false, ih, pow_succ, mul_inv_rev]

/-- A braid is not represented both by a `σ_i`-positive word and by the formal inverse of a
`σ_j`-positive word. -/
theorem mk_mk_ne_mk_mk_inv {i j : Fin (n - 1)} {u v : List (Fin (n - 1) × Bool)}
    (hu : (i, true) ∈ u) (hu' : (i, false) ∉ u) (hu'' : ∀ p ∈ u, i ≤ p.1)
    (hv : (j, true) ∈ v) (hv' : (j, false) ∉ v) (hv'' : ∀ p ∈ v, j ≤ p.1) :
    mk n (FreeGroup.mk u) ≠ (mk n (FreeGroup.mk v))⁻¹ := by
  intro h
  exact mk_mk_mul_mk_mk_ne_one hu hu' hu'' hv hv' hv'' (by rw [h, inv_mul_cancel])

end BraidGroup

end Braid
