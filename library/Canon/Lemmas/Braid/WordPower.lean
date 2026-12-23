/-
The maps of the plane, the strands and the Artin automorphism of a power of a braid word.
-/
import Canon.Lemmas.Braid.ClosedBraidGluing
import Canon.Lemmas.Braid.ArtinWord

/-!
# Powers of a braid word

Running `N` times around the closed braid of a word `w` is running once through the geometric
braid of the word `w` repeated `N` times, `(List.replicate N w).flatten`.  This file computes
the maps of the plane that follow the strands (`Braid.Straighten.wordMap`), the strands and the
Artin automorphism of such a power in terms of those of `w`.

* `Braid.Straighten.wordMap_append`: the map of a concatenation.
* `Braid.Straighten.wordMap_flatten_replicate`: at the depth `i * length w + τ`, with
  `0 ≤ τ ≤ length w` and `i < N`, the map of the `N`-th power is the map of `w` at the depth `τ`
  after `i` applications of the map of the whole word.
* `Braid.strand_flatten_replicate`: the strands of a power.
* `Braid.artinWordEquiv_flatten_replicate`: the Artin automorphism of a power.
-/

namespace Braid

variable {n : ℕ}

namespace Straighten

/-- The map of a concatenation: the map of the first word, followed by the map of the second
word at the depth below the first. -/
theorem wordMap_append (w w' : List (Fin (n - 1) × Bool)) (s : ℝ) (p : ℂ) :
    wordMap (w ++ w') s p = wordMap w' (s - w.length) (wordMap w s p) := by
  induction w generalizing s p with
  | nil => simp [wordMap]
  | cons a w ih =>
    change wordMap (w ++ w') (s - 1) (letterMap a s p) =
      wordMap w' (s - ((a :: w).length : ℕ)) (wordMap w (s - 1) (letterMap a s p))
    have h : s - 1 - (w.length : ℝ) = s - ((a :: w).length : ℕ) := by
      rw [List.length_cons]
      push_cast
      ring
    rw [ih, h]

/-- The map of the whole word `w`, iterated, carries the point `k` to its image under the
power of the permutation of the strands. -/
theorem iterate_wordMap_length_natCast (w : List (Fin (n - 1) × Bool)) (i : ℕ) (k : Fin n) :
    (wordMap w w.length)^[i] (k.val : ℂ) = (((strandPerm w ^ i) k).val : ℂ) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, wordMap_natCast, strand_length, pow_succ',
      Equiv.Perm.mul_apply]

/-- The map of the `N`-th power of a word at the depth `i * length w + τ`, for `i < N` and
`0 ≤ τ ≤ length w`: the map of the whole word applied `i` times, then the map of the word at
the depth `τ`. -/
theorem wordMap_flatten_replicate (w : List (Fin (n - 1) × Bool)) {N i : ℕ} (hi : i < N)
    {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ w.length) (p : ℂ) :
    wordMap (List.replicate N w).flatten (i * w.length + τ) p =
      wordMap w τ ((wordMap w w.length)^[i] p) := by
  induction N generalizing i p with
  | zero => omega
  | succ N ih =>
    rw [List.replicate_succ, List.flatten_cons, wordMap_append]
    cases i with
    | zero =>
      have h2 : ((0 : ℕ) : ℝ) * w.length + τ - w.length ≤ 0 := by
        push_cast
        linarith
      rw [wordMap_of_nonpos _ h2]
      simp
    | succ i =>
      have h2 : (w.length : ℝ) ≤ ((i + 1 : ℕ) : ℝ) * w.length + τ := by
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) w.length]
      have h3 : ((i + 1 : ℕ) : ℝ) * w.length + τ - w.length = i * w.length + τ := by
        push_cast
        ring
      rw [wordMap_of_length_le w h2, h3, ih (by omega), Function.iterate_succ_apply]

/-- After its last letter the map of the `N`-th power of a word is the `N`-th iterate of the
map of the whole word. -/
theorem wordMap_flatten_replicate_length (w : List (Fin (n - 1) × Bool)) (N : ℕ) (p : ℂ) :
    wordMap (List.replicate N w).flatten (N * w.length) p = (wordMap w w.length)^[N] p := by
  cases N with
  | zero => simp [wordMap]
  | succ N =>
    have h := wordMap_flatten_replicate w (Nat.lt_succ_self N) (Nat.cast_nonneg w.length)
      le_rfl p
    have h2 : ((N + 1 : ℕ) : ℝ) * w.length = N * w.length + w.length := by
      push_cast
      ring
    rw [h2, h, Function.iterate_succ_apply']

end Straighten

open Straighten in
/-- The strands of the `N`-th power of a word at the depth `i * length w + τ`, for `i < N` and
`0 ≤ τ ≤ length w`: the strand of the word that starts where `i` runs through the word lead. -/
theorem strand_flatten_replicate (w : List (Fin (n - 1) × Bool)) {N i : ℕ} (hi : i < N)
    {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ w.length) (k : Fin n) :
    strand (List.replicate N w).flatten k (i * w.length + τ) =
      strand w ((strandPerm w ^ i) k) τ := by
  rw [← wordMap_natCast, wordMap_flatten_replicate w hi h0 h1, iterate_wordMap_length_natCast,
    wordMap_natCast]

/-- The Artin automorphism of a concatenation: the first word acts first. -/
theorem artinWordEquiv_append (w w' : List (Fin (n - 1) × Bool)) (g : FreeGroup (Fin n)) :
    artinWordEquiv (w ++ w') g = artinWordEquiv w' (artinWordEquiv w g) := by
  induction w generalizing g with
  | nil => rfl
  | cons a w ih =>
    rw [List.cons_append, artinWordEquiv_cons, ih, artinWordEquiv_cons]

/-- The Artin automorphism of the `N`-th power of a word is the `N`-th iterate of the
automorphism of the word. -/
theorem artinWordEquiv_flatten_replicate (w : List (Fin (n - 1) × Bool)) (N : ℕ)
    (g : FreeGroup (Fin n)) :
    artinWordEquiv (List.replicate N w).flatten g = (artinWordEquiv w)^[N] g := by
  induction N generalizing g with
  | zero => rfl
  | succ N ih =>
    rw [List.replicate_succ, List.flatten_cons, artinWordEquiv_append, ih,
      Function.iterate_succ_apply]

/-- The length of the `N`-th power of a word. -/
theorem length_flatten_replicate (w : List (Fin (n - 1) × Bool)) (N : ℕ) :
    (List.replicate N w).flatten.length = N * w.length := by
  simp

end Braid
