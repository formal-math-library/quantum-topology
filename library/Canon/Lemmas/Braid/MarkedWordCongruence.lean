/-
Alternating sums over marked braid words of products of letters that agree modulo a scalar.
-/
import Canon.Lemmas.Braid.MarkedWordSum
import Mathlib.Algebra.Algebra.Basic

/-!
# Alternating sums of products of letters that agree modulo a scalar

Let a function of braid words with values in an algebra be built letter by letter, a letter
`(i, b)` multiplying on the right by a factor `L i b`.  If the factors lie in a subring `S` and
the two factors `L i true`, `L i false` of every generator differ by `c` times an element of `S`,
then the alternating sum of the function over the resolutions of a marked word with `k` marks is
`c ^ k` times an element of `S`: every mark contributes the difference of the two factors of its
letter.

* `Braid.MarkedWord.exists_altSumOn_eq_pow_smul`: the sum over the marks of a word without
  repeated marks.
* `Braid.MarkedWord.IsMarked.exists_altSum_eq_pow_smul`: the sum over all resolutions of a marked
  word.
-/

namespace Braid

namespace MarkedWord

variable {n k : ℕ}

/-- The alternating sum over the marks of a word of a function of braid words that is built
letter by letter, a letter `(i, b)` multiplying on the right by `L i b`: if the factors lie in a
subring `S` and the two factors of every generator differ by `c` times an element of `S`, then
the alternating sum is `c ^ m` times an element of `S`, where `m` is the number of marks. -/
theorem exists_altSumOn_eq_pow_smul {R B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (S : Subring B) (c : R) (L : Fin (n - 1) → Bool → B) (hL : ∀ i b, L i b ∈ S)
    (hD : ∀ i, ∃ Q ∈ S, L i true - L i false = c • Q)
    (F : List (Fin (n - 1) × Bool) → B) (hF0 : F [] ∈ S)
    (hF : ∀ i b u, F ((i, b) :: u) = F u * L i b) (w : MarkedWord n k)
    (hw : (marks w).Nodup) :
    ∃ Y ∈ S, altSumOn (marks w).toFinset F w = c ^ (marks w).length • Y := by
  induction w with
  | nil =>
    refine ⟨F [], hF0, ?_⟩
    rw [marks_nil, List.toFinset_nil, altSumOn_empty, List.length_nil, pow_zero, one_smul]
    rfl
  | cons l w ih =>
    rcases l with ⟨i, b | j⟩
    · rw [marks_cons_inl] at hw ⊢
      obtain ⟨Y, hY, h⟩ := ih hw
      refine ⟨Y * L i b, S.mul_mem hY (hL i b), ?_⟩
      rw [altSumOn_cons_inl]
      have h1 : (fun u => F ((i, b) :: u)) = fun u => AddMonoidHom.mulRight (L i b) (F u) := by
        funext u
        exact hF i b u
      rw [h1, altSumOn_map, h, AddMonoidHom.mulRight_apply, smul_mul_assoc]
    · rw [marks_cons_inr] at hw ⊢
      rw [List.nodup_cons] at hw
      obtain ⟨Y, hY, h⟩ := ih hw.2
      obtain ⟨Q, hQ, hQc⟩ := hD i
      refine ⟨Y * Q, S.mul_mem hY hQ, ?_⟩
      rw [List.toFinset_cons, altSumOn_cons_inr F i (by simpa using hw.1) hw.1]
      have h1 : (fun u => F ((i, true) :: u) - F ((i, false) :: u)) =
          fun u => AddMonoidHom.mulRight (c • Q) (F u) := by
        funext u
        rw [hF i true u, hF i false u, ← mul_sub, hQc]
        rfl
      rw [h1, altSumOn_map, h, AddMonoidHom.mulRight_apply, List.length_cons, pow_succ,
        smul_mul_smul_comm]

/-- The alternating sum over the resolutions of a marked word with `k` marks of a function of
braid words that is built letter by letter, a letter `(i, b)` multiplying on the right by
`L i b`: if the factors lie in a subring `S` and the two factors of every generator differ by
`c` times an element of `S`, then the alternating sum is `c ^ k` times an element of `S`. -/
theorem IsMarked.exists_altSum_eq_pow_smul {R B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (S : Subring B) (c : R) (L : Fin (n - 1) → Bool → B) (hL : ∀ i b, L i b ∈ S)
    (hD : ∀ i, ∃ Q ∈ S, L i true - L i false = c • Q)
    (F : List (Fin (n - 1) × Bool) → B) (hF0 : F [] ∈ S)
    (hF : ∀ i b u, F ((i, b) :: u) = F u * L i b) {w : MarkedWord n k} (hw : w.IsMarked) :
    ∃ Y ∈ S, altSum F w = c ^ k • Y := by
  obtain ⟨Y, hY, h⟩ := exists_altSumOn_eq_pow_smul S c L hL hD F hF0 hF w hw.nodup_marks
  refine ⟨Y, hY, ?_⟩
  rw [altSum_eq_altSumOn, ← hw.toFinset_marks, h, hw.length_marks]

end MarkedWord

end Braid
