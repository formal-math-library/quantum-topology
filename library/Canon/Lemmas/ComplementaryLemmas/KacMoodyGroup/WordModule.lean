import Canon.Lemmas.ComplementaryLemmas.KacMoodyGroup.Chevalley
import Canon.Lemmas.ComplementaryLemmas.KacMoodyGroup.Moves

/-!
# Operators on words

Let `A` be an integer matrix with rows and columns in `I`, and `l` a weight, given by its values
`l i` on the simple coroots. On the vector space with the words in `I` as a basis, operators `e_i`,
`f_i`, `h_i` satisfy the relations of Chevalley generators: `f_i` writes the letter `i` before a
word, and the empty word has weight `l` and is killed by all `e_i`.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open Finsupp

namespace ComplementaryLemmas.KacMoodyGroup

variable {I : Type*} (A : Matrix I I ℤ) (l : I → ℤ)

/-- The degree of a word: minus the sum of the simple roots of its letters. -/
def wordDegree (u : List I) : I →₀ ℤ := -(u.map fun i ↦ single i (1 : ℤ)).sum

/-- The degree of a longer word. -/
lemma wordDegree_cons (i : I) (u : List I) :
    wordDegree (i :: u) = wordDegree u - single i 1 := by
  rw [wordDegree, wordDegree, List.map_cons, List.sum_cons, neg_add, neg_add_eq_sub]

/-- The value of the simple coroot `i` on the weight of a degree. -/
def degreeWeight (i : I) (d : I →₀ ℤ) : ℤ := l i + linearCombination ℤ (A i) d

/-- The operators on words that multiply the words of each degree by a number. -/
def wordScale (c : (I →₀ ℤ) → ℚ) : Module.End ℚ (List I →₀ ℚ) := diag fun u ↦ c (wordDegree u)

/-- The operator `f_i` on words writes the letter `i` before a word. -/
def wordF (i : I) : Module.End ℚ (List I →₀ ℚ) := lmapDomain ℚ ℚ (List.cons i)

/-- The operator `f_i` on a word. -/
lemma wordF_single (i : I) (u : List I) (a : ℚ) : wordF i (single u a) = single (i :: u) a :=
  mapDomain_single

/-- The operator `h_i` on words multiplies each word by the value of the coroot `i` on its
weight. -/
def wordH (i : I) : Module.End ℚ (List I →₀ ℚ) := wordScale fun d ↦ degreeWeight A l i d

/-- An operator is zero if it kills the empty word and commutes with every `f_i`. -/
lemma eq_zero_of_commute {Z : Module.End ℚ (List I →₀ ℚ)} (h : Z (single [] 1) = 0)
    (hF : ∀ i : I, Commute (wordF i) Z) : Z = 0 := by
  refine lhom_ext' fun u ↦ LinearMap.ext_ring ?_
  change Z (single u 1) = 0
  induction u with
  | nil => exact h
  | cons i u ih =>
    rw [← wordF_single, ← Module.End.mul_apply, ← (hF i).eq, Module.End.mul_apply, ih, map_zero]

/-- The operator `f_i` lowers the degree. -/
lemma moves_wordF (i : I) :
    Moves wordDegree (fun d d' ↦ d' = d + -single i 1) (wordF i) := fun u u' h ↦ by
  rw [wordF_single, single_apply_ne_zero] at h
  rw [h.1, wordDegree_cons, sub_eq_add_neg]

/-- The operators `h_i` commute. -/
theorem lie_wordH_wordH (i j : I) : ⁅wordH A l i, wordH A l j⁆ = 0 := by
  rw [Ring.lie_def, sub_eq_zero]
  exact commute_diag _ _

/-- The relation `[h_i, f_j] = -a_ij f_j`. -/
theorem lie_wordH_wordF (i j : I) : ⁅wordH A l i, wordF j⁆ = -(A i j • wordF j) := by
  refine lhom_ext' fun u ↦ LinearMap.ext_ring ?_
  change wordH A l i (wordF j (single u 1)) - wordF j (wordH A l i (single u 1)) =
    -(A i j • wordF j (single u 1))
  rw [wordH, wordScale, diag_single, wordF_single, wordF_single, diag_single, ← single_sub,
    wordDegree_cons, degreeWeight, degreeWeight, map_sub, linearCombination_single, one_smul,
    smul_single, ← single_neg, zsmul_eq_mul]
  congr 1
  push_cast
  ring

variable [DecidableEq I]

/-- The image of a word under the operator `e_i`. -/
def wordRaise (i : I) : List I → List I →₀ ℚ
  | [] => 0
  | j :: u => wordF j (wordRaise i u) +
      if i = j then single u (degreeWeight A l i (wordDegree u) : ℚ) else 0

/-- The operator `e_i` on words. -/
def wordE (i : I) : Module.End ℚ (List I →₀ ℚ) := linearCombination ℚ (wordRaise A l i)

/-- The operator `e_i` on a word. -/
lemma wordE_single (i : I) (u : List I) : wordE A l i (single u 1) = wordRaise A l i u := by
  rw [wordE, linearCombination_single, one_smul]

/-- The relation `[e_i, f_j] = δ_ij h_i`. -/
theorem lie_wordE_wordF (i j : I) :
    ⁅wordE A l i, wordF j⁆ = if i = j then wordH A l i else 0 := by
  refine lhom_ext' fun u ↦ LinearMap.ext_ring ?_
  change wordE A l i (wordF j (single u 1)) - wordF j (wordE A l i (single u 1)) =
    (if i = j then wordH A l i else 0) (single u 1)
  rw [wordF_single, wordE_single, wordE_single, wordRaise, add_sub_cancel_left]
  split_ifs
  · rw [wordH, wordScale, diag_single, one_mul]
  · rfl

/-- The relation `[h_i, e_j] = a_ij e_j`. -/
theorem lie_wordH_wordE (i j : I) : ⁅wordH A l i, wordE A l j⁆ = A i j • wordE A l j := by
  rw [← sub_eq_zero]
  have h0 : wordE A l j (single [] 1) = 0 := wordE_single A l j []
  refine eq_zero_of_commute ?_ fun m ↦ commute_iff_lie_eq.2
    (show ⁅wordF m, ⁅wordH A l i, wordE A l j⁆ - A i j • wordE A l j⁆ = 0 from ?_)
  · change wordH A l i (wordE A l j (single [] 1)) - wordE A l j (wordH A l i (single [] 1)) -
      A i j • wordE A l j (single [] 1) = 0
    rw [h0, wordH, wordScale, diag_single, ← smul_single_one, map_smul, h0]
    simp
  · have h1 : ⁅wordF m, wordH A l i⁆ = A i m • wordF m := by
      rw [← lie_skew, lie_wordH_wordF, neg_neg]
    have h2 : ⁅wordF m, wordE A l j⁆ = -if j = m then wordH A l j else 0 := by
      rw [← lie_skew, lie_wordE_wordF]
    rw [lie_sub, leibniz_lie, h1, zsmul_lie, lie_zsmul, h2]
    split_ifs with h
    · rw [lie_neg, lie_wordH_wordH, h]
      simp
    · simp

/-- The operators `e_i`, `f_i`, `h_i` have the relations of Chevalley generators. -/
theorem wordRelations : ChevalleyRelations A (wordE A l) (wordF (I := I)) (wordH A l) where
  lie_h_h := lie_wordH_wordH A l
  lie_h_e := lie_wordH_wordE A l
  lie_h_f := lie_wordH_wordF A l
  lie_e_f := lie_wordE_wordF A l

/-- The operator `e_i` raises the degree. -/
lemma moves_wordE (i : I) :
    Moves wordDegree (fun d d' ↦ d' = d + single i 1) (wordE A l i) := fun u u' h ↦ by
  rw [wordE_single] at h
  induction u generalizing u' with
  | nil => exact absurd rfl h
  | cons j u ih =>
    rw [wordRaise, Finsupp.add_apply] at h
    by_cases h1 : wordF j (wordRaise A l i u) u' = 0
    · rw [h1, zero_add] at h
      split_ifs at h with hij
      · rw [(single_apply_ne_zero.1 h).1, wordDegree_cons, hij, sub_add_cancel]
      · exact absurd rfl h
    · obtain ⟨v, hv, -, h2⟩ := (moves_wordF j).exists_of_apply h1
      rw [h2, ih v hv, wordDegree_cons]
      abel

end ComplementaryLemmas.KacMoodyGroup
