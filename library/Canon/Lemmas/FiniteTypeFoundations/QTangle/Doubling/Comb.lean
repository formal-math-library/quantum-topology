/-
The re-bracketing elements of words with doubled letters.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Doubling.Words
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Coherence.Moves
import Canon.Lemmas.Kontsevich.Combinatorial.OfShapes

/-!
# Re-bracketing doubled words

Of a word with some letters `s` replaced by `(s s)` the re-bracketing element is that of the word,
cabled along the copies, times a factor that depends only on the letters and not on the brackets.
So moves of brackets, cabled along the copies, are moves of brackets.

## Main results

* `FiniteTypeFoundations.combWord_doubleWord`
* `FiniteTypeFoundations.wordComb_doubleWord_mul_inv`
-/

noncomputable section

namespace StrandChord.MonomialCoherence

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}
  (h : IsAssociator R Φ) {N : ℕ}

/-- Re-bracketing the product of a left-normed monomial with a product of two words. -/
theorem combWord_mul (s k : ℕ) (u v : NonAssocWord Unit) :
    combWord h N s (u * v) k =
      assocAt h N s k u.length v.length * combWord h N s u k * combWord h N s v (k + u.length) := by
  induction u using WithOne.recOneCoe with
  | one =>
    rw [one_mul, NonAssocWord.length_one, assocAt_zero_middle, one_mul, combWord_one, one_mul,
      Nat.add_zero]
  | coe u =>
    induction v using WithOne.recOneCoe with
    | one =>
      rw [mul_one, NonAssocWord.length_one, assocAt_zero_last, one_mul, combWord_one, mul_one]
    | coe v => exact comb_mul h s k u v

end StrandChord.MonomialCoherence

namespace FiniteTypeFoundations

open Kontsevich StrandChord StrandChord.MonomialCoherence
open StrandChord.CompletedChordAlgebra (pull)

/-- Copies lie to the left of those of later letters. -/
theorem source_lt (l : List (Bool × Bool)) {i : ℕ} (hi : i < (l.flatMap copies).length) :
    source l i < l.length := by
  induction l generalizing i with
  | nil => simp at hi
  | cons s l ih =>
    rw [source]
    split_ifs with h
    · exact Nat.succ_pos _
    · rw [List.flatMap_cons, List.length_append] at hi
      exact Nat.succ_lt_succ (ih (by omega))

/-- The copies of the first letters are the first letters of the doubled word. -/
theorem source_lt_iff (l l' : List (Bool × Bool)) (i : ℕ) :
    source (l ++ l') i < l.length ↔ i < (l.flatMap copies).length := by
  rcases Nat.lt_or_ge i (l.flatMap copies).length with hi | hi
  · rw [source_append_left hi]
    exact iff_of_true (source_lt l hi) hi
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [source_append_right]
    exact iff_of_false (by omega) (by omega)

/-- The strands of the letters of a doubled word over those of the word. -/
def sourceStrand (l : List (Bool × Bool)) (N N' : ℕ) (c : Fin N') : Option (Fin N) :=
  if h : source l c < N then some ⟨source l c, h⟩ else none

theorem length_unsigned_plainWord (w : NonAssocWord (Bool × Bool)) :
    (Level.unsigned (plainWord w)).length = (markedSigns w).length := by
  induction w using markedWord_induction with
  | h1 => rfl
  | hof s => rfl
  | hmul u v hu hv =>
    rw [map_mul, Level.unsigned_mul, NonAssocWord.length_mul, hu, hv, markedSigns_mul,
      List.length_append]

theorem length_unsigned_doubleWord (w : NonAssocWord (Bool × Bool)) :
    (Level.unsigned (doubleWord w)).length = ((markedSigns w).flatMap copies).length := by
  induction w using markedWord_induction with
  | h1 => rfl
  | hof s => rcases s with ⟨s, _ | _⟩ <;> rfl
  | hmul u v hu hv =>
    rw [map_mul, Level.unsigned_mul, NonAssocWord.length_mul, hu, hv, markedSigns_mul,
      List.flatMap_append, List.length_append]

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}
  (hΦ : IsAssociator R Φ)

/-- The factor of the pairs of copies, from the strand `k` on. -/
def pairComb (N : ℕ) : ℕ → List (Bool × Bool) → (CompletedChordAlgebra R (Fin N))ˣ
  | _, [] => 1
  | k, s :: l => (if s.2 then assocAt hΦ N 0 k 1 1 else 1) * pairComb N (k + (copies s).length) l

theorem pairComb_append (N k : ℕ) (l l' : List (Bool × Bool)) :
    pairComb hΦ N k (l ++ l') =
      pairComb hΦ N k l * pairComb hΦ N (k + (l.flatMap copies).length) l' := by
  induction l generalizing k with
  | nil => simp [pairComb]
  | cons s l ih =>
    rw [List.cons_append, pairComb, pairComb, ih, mul_assoc, List.flatMap_cons,
      List.length_append, Nat.add_assoc]

/-- The factor of the pairs of copies lives on the strands up to the last of them. -/
theorem pairComb_mem (N k : ℕ) (l : List (Bool × Bool)) :
    pairComb hΦ N k l ∈
      localSubgroup hΦ N (strands N 0 (0 + (k + (l.flatMap copies).length))) := by
  induction l generalizing k with
  | nil => exact Subgroup.one_mem _
  | cons s l ih =>
    rw [pairComb, List.flatMap_cons, List.length_append]
    refine Subgroup.mul_mem _ ?_ ?_
    · split_ifs with hs
      · exact localSubgroup_mono hΦ (strands_subset le_rfl (by simp [copies, hs]; omega))
          (assocAt_mem hΦ 0 k 1 1)
      · exact Subgroup.one_mem _
    · have := ih (k + (copies s).length)
      rwa [Nat.add_assoc] at this

/-- The factor of the pairs of copies commutes with what lives on the strands before them. -/
theorem commute_pairComb {N K : ℕ} {g : (CompletedChordAlgebra R (Fin N))ˣ}
    (hg : g ∈ localSubgroup hΦ N (strands N 0 (0 + K))) (l : List (Bool × Bool)) (k : ℕ)
    (hk : K ≤ k) : Commute g (pairComb hΦ N k l) := by
  induction l generalizing k with
  | nil => exact Commute.one_right g
  | cons s l ih =>
    rw [pairComb]
    refine Commute.mul_right ?_ (ih _ (by omega))
    split_ifs
    · exact (commute_assocAt hΦ hg 0 k 1 1 (Or.inl ⟨le_rfl, by omega⟩)).symm
    · exact Commute.one_right g

/-- An associator on groups of letters, cabled along their copies. -/
theorem pullU_sourceStrand_assocAt (N N' : ℕ) (a u v c : List (Bool × Bool))
    (hN : (a ++ u ++ v).length ≤ N) :
    pullU R (sourceStrand (a ++ u ++ v ++ c) N N') (assocAt hΦ N 0 a.length u.length v.length) =
      assocAt hΦ N' 0 (a.flatMap copies).length (u.flatMap copies).length
        (v.flatMap copies).length := by
  refine pullU_pullU_eq R _ _ _ (fun i => ?_) _
  have h1 := source_lt_iff a (u ++ v ++ c) i
  have h2 := source_lt_iff (a ++ u) (v ++ c) i
  have h3 := source_lt_iff (a ++ u ++ v) c i
  simp only [List.append_assoc, List.flatMap_append, List.length_append] at h1 h2 h3 hN ⊢
  unfold sourceStrand cable
  split_ifs <;> first
    | omega
    | rfl
    | (simp only [Option.bind_some]; split_ifs <;> first | rfl | omega)

/-- **The re-bracketing element of a doubled word**, in a longer word. -/
theorem combWord_doubleWord (N N' : ℕ) (w : NonAssocWord (Bool × Bool)) :
    ∀ a c : List (Bool × Bool), (a ++ markedSigns w).length ≤ N →
      combWord hΦ N' 0 (Level.unsigned (doubleWord w)) (a.flatMap copies).length =
        pullU R (sourceStrand (a ++ markedSigns w ++ c) N N')
            (combWord hΦ N 0 (Level.unsigned (plainWord w)) a.length) *
          pairComb hΦ N' (a.flatMap copies).length (markedSigns w) := by
  induction w using markedWord_induction with
  | h1 =>
    intro a c _
    rw [map_one, map_one, markedSigns_one]
    exact (mul_one _).symm.trans (congrArg (· * _) (map_one _).symm)
  | hof s =>
    intro a c _
    rcases s with ⟨s, _ | _⟩
    · refine Eq.trans ?_ (congrArg (· * _) (map_one _).symm)
      simp only [markedSigns_of, pairComb, Bool.false_eq_true, if_false, mul_one]
      rfl
    · refine Eq.trans ?_ (congrArg (· * _) (map_one _).symm)
      simp only [markedSigns_of, pairComb, if_true, mul_one, one_mul]
      refine (comb_mul hΦ 0 _ (.of ()) (.of ())).trans ?_
      rw [comb_of, comb_of, mul_one, mul_one]
      rfl
  | hmul u v hu hv =>
    intro a c hN
    rw [markedSigns_mul] at hN ⊢
    have eu := hu a (markedSigns v ++ c) (by simp at hN ⊢; omega)
    have ev := hv (a ++ markedSigns u) c (by simpa using hN)
    have hK := pairComb_mem hΦ N' (a.flatMap copies).length (markedSigns u)
    rw [map_mul, map_mul, Level.unsigned_mul, Level.unsigned_mul, combWord_mul, combWord_mul,
      map_mul, map_mul, length_unsigned_plainWord, length_unsigned_plainWord,
      length_unsigned_doubleWord, length_unsigned_doubleWord, pairComb_append, ← List.append_assoc,
      pullU_sourceStrand_assocAt hΦ N N' a _ _ c (by simpa using hN)]
    rw [List.flatMap_append, List.length_append, List.length_append] at ev
    rw [← List.append_assoc] at eu
    have hc : Commute (pairComb hΦ N' (a.flatMap copies).length (markedSigns u))
        (pullU R (sourceStrand (a ++ markedSigns u ++ markedSigns v ++ c) N N') (combWord hΦ N 0
          (Level.unsigned (plainWord v)) (a.length + (markedSigns u).length))) := by
      rw [← mul_inv_eq_iff_eq_mul.mpr ev]
      refine Commute.mul_right ?_ (commute_pairComb hΦ hK _ _ le_rfl).inv_right
      induction Level.unsigned (doubleWord v) using WithOne.recOneCoe with
      | one => exact Commute.one_right _
      | coe w => exact commute_comb_of_mem hΦ hK w _ le_rfl
    rw [eu, ev]
    simp only [mul_assoc]
    rw [← mul_assoc (pairComb hΦ N' _ (markedSigns u)), hc.eq]
    simp only [mul_assoc]

/-- **Moves of brackets, cabled along the copies, are moves of brackets.** -/
theorem wordComb_doubleWord_mul_inv (N N' : ℕ) {t b : NonAssocWord (Bool × Bool)}
    (hs : markedSigns t = markedSigns b) (hN : (markedSigns t).length ≤ N) :
    wordComb hΦ N' (doubleWord t) * (wordComb hΦ N' (doubleWord b))⁻¹ =
      pullU R (sourceStrand (markedSigns t) N N')
        (wordComb hΦ N (plainWord t) * (wordComb hΦ N (plainWord b))⁻¹) := by
  have key : ∀ w, markedSigns w = markedSigns t → wordComb hΦ N' (doubleWord w) =
      pullU R (sourceStrand (markedSigns t) N N') (wordComb hΦ N (plainWord w)) *
        pairComb hΦ N' 0 (markedSigns t) := fun w hw => by
    have := combWord_doubleWord hΦ N N' w [] [] (by simpa [hw] using hN)
    rwa [List.append_nil, List.nil_append, hw] at this
  rw [key t rfl, key b hs.symm, map_mul, map_inv]
  group

end FiniteTypeFoundations

end
