import Canon.Lemmas.Braid.CoxeterBraidGroup
import Canon.Lemmas.Braid.Dehornoy.Order

/-!
# Dehornoy's theorems for the braids of words in the Coxeter-presented braid group

Dehornoy's theorems, proved for `Braid.BraidGroup n`, are carried over to the braids `ofWord n w`
of `BraidGroup n` along the isomorphism `BraidGroup.artinEquiv`. They are stated for words and
the predicate `Braid.IsSigmaPositiveWord` only: the braid of a `σ_i`-positive word is not
trivial, is not the inverse of the braid of a `σ_j`-positive word, determines the index `i`, and
every braid is trivial, the braid of a `σ`-positive word, or the inverse of one.
-/

namespace BraidGroup

variable {n : ℕ}

/-- The word with the single letter `σ_i` is `σ_i`-positive. -/
theorem isSigmaPositiveWord_singleton (i : Fin (n - 1)) :
    Braid.IsSigmaPositiveWord i [(i, true)] :=
  ⟨List.mem_singleton_self _, by simp, by simp⟩

/-- A letter lies in the formal inverse of a word exactly when the letter of opposite sign lies
in the word. -/
theorem mem_invRev_iff (w : List (Fin (n - 1) × Bool)) (j : Fin (n - 1)) (b : Bool) :
    (j, b) ∈ FreeGroup.invRev w ↔ (j, !b) ∈ w := by
  rw [FreeGroup.invRev, List.mem_reverse, List.mem_map]
  constructor
  · rintro ⟨⟨j', b'⟩, hj, h2⟩
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    simpa using hj
  · intro h
    exact ⟨(j, !b), h, by simp⟩

/-- The formal inverse of a word is `σ_i`-positive exactly when the word contains the letter
`σ_i⁻¹`, does not contain the letter `σ_i`, and has no letter of index below `i`. -/
theorem isSigmaPositiveWord_invRev_iff (i : Fin (n - 1)) (w : List (Fin (n - 1) × Bool)) :
    Braid.IsSigmaPositiveWord i (FreeGroup.invRev w) ↔
      (i, false) ∈ w ∧ (i, true) ∉ w ∧ ∀ a ∈ w, i ≤ a.1 := by
  unfold Braid.IsSigmaPositiveWord
  rw [mem_invRev_iff w i true, mem_invRev_iff w i false]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h a ha => ?_, fun h a ha => ?_⟩)
  · rcases a with ⟨j, b⟩
    exact h (j, !b) ((mem_invRev_iff w j (!b)).2 (by simpa using ha))
  · rcases a with ⟨j, b⟩
    exact h (j, !b) ((mem_invRev_iff w j b).1 ha)

/-- The image in `Braid.BraidGroup n` of the braid of a `σ_i`-positive word is `σ`-positive. -/
theorem isSigmaPositive_artinEquiv_ofWord {i : Fin (n - 1)} {w : List (Fin (n - 1) × Bool)}
    (hw : Braid.IsSigmaPositiveWord i w) : (artinEquiv n (ofWord n w)).IsSigmaPositive :=
  ⟨i, w, hw, (artinEquiv_ofWord w).symm⟩

/-- **Property A**, for words: the braid of a `σ_i`-positive word is not trivial. -/
theorem ofWord_ne_one_of_isSigmaPositiveWord {i : Fin (n - 1)} {w : List (Fin (n - 1) × Bool)}
    (hw : Braid.IsSigmaPositiveWord i w) : ofWord n w ≠ 1 := by
  intro h
  have h1 := isSigmaPositive_artinEquiv_ofWord hw
  rw [h, map_one] at h1
  exact Braid.BraidGroup.not_isSigmaPositive_one h1

/-- The braid of a `σ_i`-positive word is not the inverse of the braid of a `σ_j`-positive word,
whatever the indices. -/
theorem ofWord_ne_inv_ofWord_of_isSigmaPositiveWord {i j : Fin (n - 1)}
    {u v : List (Fin (n - 1) × Bool)} (hu : Braid.IsSigmaPositiveWord i u)
    (hv : Braid.IsSigmaPositiveWord j v) : ofWord n u ≠ (ofWord n v)⁻¹ := by
  intro h
  have h1 := isSigmaPositive_artinEquiv_ofWord hu
  have h2 := isSigmaPositive_artinEquiv_ofWord hv
  rw [h, map_inv] at h1
  have h3 := Braid.BraidGroup.isSigmaNegative_inv.2 h1
  rw [inv_inv] at h3
  exact h2.not_isSigmaNegative h3

/-- Two `σ`-positive words with the same braid are positive at the same index. -/
theorem index_eq_of_ofWord_eq {i j : Fin (n - 1)} {u v : List (Fin (n - 1) × Bool)}
    (hu : Braid.IsSigmaPositiveWord i u) (hv : Braid.IsSigmaPositiveWord j v)
    (h : ofWord n u = ofWord n v) : i = j := by
  by_contra hne
  wlog hij : i < j generalizing i j u v
  · exact this hv hu h.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hij) (Ne.symm hne))
  have hpos : Braid.IsSigmaPositiveWord i (FreeGroup.invRev v ++ u) := by
    obtain ⟨hu1, hu2, hu3⟩ := hu
    obtain ⟨hv1, hv2, hv3⟩ := hv
    refine ⟨List.mem_append_right _ hu1, ?_, ?_⟩
    · intro h'
      rcases List.mem_append.1 h' with h' | h'
      · have h3 := hv3 _ ((mem_invRev_iff v i false).1 h')
        exact absurd h3 (not_le.2 hij)
      · exact hu2 h'
    · rintro ⟨k, b⟩ ha
      rcases List.mem_append.1 ha with ha | ha
      · exact le_trans hij.le (hv3 (k, !b) ((mem_invRev_iff v k b).1 ha))
      · exact hu3 _ ha
  refine ofWord_ne_one_of_isSigmaPositiveWord hpos ?_
  rw [SigmaWord.ofWord_append, ofWord_invRev, h, inv_mul_cancel]

end BraidGroup
