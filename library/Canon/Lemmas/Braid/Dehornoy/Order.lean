import Canon.Braid.Dehornoy
import Canon.Lemmas.Braid.Dehornoy.Comparison
import Canon.Lemmas.Braid.Dehornoy.SigmaWord
import Canon.Lemmas.Braid.Dehornoy.SignFunction

/-!
# First properties of the Dehornoy ordering

Consequences of Property A for `σ`-positive braids and for the relation `DehornoyLT`: the
`σ`-positive braids are closed under product and none of them is trivial or `σ`-negative, so that
`DehornoyLT` is irreflexive, transitive and invariant under multiplication on the left. The
comparison property (every braid is `σ`-positive, `σ`-negative or trivial) is not used in this
first part.

## The comparison property

Property C in terms of the notions: a braid is `σ`-positive, `σ`-negative or trivial
(`Braid.BraidGroup.isSigmaPositive_or_isSigmaNegative_or_eq_one`), and any two braids are
comparable in the Dehornoy ordering (`Braid.BraidGroup.dehornoyLT_trichotomous`). Both are
restatements of Property C for words (`Braid.BraidGroup.eq_one_or_exists_pos`), which is proved
by handle reduction in a finite arena of positive braids.

With the comparison property the sign function `Braid.dehornoySign` of braid words takes the
value `1` exactly on the words of the `σ`-positive braids
(`Braid.BraidGroup.dehornoySign_eq_one_iff`), so that the Dehornoy ordering of the braids of two
words is decided by a computable function of the words, `Braid.BraidGroup.dehornoyCompare`
(`Braid.BraidGroup.computable₂_dehornoyCompare`,
`Braid.BraidGroup.dehornoyCompare_eq_true_iff`).
-/

namespace Braid

namespace BraidGroup

variable {n : ℕ}

/-- A braid is `σ`-positive exactly when, for some index `i`, it is the braid
`mk n (FreeGroup.mk w)` of a `σ_i`-positive word `w`. -/
theorem isSigmaPositive_iff_exists_mk {β : BraidGroup n} :
    β.IsSigmaPositive ↔ ∃ (i : Fin (n - 1)) (w : List (Fin (n - 1) × Bool)),
      IsSigmaPositiveWord i w ∧ mk n (FreeGroup.mk w) = β := by
  simp only [IsSigmaPositive, mk_mk_eq_prod]

/-- The product of two `σ`-positive braids is `σ`-positive. -/
theorem IsSigmaPositive.mul {β β' : BraidGroup n} (h : β.IsSigmaPositive)
    (h' : β'.IsSigmaPositive) : (β * β').IsSigmaPositive := by
  obtain ⟨i, w, ⟨hpos, hneg, hge⟩, rfl⟩ := isSigmaPositive_iff_exists_mk.1 h
  obtain ⟨j, w', ⟨hpos', hneg', hge'⟩, rfl⟩ := isSigmaPositive_iff_exists_mk.1 h'
  obtain ⟨k, h1, h2, h3⟩ := exists_pos_append hpos hneg hge hpos' hneg' hge'
  exact isSigmaPositive_iff_exists_mk.2 ⟨k, w ++ w', ⟨h1, h2, h3⟩, mk_mk_append w w'⟩

/-- **Property A.** A `σ`-positive braid is not trivial. -/
theorem IsSigmaPositive.ne_one {β : BraidGroup n} (h : β.IsSigmaPositive) : β ≠ 1 := by
  obtain ⟨i, w, ⟨hpos, hneg, hge⟩, rfl⟩ := isSigmaPositive_iff_exists_mk.1 h
  exact mk_mk_ne_one_of_pos hge hpos hneg

/-- Every Artin generator is `σ`-positive. -/
theorem isSigmaPositive_σ (i : Fin (n - 1)) : (σ i).IsSigmaPositive :=
  isSigmaPositive_iff_exists_mk.2
    ⟨i, [(i, true)], ⟨List.mem_singleton_self _, by simp, by simp⟩, rfl⟩

/-- The trivial braid is not `σ`-positive. -/
theorem not_isSigmaPositive_one : ¬(1 : BraidGroup n).IsSigmaPositive :=
  fun h => h.ne_one rfl

/-- The inverse of a braid is `σ`-negative exactly when the braid is `σ`-positive. -/
theorem isSigmaNegative_inv {β : BraidGroup n} : β⁻¹.IsSigmaNegative ↔ β.IsSigmaPositive := by
  rw [IsSigmaNegative, inv_inv]

/-- A braid is `σ`-negative exactly when it is represented by a word in which, for some `i`,
the letter `σ_i⁻¹` occurs, the letter `σ_i` does not, and every letter has index at least `i`. -/
theorem isSigmaNegative_iff {β : BraidGroup n} :
    β.IsSigmaNegative ↔ ∃ (i : Fin (n - 1)) (w : List (Fin (n - 1) × Bool)),
      (i, false) ∈ w ∧ (i, true) ∉ w ∧ (∀ p ∈ w, i ≤ p.1) ∧ mk n (FreeGroup.mk w) = β := by
  rw [IsSigmaNegative, isSigmaPositive_iff_exists_mk]
  constructor
  · rintro ⟨i, w, ⟨hpos, hneg, hge⟩, h⟩
    refine ⟨i, FreeGroup.invRev w, ?_, ?_, ?_, ?_⟩
    · rw [FreeGroup.invRev, List.mem_reverse, List.mem_map]
      exact ⟨(i, true), hpos, rfl⟩
    · intro hl
      rw [FreeGroup.invRev, List.mem_reverse, List.mem_map] at hl
      obtain ⟨⟨j, e⟩, hj, h2⟩ := hl
      simp only [Prod.mk.injEq, Bool.not_eq_eq_eq_not, Bool.not_true] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact hneg hj
    · intro p hp
      rw [FreeGroup.invRev, List.mem_reverse, List.mem_map] at hp
      obtain ⟨p', hp', rfl⟩ := hp
      exact hge p' hp'
    · rw [mk_mk_invRev, h, inv_inv]
  · rintro ⟨i, w, hneg, hpos, hge, rfl⟩
    refine ⟨i, FreeGroup.invRev w, ⟨?_, ?_, ?_⟩, mk_mk_invRev w⟩
    · rw [FreeGroup.invRev, List.mem_reverse, List.mem_map]
      exact ⟨(i, false), hneg, rfl⟩
    · intro hl
      rw [FreeGroup.invRev, List.mem_reverse, List.mem_map] at hl
      obtain ⟨⟨j, e⟩, hj, h2⟩ := hl
      simp only [Prod.mk.injEq, Bool.not_eq_eq_eq_not, Bool.not_false] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact hpos hj
    · intro p hp
      rw [FreeGroup.invRev, List.mem_reverse, List.mem_map] at hp
      obtain ⟨p', hp', rfl⟩ := hp
      exact hge p' hp'

/-- The inverse of every Artin generator is `σ`-negative. -/
theorem isSigmaNegative_σ_inv (i : Fin (n - 1)) : (σ i)⁻¹.IsSigmaNegative :=
  isSigmaNegative_inv.2 (isSigmaPositive_σ i)

/-- A `σ`-negative braid is not trivial. -/
theorem IsSigmaNegative.ne_one {β : BraidGroup n} (h : β.IsSigmaNegative) : β ≠ 1 :=
  fun h1 => IsSigmaPositive.ne_one h (by rw [h1, inv_one])

/-- The trivial braid is not `σ`-negative. -/
theorem not_isSigmaNegative_one : ¬(1 : BraidGroup n).IsSigmaNegative :=
  fun h => h.ne_one rfl

/-- A `σ`-positive braid is not `σ`-negative. -/
theorem IsSigmaPositive.not_isSigmaNegative {β : BraidGroup n} (h : β.IsSigmaPositive) :
    ¬β.IsSigmaNegative :=
  fun h' => (h.mul h').ne_one (mul_inv_cancel β)

/-- A `σ`-negative braid is not `σ`-positive. -/
theorem IsSigmaNegative.not_isSigmaPositive {β : BraidGroup n} (h : β.IsSigmaNegative) :
    ¬β.IsSigmaPositive :=
  fun h' => h'.not_isSigmaNegative h

/-- A braid is larger than the trivial braid in the Dehornoy ordering exactly when it is
`σ`-positive. -/
theorem dehornoyLT_one_left {β : BraidGroup n} : DehornoyLT 1 β ↔ β.IsSigmaPositive := by
  rw [DehornoyLT, inv_one, one_mul]

/-- The Dehornoy ordering is irreflexive. -/
theorem dehornoyLT_irrefl (β : BraidGroup n) : ¬DehornoyLT β β := by
  rw [DehornoyLT, inv_mul_cancel]
  exact not_isSigmaPositive_one

/-- The Dehornoy ordering is transitive. -/
theorem DehornoyLT.trans {α β γ : BraidGroup n} (h : DehornoyLT α β) (h' : DehornoyLT β γ) :
    DehornoyLT α γ := by
  have h1 := IsSigmaPositive.mul h h'
  rwa [mul_assoc, mul_inv_cancel_left] at h1

/-- The Dehornoy ordering is asymmetric. -/
theorem DehornoyLT.asymm {α β : BraidGroup n} (h : DehornoyLT α β) : ¬DehornoyLT β α :=
  fun h' => dehornoyLT_irrefl α (h.trans h')

/-- The Dehornoy ordering is invariant under multiplication on the left. -/
theorem dehornoyLT_mul_left_iff (α β β' : BraidGroup n) :
    DehornoyLT (α * β) (α * β') ↔ DehornoyLT β β' := by
  rw [DehornoyLT, DehornoyLT, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- The Dehornoy ordering is invariant under multiplication on the left. -/
theorem DehornoyLT.mul_left {β β' : BraidGroup n} (h : DehornoyLT β β') (α : BraidGroup n) :
    DehornoyLT (α * β) (α * β') :=
  (dehornoyLT_mul_left_iff α β β').2 h

end BraidGroup

end Braid

namespace Braid

namespace BraidGroup

variable {n : ℕ}

/-- **Property C.** Every braid is `σ`-positive, `σ`-negative or trivial. -/
theorem isSigmaPositive_or_isSigmaNegative_or_eq_one (β : BraidGroup n) :
    β.IsSigmaPositive ∨ β.IsSigmaNegative ∨ β = 1 := by
  rcases eq_one_or_exists_pos β with h | ⟨i, w', h1, h2, h3, h4⟩ | ⟨i, w', h1, h2, h3, h4⟩
  · exact Or.inr (Or.inr h)
  · exact Or.inl (isSigmaPositive_iff_exists_mk.2 ⟨i, w', ⟨h1, h2, h3⟩, h4⟩)
  · exact Or.inr (Or.inl (isSigmaPositive_iff_exists_mk.2 ⟨i, w', ⟨h1, h2, h3⟩, h4⟩))

/-- Any two braids are comparable in the Dehornoy ordering. -/
theorem dehornoyLT_trichotomous (β β' : BraidGroup n) :
    DehornoyLT β β' ∨ β = β' ∨ DehornoyLT β' β := by
  rcases isSigmaPositive_or_isSigmaNegative_or_eq_one (β⁻¹ * β') with h | h | h
  · exact Or.inl h
  · refine Or.inr (Or.inr ?_)
    rw [IsSigmaNegative, mul_inv_rev, inv_inv] at h
    exact h
  · exact Or.inr (Or.inl (inv_mul_eq_one.1 h))

/-- The sign function takes the value `1` exactly on the words of the `σ`-positive braids. -/
theorem dehornoySign_eq_one_iff (w : List (Fin (n - 1) × Bool)) :
    dehornoySign n (w.map (Prod.map Fin.val id)) = 1 ↔
      (mk n (FreeGroup.mk w)).IsSigmaPositive := by
  constructor
  · intro h
    rcases mk_mk_eq_one_or_exists_pos n w with h1 | ⟨i, w', hpos, hneg, hge, hw'⟩ |
      ⟨i, w', hpos, hneg, hge, hw'⟩
    · rw [dehornoySign_eq_zero h1] at h
      exact absurd h (by decide)
    · exact isSigmaPositive_iff_exists_mk.2 ⟨i, w', ⟨hpos, hneg, hge⟩, hw'⟩
    · rw [dehornoySign_eq_neg_one hge hpos hneg hw'] at h
      exact absurd h (by decide)
  · intro h
    obtain ⟨i, w', ⟨hpos, hneg, hge⟩, hw'⟩ := isSigmaPositive_iff_exists_mk.1 h
    exact dehornoySign_eq_one hge hpos hneg hw'

/-- The comparison function of two braid words on `n` strands: it inverts the first word,
appends the second and asks whether the sign function is `1`. -/
def dehornoyCompare (n : ℕ) (u v : List (ℕ × Bool)) : Bool :=
  decide (dehornoySign n ((u.map fun p => (p.1, !p.2)).reverse ++ v) = 1)

/-- The comparison function is computable. -/
theorem computable₂_dehornoyCompare (n : ℕ) : Computable₂ (dehornoyCompare n) := by
  have hinv : Primrec fun p : List (ℕ × Bool) × List (ℕ × Bool) =>
      (p.1.map fun q => (q.1, !q.2)).reverse ++ p.2 :=
    Primrec.list_append.comp
      (Primrec.list_reverse.comp (Primrec.list_map Primrec.fst
        (Primrec.pair (Primrec.fst.comp Primrec.snd)
          (Primrec.not.comp (Primrec.snd.comp Primrec.snd))).to₂))
      Primrec.snd
  have hsign : Primrec fun p : List (ℕ × Bool) × List (ℕ × Bool) =>
      dehornoySign n ((p.1.map fun q => (q.1, !q.2)).reverse ++ p.2) :=
    primrec₂_dehornoySign.comp (Primrec.const n) hinv
  have hdec : PrimrecPred fun p : List (ℕ × Bool) × List (ℕ × Bool) =>
      dehornoySign n ((p.1.map fun q => (q.1, !q.2)).reverse ++ p.2) = 1 :=
    Primrec.eq.comp hsign (Primrec.const 1)
  exact Primrec.to_comp hdec.decide

/-- The comparison function decides the Dehornoy ordering of the braids of two words. -/
theorem dehornoyCompare_eq_true_iff (u v : List (Fin (n - 1) × Bool)) :
    dehornoyCompare n (u.map (Prod.map Fin.val id)) (v.map (Prod.map Fin.val id)) = true ↔
      DehornoyLT (mk n (FreeGroup.mk u)) (mk n (FreeGroup.mk v)) := by
  have h : (((u.map (Prod.map Fin.val id)).map fun p => (p.1, !p.2)).reverse ++
      v.map (Prod.map Fin.val id)) = (FreeGroup.invRev u ++ v).map (Prod.map Fin.val id) := by
    simp [FreeGroup.invRev, List.map_reverse, Function.comp_def]
  rw [dehornoyCompare, decide_eq_true_iff, h, dehornoySign_eq_one_iff, mk_mk_append,
    mk_mk_invRev]
  rfl

end BraidGroup

end Braid
