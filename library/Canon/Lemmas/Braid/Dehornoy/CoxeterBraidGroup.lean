import Canon.Braid.Dehornoy
import Canon.Lemmas.Braid.CoxeterBraidGroup
import Canon.Lemmas.Braid.Dehornoy.Order
import Canon.Lemmas.Braid.Dehornoy.SigmaWord
import Canon.Topology.Knot.Braid.Dehornoy

/-!
# The Dehornoy ordering on the two braid groups of the library

The `i`-positive and `i`-negative braids, the Dehornoy cone and the Dehornoy ordering of
`BraidGroup n` (the braid group of the Coxeter matrix of type `A`) correspond, under the
isomorphism `BraidGroup.artinEquiv`, to the `σ`-positive braids and the Dehornoy ordering of
`Braid.BraidGroup n` (Artin's presentation). Dehornoy's theorems, which are proved for the
latter, are carried over: a braid is `i`-positive for at most one index, no braid is both
`i`-positive and `j`-negative, every braid is trivial, `i`-positive or `i`-negative for some
`i`, the Dehornoy cone is a positive cone and the Dehornoy ordering is a left-ordering.
-/

namespace BraidGroup

variable {n : ℕ}

/-! ### Words -/

/-- A word is `i`-negative exactly when its formal inverse is `i`-positive. -/
theorem isSigmaNegativeWord_iff_invRev (i : Fin (n - 1)) (w : List (Fin (n - 1) × Bool)) :
    IsSigmaNegativeWord n i w ↔ IsSigmaPositiveWord n i (FreeGroup.invRev w) := by
  unfold IsSigmaNegativeWord IsSigmaPositiveWord
  have hmem : ∀ (j : Fin (n - 1)) (b : Bool), (j, b) ∈ FreeGroup.invRev w ↔ (j, !b) ∈ w := by
    intro j b
    rw [FreeGroup.invRev, List.mem_reverse, List.mem_map]
    constructor
    · rintro ⟨⟨j', b'⟩, hj, h2⟩
      simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      simpa using hj
    · intro h
      exact ⟨(j, !b), h, by simp⟩
  rw [hmem i true, hmem i false]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h a ha => ?_, fun h a ha => ?_⟩)
  · rcases a with ⟨j, b⟩
    exact h (j, !b) ((hmem j b).1 ha)
  · rcases a with ⟨j, b⟩
    exact h (j, !b) ((hmem j (!b)).2 (by simpa using ha))

/-- A word is `i`-positive exactly when its formal inverse is `i`-negative. -/
theorem isSigmaPositiveWord_iff_invRev (i : Fin (n - 1)) (w : List (Fin (n - 1) × Bool)) :
    IsSigmaPositiveWord n i w ↔ IsSigmaNegativeWord n i (FreeGroup.invRev w) := by
  rw [isSigmaNegativeWord_iff_invRev, FreeGroup.invRev_invRev]

/-! ### Positive and negative braids -/

/-- A braid of `BraidGroup n` is `i`-positive exactly when its image in `Braid.BraidGroup n` is
the product of a `σ_i`-positive word in the Artin generators. -/
theorem isSigmaPositiveAt_iff_artin {i : Fin (n - 1)} {β : BraidGroup n} :
    IsSigmaPositiveAt i β ↔ ∃ w : List (Fin (n - 1) × Bool), Braid.IsSigmaPositiveWord i w ∧
      (w.map fun p => cond p.2 (Braid.BraidGroup.σ p.1) (Braid.BraidGroup.σ p.1)⁻¹).prod =
        artinEquiv n β := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, hw, (artinEquiv_ofWord w).symm⟩
  · rintro ⟨w, hw, h⟩
    refine ⟨w, hw, ?_⟩
    apply (artinEquiv n).injective
    rw [artinEquiv_ofWord, h]

/-- An `i`-positive braid of `BraidGroup n` has a `σ`-positive image in `Braid.BraidGroup n`. -/
theorem IsSigmaPositiveAt.isSigmaPositive_artin {i : Fin (n - 1)} {β : BraidGroup n}
    (h : IsSigmaPositiveAt i β) : (artinEquiv n β).IsSigmaPositive := by
  obtain ⟨w, hw, hβ⟩ := isSigmaPositiveAt_iff_artin.1 h
  exact ⟨i, w, hw, hβ⟩

/-- The inverse of an `i`-negative braid is `i`-positive, and conversely. -/
theorem isSigmaNegativeAt_iff_inv {i : Fin (n - 1)} {β : BraidGroup n} :
    IsSigmaNegativeAt i β ↔ IsSigmaPositiveAt i β⁻¹ := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨FreeGroup.invRev w, (isSigmaNegativeWord_iff_invRev i w).1 hw, ofWord_invRev w⟩
  · rintro ⟨w, hw, h⟩
    refine ⟨FreeGroup.invRev w, (isSigmaPositiveWord_iff_invRev i w).1 hw, ?_⟩
    rw [ofWord_invRev, h, inv_inv]

/-- An `i`-negative braid of `BraidGroup n` has a `σ`-negative image in `Braid.BraidGroup n`. -/
theorem IsSigmaNegativeAt.isSigmaNegative_artin {i : Fin (n - 1)} {β : BraidGroup n}
    (h : IsSigmaNegativeAt i β) : (artinEquiv n β).IsSigmaNegative := by
  have h1 := (isSigmaNegativeAt_iff_inv.1 h).isSigmaPositive_artin
  rwa [map_inv] at h1

/-- The generator `sigma i` is `i`-positive. -/
theorem isSigmaPositiveAt_sigma_self (i : Fin (n - 1)) : IsSigmaPositiveAt i (sigma i) :=
  ⟨[(i, true)], ⟨List.mem_singleton_self _, by simp, by simp⟩, by simp [ofWord]⟩

/-- **Property A.** An `i`-positive braid is not trivial. -/
theorem IsSigmaPositiveAt.ne_one {i : Fin (n - 1)} {β : BraidGroup n}
    (h : IsSigmaPositiveAt i β) : β ≠ 1 := by
  intro h1
  have h2 := h.isSigmaPositive_artin
  rw [h1, map_one] at h2
  exact Braid.BraidGroup.not_isSigmaPositive_one h2

/-- An `i`-negative braid is not trivial. -/
theorem IsSigmaNegativeAt.ne_one {i : Fin (n - 1)} {β : BraidGroup n}
    (h : IsSigmaNegativeAt i β) : β ≠ 1 := by
  intro h1
  exact (isSigmaNegativeAt_iff_inv.1 h).ne_one (by rw [h1, inv_one])

/-- No braid is `i`-positive and `j`-negative, whatever the indices `i` and `j`. -/
theorem IsSigmaPositiveAt.not_isSigmaNegativeAt {i j : Fin (n - 1)} {β : BraidGroup n}
    (h : IsSigmaPositiveAt i β) : ¬IsSigmaNegativeAt j β :=
  fun h' => h.isSigmaPositive_artin.not_isSigmaNegative h'.isSigmaNegative_artin

/-- A braid is `i`-positive for at most one index `i`. -/
theorem IsSigmaPositiveAt.index_unique {i j : Fin (n - 1)} {β : BraidGroup n}
    (hi : IsSigmaPositiveAt i β) (hj : IsSigmaPositiveAt j β) : i = j := by
  by_contra hne
  wlog hij : i < j generalizing i j
  · exact this hj hi (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hij) (Ne.symm hne))
  obtain ⟨u, ⟨hu1, hu2, hu3⟩, hu⟩ := hi
  obtain ⟨v, ⟨hv1, hv2, hv3⟩, hv⟩ := hj
  have hpos : IsSigmaPositiveAt i (ofWord n (FreeGroup.invRev v ++ u)) := by
    refine ⟨FreeGroup.invRev v ++ u, ⟨List.mem_append_right _ hu1, ?_, ?_⟩, rfl⟩
    · intro h
      rcases List.mem_append.1 h with h | h
      · rw [FreeGroup.invRev, List.mem_reverse, List.mem_map] at h
        obtain ⟨a, ha, h2⟩ := h
        have h3 := hv3 a ha
        have h4 : a.1 = i := congrArg Prod.fst h2
        rw [h4] at h3
        exact absurd h3 (not_le.2 hij)
      · exact hu2 h
    · intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · rw [FreeGroup.invRev, List.mem_reverse, List.mem_map] at ha
        obtain ⟨a', ha', rfl⟩ := ha
        exact le_trans hij.le (hv3 a' ha')
      · exact hu3 a ha
  refine hpos.ne_one ?_
  rw [SigmaWord.ofWord_append, ofWord_invRev, hu, hv, inv_mul_cancel]

/-- **Property C.** Every braid is trivial, `i`-positive for some index `i`, or `i`-negative
for some index `i`. -/
theorem eq_one_or_isSigmaPositiveAt_or_isSigmaNegativeAt (β : BraidGroup n) :
    β = 1 ∨ (∃ i : Fin (n - 1), IsSigmaPositiveAt i β) ∨
      ∃ i : Fin (n - 1), IsSigmaNegativeAt i β := by
  rcases Braid.BraidGroup.isSigmaPositive_or_isSigmaNegative_or_eq_one (artinEquiv n β) with
    h | h | h
  · obtain ⟨i, w, hw, hβ⟩ := h
    exact Or.inr (Or.inl ⟨i, isSigmaPositiveAt_iff_artin.2 ⟨w, hw, hβ⟩⟩)
  · obtain ⟨i, w, hw, hβ⟩ := h
    refine Or.inr (Or.inr ⟨i, isSigmaNegativeAt_iff_inv.2 (isSigmaPositiveAt_iff_artin.2
      ⟨w, hw, ?_⟩)⟩)
    rw [hβ, map_inv]
  · refine Or.inl ((artinEquiv n).injective ?_)
    rw [h, map_one]

/-! ### The Dehornoy cone and the Dehornoy ordering -/

/-- A braid of `BraidGroup n` lies in the Dehornoy cone exactly when its image in
`Braid.BraidGroup n` is `σ`-positive. -/
theorem mem_dehornoyCone_iff_artin {β : BraidGroup n} :
    β ∈ dehornoyCone n ↔ (artinEquiv n β).IsSigmaPositive := by
  constructor
  · rintro ⟨i, h⟩
    exact h.isSigmaPositive_artin
  · rintro ⟨i, w, hw, hβ⟩
    exact ⟨i, isSigmaPositiveAt_iff_artin.2 ⟨w, hw, hβ⟩⟩

/-- The Dehornoy ordering of `BraidGroup n` is the Dehornoy ordering of `Braid.BraidGroup n`,
carried over by the isomorphism `BraidGroup.artinEquiv`. -/
theorem dehornoyLT_iff_artin {β β' : BraidGroup n} :
    DehornoyLT β β' ↔ Braid.BraidGroup.DehornoyLT (artinEquiv n β) (artinEquiv n β') := by
  unfold DehornoyLT Braid.BraidGroup.DehornoyLT
  rw [Group.coneOrder_iff, mem_dehornoyCone_iff_artin, map_mul, map_inv]

/-- A braid lies in the Dehornoy cone exactly when it is larger than the trivial braid. -/
theorem mem_dehornoyCone_iff_dehornoyLT_one {β : BraidGroup n} :
    β ∈ dehornoyCone n ↔ DehornoyLT 1 β := by
  unfold DehornoyLT
  rw [Group.coneOrder_iff, inv_one, one_mul]

/-- **Dehornoy's theorem**: the Dehornoy cone is a positive cone of the braid group. It is
closed under multiplication, does not contain the trivial braid, contains no braid together with
its inverse, and contains every non-trivial braid or its inverse. -/
theorem isPositiveCone_dehornoyCone (n : ℕ) : Group.IsPositiveCone (dehornoyCone n) := by
  refine ⟨fun a ha b hb => ?_, fun h => ?_, fun g hg hg' => ?_, fun g => ?_⟩
  · rw [mem_dehornoyCone_iff_artin] at ha hb ⊢
    rw [map_mul]
    exact ha.mul hb
  · rw [mem_dehornoyCone_iff_artin, map_one] at h
    exact Braid.BraidGroup.not_isSigmaPositive_one h
  · rw [mem_dehornoyCone_iff_artin] at hg hg'
    rw [map_inv] at hg'
    exact hg.not_isSigmaNegative hg'
  · rcases Braid.BraidGroup.isSigmaPositive_or_isSigmaNegative_or_eq_one (artinEquiv n g) with
      h | h | h
    · exact Or.inr (Or.inl (mem_dehornoyCone_iff_artin.2 h))
    · refine Or.inr (Or.inr (mem_dehornoyCone_iff_artin.2 ?_))
      rw [map_inv]
      exact h
    · refine Or.inl ((artinEquiv n).injective ?_)
      rw [h, map_one]

/-- The Dehornoy ordering is irreflexive. -/
theorem dehornoyLT_irrefl (β : BraidGroup n) : ¬DehornoyLT β β := by
  rw [dehornoyLT_iff_artin]
  exact Braid.BraidGroup.dehornoyLT_irrefl _

/-- The Dehornoy ordering is transitive. -/
theorem DehornoyLT.trans {α β γ : BraidGroup n} (h : DehornoyLT α β) (h' : DehornoyLT β γ) :
    DehornoyLT α γ := by
  rw [dehornoyLT_iff_artin] at h h' ⊢
  exact Braid.BraidGroup.DehornoyLT.trans h h'

/-- Any two braids are comparable in the Dehornoy ordering. -/
theorem dehornoyLT_trichotomous (β β' : BraidGroup n) :
    DehornoyLT β β' ∨ β = β' ∨ DehornoyLT β' β := by
  rcases Braid.BraidGroup.dehornoyLT_trichotomous (artinEquiv n β) (artinEquiv n β') with
    h | h | h
  · exact Or.inl (dehornoyLT_iff_artin.2 h)
  · exact Or.inr (Or.inl ((artinEquiv n).injective h))
  · exact Or.inr (Or.inr (dehornoyLT_iff_artin.2 h))

/-- The Dehornoy ordering is invariant under multiplication on the left. -/
theorem dehornoyLT_mul_left_iff (α β β' : BraidGroup n) :
    DehornoyLT (α * β) (α * β') ↔ DehornoyLT β β' := by
  unfold DehornoyLT
  rw [Group.coneOrder_iff, Group.coneOrder_iff, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- The Dehornoy ordering is a strict total order. -/
theorem isStrictTotalOrder_dehornoyLT (n : ℕ) :
    IsStrictTotalOrder (BraidGroup n) DehornoyLT where
  irrefl := dehornoyLT_irrefl
  trans _ _ _ := DehornoyLT.trans
  trichotomous a b h1 h2 := by
    rcases dehornoyLT_trichotomous a b with h | h | h
    · exact absurd h h1
    · exact h
    · exact absurd h h2

/-- **Dehornoy's theorem**: the Dehornoy ordering is a left-ordering of the braid group. -/
theorem isLeftOrdering_dehornoyLT (n : ℕ) :
    Group.IsLeftOrdering (DehornoyLT : BraidGroup n → BraidGroup n → Prop) :=
  ⟨isStrictTotalOrder_dehornoyLT n, fun f _ _ h => (dehornoyLT_mul_left_iff f _ _).2 h⟩

end BraidGroup
