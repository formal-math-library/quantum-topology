import Canon.CobordismLow.DimensionOne.Proofs.Lists.Pairing
import Mathlib.Data.Finset.Max

/-!
# Components are degeneracies of their cores

A map of levels is determined by its map of slabs.  Counting the slabs with a turn up to each
level gives a surjection of levels along which a component, up to its names, is the only piece of
its core.

## Main definitions

* `Lists.usedMap k T`: the number of slabs of `T` up to each level.

## Main results

* `Lists.pieces_usedMap`: the component comes from its core.
-/

namespace CobordismLow.DimensionOne.Lists

variable {α : Type*} {k k' : ℕ}

/-- Maps of levels with the same map of inner slabs are equal. -/
theorem orderHom_ext_slabMap {θ η : Fin (k' + 1) →o Fin (k + 1)}
    (h : ∀ s, 1 ≤ s → s ≤ k → slabMap θ s = slabMap η s) : θ = η := by
  refine OrderHom.ext _ _ (funext fun j => Fin.ext ?_)
  have hθ := (θ j).isLt
  have hη := (η j).isLt
  rcases lt_trichotomy (θ j : ℕ) (η j) with hlt | heq | hgt
  · have h' := (lt_slabMap_iff θ (η j) j).2 hlt
    rw [h _ (by omega) (by omega), lt_slabMap_iff] at h'
    omega
  · exact heq
  · have h' := (lt_slabMap_iff η (θ j) j).2 hgt
    rw [← h _ (by omega) (by omega), lt_slabMap_iff] at h'
    omega

/-! ### The counting map of a set of slabs -/

/-- The number of slabs of a set up to each level. -/
def usedMap (k : ℕ) (T : Finset ℕ) : Fin (k + 1) →o Fin (T.card + 1) :=
  ⟨fun j ↦ ⟨(T.filter (· ≤ (j : ℕ))).card, Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩,
    fun _ _ h ↦ Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ hz ↦ hz.trans h)⟩

/-- The counting map of a set of inner slabs is surjective. -/
theorem usedMap_surjective {T : Finset ℕ} (hT : T ⊆ Finset.Icc 1 k) :
    Function.Surjective (usedMap k T) := by
  rintro ⟨i, hi⟩
  induction i with
  | zero =>
    refine ⟨0, Fin.ext (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun s hs h ↦ ?_))⟩
    have := (Finset.mem_Icc.1 (hT hs)).1
    have : s ≤ 0 := h
    omega
  | succ i ih =>
    obtain ⟨j, hj⟩ := ih (by omega)
    have hj' : (T.filter (· ≤ (j : ℕ))).card = i := congrArg Fin.val hj
    have hne : (T.filter fun s ↦ ¬ s ≤ (j : ℕ)).Nonempty := by
      rw [← Finset.card_pos]
      have := Finset.card_filter_add_card_filter_not (s := T) (fun s ↦ s ≤ (j : ℕ))
      omega
    obtain ⟨hxT, hxj⟩ := Finset.mem_filter.1 ((T.filter fun s ↦ ¬ s ≤ (j : ℕ)).min'_mem hne)
    set x := (T.filter fun s ↦ ¬ s ≤ (j : ℕ)).min' hne
    refine ⟨⟨x, by have := (Finset.mem_Icc.1 (hT hxT)).2; omega⟩, Fin.ext ?_⟩
    have : T.filter (· ≤ x) = insert x (T.filter (· ≤ (j : ℕ))) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert]
      refine ⟨fun hz ↦ ?_, ?_⟩
      · by_cases hzj : z ≤ (j : ℕ)
        · exact Or.inr ⟨hz.1, hzj⟩
        · exact Or.inl (le_antisymm hz.2
            (Finset.min'_le _ z (Finset.mem_filter.2 ⟨hz.1, hzj⟩)))
      · rintro (rfl | hz)
        · exact ⟨hxT, le_rfl⟩
        · exact ⟨hz.1, hz.2.trans (by omega)⟩
    show (T.filter (· ≤ x)).card = i + 1
    rw [this, Finset.card_insert_of_notMem
      (fun h : x ∈ T.filter (fun z ↦ z ≤ (j : ℕ)) ↦ hxj (Finset.mem_filter.1 h).2), hj']

/-- The slab of a place is the slab with that place. -/
theorem slabMap_usedMap {t : List ℕ} {s : ℕ} (hs : s ∈ t) (hsk : s ≤ k) :
    slabMap (usedMap k t.toFinset) (rank t s) = s := by
  have key : ∀ j : Fin (k + 1),
      (j : ℕ) < slabMap (usedMap k t.toFinset) (rank t s) ↔ (j : ℕ) < s := by
    intro j
    rw [lt_slabMap_iff]
    constructor
    · intro h
      by_contra hj
      exact absurd (rank_mono t (not_lt.1 hj)) (not_le.2 h)
    · exact fun h => rank_lt_rank hs h
  have hle := slabMap_le (usedMap k t.toFinset) (rank t s)
  rcases lt_trichotomy (slabMap (usedMap k t.toFinset) (rank t s)) s with hlt | heq | hgt
  · exact absurd ((key ⟨slabMap (usedMap k t.toFinset) (rank t s), by omega⟩).2 hlt) (lt_irrefl _)
  · exact heq
  · exact absurd ((key ⟨s, by omega⟩).1 hgt) (lt_irrefl _)

/-- The slabs of a component are those of its core seen by the counting map. -/
theorem map_slabMap_usedMap {l : List (Crossing k α)} (hl : IsList l) :
    (core l).2.map (slabMap (usedMap k (turns l).toFinset)) = turns l := by
  refine (List.map_map.trans (List.map_congr_left fun s hs => ?_)).trans (List.map_id _)
  exact slabMap_usedMap hs ((shape_eq_word hl).1.mem_bounds hs).2

/-- The counting map of a component is surjective. -/
theorem usedMap_turns_surjective {l : List (Crossing k α)} (hl : IsList l) :
    Function.Surjective (usedMap k (turns l).toFinset) :=
  usedMap_surjective fun _ hs =>
    Finset.mem_Icc.2 ((shape_eq_word hl).1.mem_bounds (List.mem_toFinset.1 hs))

/-- Up to names, a component is the only piece of its core along the counting map. -/
theorem pieces_usedMap {l : List (Crossing k α)} (hl : IsList l) :
    pieces (usedMap k (turns l).toFinset) (word (turns l).toFinset.card (startsUp l) (core l).2) =
      [shape l] := by
  obtain ⟨hz, hshape⟩ := shape_eq_word hl
  have hzc : Zigzag (turns l).toFinset.card (startsUp l) _ (core l).2 := (isCoreWord_core hl).1
  have hpull : pullSeq (usedMap k (turns l).toFinset)
      (word (turns l).toFinset.card (startsUp l) (core l).2) = word k (startsUp l) (turns l) := by
    rw [word, pullSeq_expand]
    · simp only [path, List.map_cons, List.map_append, List.map_nil, slabMap_startSlab,
        slabMap_finish, map_slabMap_usedMap hl]
      rfl
    · intro s hs
      simp only [path, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
        or_false] at hs
      rcases hs with rfl | hs | rfl
      · cases startsUp l <;> simp [startSlab]
      · have := (hzc.mem_bounds hs).2
        omega
      · exact finish_le _ _ _
  rw [pieces, hpull, hshape, word, path]
  exact split_expand (by cases startsUp l <;> simp [startSlab]) hz

end CobordismLow.DimensionOne.Lists
