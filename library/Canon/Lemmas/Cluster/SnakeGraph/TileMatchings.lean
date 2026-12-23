/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.SnakeGraph.Tiles

/-!
# The perfect matchings of a snake as height vectors

The perfect matchings of the graph of a snake are the edge sets `ofHeight b d h` of the allowed
height vectors `h`.  The zero vector gives the minimal matching, and the symmetric difference with
it is the mod two boundary of the tiles of height one.

## Main results

* `Cluster.Snake.isMatching_ofHeight`, `IsMatching.eq_ofHeight`, `IsMatching.allowed`: the
  bijection.
* `Cluster.Snake.ofHeight_iff_min`: the symmetric difference with the minimal matching.
-/

namespace Cluster.Snake

variable {b : ℕ → Bool} {d : ℕ} {h : ℕ → Bool}

/-- The edge `2` of a tile in a height vector. -/
theorem ofHeight_two {j : ℕ} :
    ofHeight b d h j 2 ↔ j < d ∧ h j = true ∧ ¬ Joins b d h j := by
  rcases j with _ | j
  · simp [ofHeight, Owned]
  · cases e : b j <;> simp [ofHeight, Owned, inSide, e]

/-- The edge `3` of a tile in a height vector. -/
theorem ofHeight_three {j : ℕ} :
    ofHeight b d h j 3 ↔ j < d ∧ h j = false ∧ ¬ Joins b d h j := by
  rcases j with _ | j
  · simp [ofHeight, Owned]
  · cases e : b j <;> simp [ofHeight, Owned, inSide, e]

/-- The edge `0` of the first tile in a height vector. -/
theorem ofHeight_first_zero : ofHeight b d h 0 0 ↔ 0 < d ∧ h 0 = true := by
  simp [ofHeight, Owned]

/-- The edge `1` of the first tile in a height vector. -/
theorem ofHeight_first_one : ofHeight b d h 0 1 ↔ 0 < d ∧ h 0 = false := by
  simp [ofHeight, Owned]

/-- The edge `0` of a later tile in a height vector. -/
theorem ofHeight_succ_zero {j : ℕ} :
    ofHeight b d h (j + 1) 0 ↔ j + 1 < d ∧ b j = true ∧ h (j + 1) = true ∧ h j = true := by
  cases e : b j <;> simp +contextual [ofHeight, Owned, inSide, Joins, e]

/-- The edge `1` of a later tile in a height vector. -/
theorem ofHeight_succ_one {j : ℕ} :
    ofHeight b d h (j + 1) 1 ↔ j + 1 < d ∧ b j = false ∧ h (j + 1) = false ∧ h j = false := by
  cases e : b j <;> simp +contextual [ofHeight, Owned, inSide, Joins, e]

/-- The height vector read from a matching is allowed. -/
theorem IsMatching.allowed {E : ℕ → Fin 4 → Prop} (hE : IsMatching b d E) :
    Allowed b d (heightOf b E) := by
  intro j hj
  have h1 := (hE.edges (i := j) (by omega)).1
  rw [crossSide_iff_heightOf E j] at h1
  revert h1
  cases heightOf b E j <;> cases heightOf b E (j + 1) <;> cases b j <;> simp

/-- At the first tile a matching has one of the edges `0` and `1`. -/
theorem IsMatching.first {E : ℕ → Fin 4 → Prop} (hE : IsMatching b d E) (hd : 0 < d) :
    E 0 0 ↔ ¬ E 0 1 := by
  obtain ⟨⟨j, k⟩, ⟨e, hp⟩, hu⟩ := hE.2 0 hd 1
  rw [canon_first] at hp
  constructor
  · intro a c
    have := (hu (0, 0) ⟨a, (inc_first_iff (by trivial)).2 (Or.inl rfl)⟩).trans
      (hu (0, 1) ⟨c, (inc_first_iff (by trivial)).2 (Or.inr rfl)⟩).symm
    simp at this
  · intro c
    rcases (inc_first_iff (hE.1 j k e).2).1 hp with h | h <;> cases h
    · exact e
    · exact absurd e c

/-- **A matching is the edge set of its height vector.** -/
theorem IsMatching.eq_ofHeight {E : ℕ → Fin 4 → Prop} (hE : IsMatching b d E) :
    E = ofHeight b d (heightOf b E) := by
  funext j k
  refine propext ⟨fun e => ?_, fun e => ?_⟩
  all_goals
    have hj : j < d := by first | exact (hE.1 j k e).1 | exact e.1
    have ho : Owned b j k := by first | exact (hE.1 j k e).2 | exact e.2.1
    obtain ⟨h1, h2, h3⟩ := hE.edges hj
    have hc : E (j + 1) (crossSide b (j + 1)) ↔ Joins b d (heightOf b E) j := by
      refine ⟨fun a => ⟨(hE.1 _ _ a).1, ?_, h1 a⟩, fun a => ?_⟩
      · rw [(crossSide_iff_heightOf E j).1 a, h1 a]
      · exact (crossSide_iff_heightOf E j).2 (a.2.1.trans a.2.2)
    revert e
    fin_cases k
    · rcases j with _ | j
      · simp [ofHeight_first_zero, hE.first hj, heightOf, hj]
      · have hb : b j = true := by
          cases hb : b j <;> simp [Owned, inSide, hb] at ho ⊢
        have := crossSide_iff_heightOf (b := b) E j
        have h1 := (hE.edges (i := j) (by omega)).1
        simp [crossSide, hb] at this h1
        simp [ofHeight_succ_zero, hb, hj, this]
        first | exact fun a => ⟨a, h1 (this.2 a)⟩ | exact fun a _ => a
    · rcases j with _ | j
      · simp [ofHeight_first_one, heightOf, hj]
      · have hb : b j = false := by
          cases hb : b j <;> simp [Owned, inSide, hb] at ho ⊢
        have := crossSide_iff_heightOf (b := b) E j
        have h1 := (hE.edges (i := j) (by omega)).1
        simp [crossSide, hb] at this h1
        simp [ofHeight_succ_one, hb, hj, this]
        first | exact fun a => ⟨a, h1 (this.2 a)⟩ | exact fun a _ => a
    · simp +contextual [ofHeight_two, h2, hc, hj]
    · simp +contextual [ofHeight_three, h3, hc, hj]

/-- **An allowed height vector gives a matching.** -/
theorem isMatching_ofHeight (hA : Allowed b d h) : IsMatching b d (ofHeight b d h) := by
  refine ⟨fun j k e => ⟨e.1, e.2.1⟩, fun j hj k => ?_⟩
  obtain ⟨i, hi, hv⟩ := canon_cases (b := b) j k
  have hid : i < d := by omega
  rcases hv with hv | ⟨hv, hc⟩ | ⟨hv, hc⟩ | hv <;> rw [hv]
  · have a0 := hA i
    have a1 := hA (i + 1)
    refine existsUnique_of_exists_of_unique ?_ fun p q hp hq => ?_
    · have w : ∀ p : ℕ × Fin 4, ofHeight b d h p.1 p.2 → (p = (i, 2) ∨ p = (i, 3) ∨
          (b i = false ∧ (p = (i + 1, 3) ∨ (b (i + 1) = false ∧ p = (i + 2, 1)))) ∨
          (b i = true ∧ (p = (i + 1, 2) ∨ (b (i + 1) = true ∧ p = (i + 2, 0))))) →
          ∃ p : ℕ × Fin 4, ofHeight b d h p.1 p.2 ∧ Inc b p (i, 3) := fun p e hp =>
        ⟨p, e, (inc_three_iff e.2.1).2 hp⟩
      by_cases C : Joins b d h i
      · by_cases C' : Joins b d h (i + 1)
        · cases hb : b i with
          | false => exact w (i + 2, 1) (by
              simp [ofHeight_succ_one, Joins, hb] at C C' ⊢; grind) (by
              simp [Joins, hb] at C C' ⊢; grind)
          | true => exact w (i + 2, 0) (by
              simp [ofHeight_succ_zero, Joins, hb] at C C' ⊢; grind) (by
              simp [Joins, hb] at C C' ⊢; grind)
        · cases hb : b i with
          | false => exact w (i + 1, 3) (by
              simp [ofHeight_three, Joins, hb] at C C' ⊢; grind) (by simp [hb])
          | true => exact w (i + 1, 2) (by
              simp [ofHeight_two, Joins, hb] at C C' ⊢; grind) (by simp [hb])
      · cases hh : h i with
        | false => exact w (i, 3) (by simp [ofHeight_three, hid, hh, C]) (by simp)
        | true => exact w (i, 2) (by simp [ofHeight_two, hid, hh, C]) (by simp)
    · have hp' := (inc_three_iff hp.1.2.1).1 hp.2
      have hq' := (inc_three_iff hq.1.2.1).1 hq.2
      have hp := hp.1
      have hq := hq.1
      rcases hp' with rfl | rfl | ⟨x, rfl | ⟨y, rfl⟩⟩ | ⟨x, rfl | ⟨y, rfl⟩⟩ <;>
        rcases hq' with rfl | rfl | ⟨x', rfl | ⟨y', rfl⟩⟩ | ⟨x', rfl | ⟨y', rfl⟩⟩ <;>
        first
          | rfl
          | (simp only [ofHeight_two, ofHeight_three, ofHeight_succ_one, ofHeight_succ_zero,
              Joins] at hp hq; grind)
  · have a0 := hA i
    refine existsUnique_of_exists_of_unique ?_ fun p q hp hq => ?_
    · have w : ∀ p : ℕ × Fin 4, ofHeight b d h p.1 p.2 →
          (p = (i, 1) ∨ p = (i, 2) ∨ (b i = true ∧ p = (i + 1, 0))) →
          ∃ p : ℕ × Fin 4, ofHeight b d h p.1 p.2 ∧ Inc b p (i, 2) := fun p e hp =>
        ⟨p, e, (inc_two_iff hc e.2.1).2 hp⟩
      cases hh : h i with
      | false =>
        refine w (i, 1) ?_ (Or.inl rfl)
        rcases i with _ | i
        · simp [ofHeight_first_one, hid, hh]
        · have := hA i
          simp at hc
          simp [ofHeight_succ_one, hc, hh]
          grind
      | true =>
        by_cases C : Joins b d h i
        · exact w (i + 1, 0) (by simp [ofHeight_succ_zero, Joins, hh] at C ⊢; grind)
            (by simp [Joins, hh] at C ⊢; grind)
        · exact w (i, 2) (by simp [ofHeight_two, hid, hh, C]) (by simp)
    · have hp' := (inc_two_iff hc hp.1.2.1).1 hp.2
      have hq' := (inc_two_iff hc hq.1.2.1).1 hq.2
      have hp := hp.1
      have hq := hq.1
      rcases hp' with rfl | rfl | ⟨x, rfl⟩ <;> rcases hq' with rfl | rfl | ⟨x', rfl⟩ <;>
        first
          | rfl
          | (rcases i with _ | i <;> simp only [ofHeight_two, ofHeight_succ_one,
              ofHeight_succ_zero, ofHeight_first_one, Joins] at hp hq <;> grind)
  · have a0 := hA i
    refine existsUnique_of_exists_of_unique ?_ fun p q hp hq => ?_
    · have w : ∀ p : ℕ × Fin 4, ofHeight b d h p.1 p.2 →
          (p = (i, 0) ∨ p = (i, 3) ∨ (b i = false ∧ p = (i + 1, 1))) →
          ∃ p : ℕ × Fin 4, ofHeight b d h p.1 p.2 ∧ Inc b p (i, 0) := fun p e hp =>
        ⟨p, e, (inc_zero_iff hc e.2.1).2 hp⟩
      cases hh : h i with
      | true =>
        refine w (i, 0) ?_ (Or.inl rfl)
        rcases i with _ | i
        · simp [ofHeight_first_zero, hid, hh]
        · have := hA i
          simp at hc
          simp [ofHeight_succ_zero, hc, hh]
          grind
      | false =>
        by_cases C : Joins b d h i
        · exact w (i + 1, 1) (by simp [ofHeight_succ_one, Joins, hh] at C ⊢; grind)
            (by simp [Joins, hh] at C ⊢; grind)
        · exact w (i, 3) (by simp [ofHeight_three, hid, hh, C]) (by simp)
    · have hp' := (inc_zero_iff hc hp.1.2.1).1 hp.2
      have hq' := (inc_zero_iff hc hq.1.2.1).1 hq.2
      have hp := hp.1
      have hq := hq.1
      rcases hp' with rfl | rfl | ⟨x, rfl⟩ <;> rcases hq' with rfl | rfl | ⟨x', rfl⟩ <;>
        first
          | rfl
          | (rcases i with _ | i <;> simp only [ofHeight_three, ofHeight_succ_one,
              ofHeight_succ_zero, ofHeight_first_zero, Joins] at hp hq <;> grind)
  · have hd : 0 < d := by omega
    refine existsUnique_of_exists_of_unique ?_ fun p q hp hq => ?_
    · cases hh : h 0 with
      | false => exact ⟨(0, 1), by simp [ofHeight_first_one, hd, hh],
          (inc_first_iff (by trivial)).2 (Or.inr rfl)⟩
      | true => exact ⟨(0, 0), by simp [ofHeight_first_zero, hd, hh],
          (inc_first_iff (by trivial)).2 (Or.inl rfl)⟩
    · have hp' := (inc_first_iff hp.1.2.1).1 hp.2
      have hq' := (inc_first_iff hq.1.2.1).1 hq.2
      have hp := hp.1
      have hq := hq.1
      rcases hp' with rfl | rfl <;> rcases hq' with rfl | rfl <;>
        first | rfl | simp_all [ofHeight_first_one, ofHeight_first_zero]

/-- A height vector is read back from its edge set. -/
theorem heightOf_ofHeight (hA : Allowed b d h) {j : ℕ} (hj : j < d) :
    heightOf b (ofHeight b d h) j = h j := by
  rcases j with _ | j
  · cases hh : h 0 <;> simp [heightOf, ofHeight_first_one, hj, hh]
  · have := hA j hj
    cases hb : b j <;> cases hh : h (j + 1) <;>
      simp [heightOf, hb, ofHeight_succ_one, ofHeight_succ_zero, hj, hh] at this ⊢ <;> grind

/-- Height vectors that agree below `d` have the same edges. -/
theorem ofHeight_congr {h' : ℕ → Bool} (e : ∀ j < d, h j = h' j) :
    ofHeight b d h = ofHeight b d h' := by
  funext j k
  by_cases hj : j < d
  · have hJ : ∀ i, Joins b d h i ↔ Joins b d h' i := fun i => by
      simp only [Joins]
      refine and_congr_right fun hi => ?_
      rw [e i (by omega), e (i + 1) hi]
    simp only [ofHeight, hJ, e j hj, e 0 (by omega)]
  · simp [ofHeight, hj]

/-- The shared edge of the tile `j` with the next. -/
def outSide (b : ℕ → Bool) (j : ℕ) : Fin 4 :=
  bif b j then 2 else 3

/-- The constant false vector is allowed. -/
theorem allowed_false : Allowed b d fun _ => false := fun _ _ => Or.inl rfl

/-- **The symmetric difference with the minimal matching**: an edge is in both or in neither of
the two matchings if an even number of its tiles have height one. -/
theorem ofHeight_iff_min (hA : Allowed b d h) {j : ℕ} {k : Fin 4} (hj : j < d)
    (ho : Owned b j k) :
    (ofHeight b d h j k ↔ ofHeight b d (fun _ => false) j k) ↔
      (h j = true ↔ k = outSide b j ∧ j + 1 < d ∧ h (j + 1) = true) := by
  have a0 := hA j
  fin_cases k
  · rcases j with _ | j
    · cases e : b 0 <;> simp [ofHeight_first_zero, outSide, e, hj]
    · have := hA j
      cases e : b j <;> cases e' : b (j + 1) <;>
        simp_all [ofHeight_succ_zero, outSide, Owned, inSide]
      all_goals grind
  · rcases j with _ | j
    · cases e : b 0 <;> simp [ofHeight_first_one, outSide, e, hj]
    · have := hA j
      cases e : b j <;> cases e' : b (j + 1) <;>
        simp_all [ofHeight_succ_one, outSide, Owned, inSide]
      all_goals grind
  · cases e : b j <;> simp [ofHeight_two, outSide, e, hj, Joins] <;> grind
  · cases e : b j <;> simp [ofHeight_three, outSide, e, hj, Joins] <;> grind

/-- The minimal matching is the only one with the edge `1` of the first tile and without shared
edges. -/
theorem IsMatching.eq_min {E : ℕ → Fin 4 → Prop} (hE : IsMatching b d E) (h1 : E 0 1)
    (hs : ∀ j, j + 1 < d → ¬ E j (outSide b j)) :
    E = ofHeight b d fun _ => false := by
  have key : ∀ j < d, heightOf b E j = false := by
    intro j
    induction j with
    | zero => simp [heightOf, h1]
    | succ j ih =>
      intro hj
      have hf := ih (by omega)
      have hA := hE.allowed j hj
      have hs' := hs j hj
      rw [hE.eq_ofHeight] at hs'
      have hj' : j < d := by omega
      cases e : b j <;> simp_all [outSide, ofHeight_two, ofHeight_three, Joins]
  rw [hE.eq_ofHeight, ofHeight_congr key]

/-- The minimal matching contains the edge `1` of the first tile and no shared edge. -/
theorem min_spec (hd : 0 < d) : ofHeight b d (fun _ => false) 0 1 ∧
    ∀ j, j + 1 < d → ¬ ofHeight b d (fun _ => false) j (outSide b j) := by
  refine ⟨by simp [ofHeight_first_one, hd], fun j hj => ?_⟩
  cases e : b j <;> simp [outSide, e, ofHeight_two, ofHeight_three, Joins, hj]

end Cluster.Snake
