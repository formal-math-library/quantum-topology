import Canon.Braid.Homological.PairConfig

/-!
# Neighbourhoods of the ends of the configuration space of pairs

Let `C` be the space of unordered pairs of distinct unmarked points of the closed unit disc with
a finite set `P` of marked points.  A pair approaches an end of `C` when one of its points
approaches a marked point or when its two points approach each other.  This file defines, for a
scale `δ` and an inner radius `r`, an open neighbourhood `Braid.PairConfig.badSet P r δ` of these
ends as a union of three kinds of pieces, each of which is invariant under a family of rotations:

* `Braid.PairConfig.nearOne P p δ`: one point at distance less than `δ` from the marked point
  `p`, the other at distance more than `δ` from `p`;
* `Braid.PairConfig.nearBoth P p δ`: both points at distance less than `2 δ` from `p`;
* `Braid.PairConfig.nearDiag P r δ`: the two points at distance less than `δ` from each other,
  their midpoint at distance more than `3 δ / 2` from every marked point and at distance less
  than `r` from the origin.

The relative homology of the covering space `Braid.LKCover P` modulo the preimages of these sets
is where the classes of forks live.

## Main statements

* `Braid.PairConfig.mk_mem_badSet_of_norm_sub_lt`: a pair with a point at distance less than `δ`
  from a marked point belongs to `badSet P r δ`.
* `Braid.PairConfig.mk_mem_badSet_of_norm_sub_lt_of_norm_lt`: so does a pair of points at
  distance less than `δ` from each other whose midpoint has norm less than `r`.
* `Braid.PairConfig.exists_of_mk_mem_badSet`: conversely a member of `badSet P r δ` has a point
  at distance less than `2 δ` from a marked point, or its points are at distance less than `δ`
  and their midpoint has norm less than `r`.
* `Braid.PairConfig.badSet_mono`: the sets grow with `δ`.
-/

open Metric

namespace Braid

variable (P : Finset (Metric.ball (0 : ℂ) 1))

/-- The exchange of the two entries of an ordered pair of distinct unmarked points. -/
def orderedConfigSwap (w : orderedConfig P) : orderedConfig P :=
  ⟨Prod.swap w.1, w.2.2.1, w.2.1, fun h => w.2.2.2 h.symm⟩

/-- The exchange of the two entries of an ordered pair is continuous. -/
theorem continuous_orderedConfigSwap : Continuous (orderedConfigSwap P) :=
  Continuous.subtype_mk (continuous_swap.comp continuous_subtype_val) _

/-- An ordered pair and the pair with the entries exchanged give the same unordered pair. -/
theorem mk_orderedConfigSwap (w : orderedConfig P) :
    Quotient.mk (swapSetoid P) (orderedConfigSwap P w) = Quotient.mk (swapSetoid P) w :=
  Quotient.sound (Or.inr rfl)

/-- Two ordered pairs give the same unordered pair exactly when they are equal or exchanged. -/
theorem mk_eq_mk_iff (w w' : orderedConfig P) :
    Quotient.mk (swapSetoid P) w = Quotient.mk (swapSetoid P) w' ↔
      w = w' ∨ w = orderedConfigSwap P w' := by
  rw [Quotient.eq]
  constructor
  · rintro (h | h)
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  · rintro (h | h)
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val h)

namespace PairConfig

/-- The set of unordered pairs that have an ordering in a given set of ordered pairs. -/
def ofOrdered (S : Set (orderedConfig P)) : Set (PairConfig P) :=
  Quotient.mk (swapSetoid P) '' S

variable {P}

/-- An unordered pair belongs to `ofOrdered P S` exactly when one of its two orderings belongs to
`S`. -/
theorem mk_mem_ofOrdered {S : Set (orderedConfig P)} {w : orderedConfig P} :
    Quotient.mk (swapSetoid P) w ∈ ofOrdered P S ↔ w ∈ S ∨ orderedConfigSwap P w ∈ S := by
  constructor
  · rintro ⟨w', hw', h⟩
    rcases (mk_eq_mk_iff P w' w).1 h with h' | h'
    · exact Or.inl (h' ▸ hw')
    · exact Or.inr (h' ▸ hw')
  · rintro (h | h)
    · exact ⟨w, h, rfl⟩
    · exact ⟨_, h, mk_orderedConfigSwap P w⟩

/-- The set of unordered pairs with an ordering in an open set of ordered pairs is open. -/
theorem isOpen_ofOrdered {S : Set (orderedConfig P)} (hS : IsOpen S) :
    IsOpen (ofOrdered P S) := by
  have hq : Topology.IsQuotientMap
      (Quotient.mk (swapSetoid P) : orderedConfig P → PairConfig P) :=
    isQuotientMap_quotient_mk'
  refine hq.isOpen_preimage.1 ?_
  have h : Quotient.mk (swapSetoid P) ⁻¹' ofOrdered P S = S ∪ orderedConfigSwap P ⁻¹' S := by
    ext w
    exact mk_mem_ofOrdered
  rw [h]
  exact hS.union (hS.preimage (continuous_orderedConfigSwap P))

variable (P)

/-- The pairs with one point at distance less than `δ` from `p` and the other point at distance
more than `δ` from `p`. -/
def nearOne (p : ℂ) (δ : ℝ) : Set (PairConfig P) :=
  ofOrdered P {w | ‖(w.1.1 : ℂ) - p‖ < δ ∧ δ < ‖(w.1.2 : ℂ) - p‖}

/-- The pairs with both points at distance less than `2 δ` from `p`. -/
def nearBoth (p : ℂ) (δ : ℝ) : Set (PairConfig P) :=
  ofOrdered P {w | ‖(w.1.1 : ℂ) - p‖ < 2 * δ ∧ ‖(w.1.2 : ℂ) - p‖ < 2 * δ}

/-- The pairs of points at distance less than `δ` from each other whose midpoint is at distance
more than `3 δ / 2` from every marked point and at distance less than `r` from the origin. -/
def nearDiag (r δ : ℝ) : Set (PairConfig P) :=
  ofOrdered P {w | ‖(w.1.1 : ℂ) - (w.1.2 : ℂ)‖ < δ ∧
    (∀ p ∈ P, 3 * δ / 2 < ‖((w.1.1 : ℂ) + (w.1.2 : ℂ)) / 2 - (p : ℂ)‖) ∧
    ‖((w.1.1 : ℂ) + (w.1.2 : ℂ)) / 2‖ < r}

/-- The neighbourhood of the ends of the configuration space at the scale `δ`, with inner radius
`r`: the pairs with one point within `δ` of a marked point and the other farther than `δ` from
it, the pairs with both points within `2 δ` of one marked point, and the pairs of points within
`δ` of each other whose midpoint is farther than `3 δ / 2` from the marked points and within `r`
of the origin. -/
def badSet (r δ : ℝ) : Set (PairConfig P) :=
  (⋃ p ∈ P, nearOne P (p : ℂ) δ) ∪ (⋃ p ∈ P, nearBoth P (p : ℂ) δ) ∪ nearDiag P r δ

/-- The set `nearOne P p δ` is open. -/
theorem isOpen_nearOne (p : ℂ) (δ : ℝ) : IsOpen (nearOne P p δ) := by
  refine isOpen_ofOrdered ?_
  have h1 : Continuous fun w : orderedConfig P => ‖(w.1.1 : ℂ) - p‖ := by fun_prop
  have h2 : Continuous fun w : orderedConfig P => ‖(w.1.2 : ℂ) - p‖ := by fun_prop
  exact (isOpen_lt h1 continuous_const).inter (isOpen_lt continuous_const h2)

/-- The set `nearBoth P p δ` is open. -/
theorem isOpen_nearBoth (p : ℂ) (δ : ℝ) : IsOpen (nearBoth P p δ) := by
  refine isOpen_ofOrdered ?_
  have h1 : Continuous fun w : orderedConfig P => ‖(w.1.1 : ℂ) - p‖ := by fun_prop
  have h2 : Continuous fun w : orderedConfig P => ‖(w.1.2 : ℂ) - p‖ := by fun_prop
  exact (isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)

/-- The set `nearDiag P r δ` is open. -/
theorem isOpen_nearDiag (r δ : ℝ) : IsOpen (nearDiag P r δ) := by
  refine isOpen_ofOrdered ?_
  have h1 : Continuous fun w : orderedConfig P => ‖(w.1.1 : ℂ) - (w.1.2 : ℂ)‖ := by fun_prop
  have h3 : Continuous fun w : orderedConfig P => ‖((w.1.1 : ℂ) + (w.1.2 : ℂ)) / 2‖ := by
    fun_prop
  have h2 : IsOpen {w : orderedConfig P |
      ∀ p ∈ P, 3 * δ / 2 < ‖((w.1.1 : ℂ) + (w.1.2 : ℂ)) / 2 - (p : ℂ)‖} := by
    have : {w : orderedConfig P |
        ∀ p ∈ P, 3 * δ / 2 < ‖((w.1.1 : ℂ) + (w.1.2 : ℂ)) / 2 - (p : ℂ)‖} =
        ⋂ p ∈ P, {w : orderedConfig P |
          3 * δ / 2 < ‖((w.1.1 : ℂ) + (w.1.2 : ℂ)) / 2 - (p : ℂ)‖} := by
      ext w
      simp
    rw [this]
    refine isOpen_biInter_finset fun p _ => ?_
    have h4 : Continuous fun w : orderedConfig P =>
        ‖((w.1.1 : ℂ) + (w.1.2 : ℂ)) / 2 - (p : ℂ)‖ := by fun_prop
    exact isOpen_lt continuous_const h4
  exact (isOpen_lt h1 continuous_const).inter (h2.inter (isOpen_lt h3 continuous_const))

variable {P}

/-- An unordered pair belongs to `nearOne P p δ` exactly when one of its points is at distance less
than `δ` from `p` and the other at distance more than `δ` from `p`. -/
theorem mk_mem_nearOne_iff {p : ℂ} {δ : ℝ} {w : orderedConfig P} :
    Quotient.mk (swapSetoid P) w ∈ nearOne P p δ ↔
      (‖(w.1.1 : ℂ) - p‖ < δ ∧ δ < ‖(w.1.2 : ℂ) - p‖) ∨
        (‖(w.1.2 : ℂ) - p‖ < δ ∧ δ < ‖(w.1.1 : ℂ) - p‖) :=
  mk_mem_ofOrdered

/-- An unordered pair belongs to `nearBoth P p δ` exactly when both its points are at distance less
than `2 * δ` from `p`. -/
theorem mk_mem_nearBoth_iff {p : ℂ} {δ : ℝ} {w : orderedConfig P} :
    Quotient.mk (swapSetoid P) w ∈ nearBoth P p δ ↔
      ‖(w.1.1 : ℂ) - p‖ < 2 * δ ∧ ‖(w.1.2 : ℂ) - p‖ < 2 * δ := by
  refine mk_mem_ofOrdered.trans ⟨?_, fun h => Or.inl h⟩
  rintro (h | h)
  · exact h
  · exact ⟨h.2, h.1⟩

/-- An unordered pair belongs to `nearDiag P r δ` exactly when its points are at distance less than
`δ` from each other and their midpoint is at distance more than `3 * δ / 2` from every marked point
and at distance less than `r` from the origin. -/
theorem mk_mem_nearDiag_iff {r δ : ℝ} {w : orderedConfig P} :
    Quotient.mk (swapSetoid P) w ∈ nearDiag P r δ ↔
      ‖(w.1.1 : ℂ) - (w.1.2 : ℂ)‖ < δ ∧
        (∀ p ∈ P, 3 * δ / 2 < ‖((w.1.1 : ℂ) + (w.1.2 : ℂ)) / 2 - (p : ℂ)‖) ∧
        ‖((w.1.1 : ℂ) + (w.1.2 : ℂ)) / 2‖ < r := by
  refine mk_mem_ofOrdered.trans ⟨?_, fun h => Or.inl h⟩
  rintro (h | h)
  · exact h
  · obtain ⟨h1, h2, h3⟩ := h
    refine ⟨?_, fun p hp => ?_, ?_⟩
    · rw [norm_sub_rev]; exact h1
    · rw [add_comm]; exact h2 p hp
    · rw [add_comm]; exact h3

/-- An unordered pair belongs to `badSet P r δ` exactly when it belongs to `nearOne P p δ` or to
`nearBoth P p δ` for some marked point `p`, or to `nearDiag P r δ`. -/
theorem mk_mem_badSet_iff {r δ : ℝ} {w : orderedConfig P} :
    Quotient.mk (swapSetoid P) w ∈ badSet P r δ ↔
      (∃ p ∈ P, Quotient.mk (swapSetoid P) w ∈ nearOne P (p : ℂ) δ) ∨
        (∃ p ∈ P, Quotient.mk (swapSetoid P) w ∈ nearBoth P (p : ℂ) δ) ∨
        Quotient.mk (swapSetoid P) w ∈ nearDiag P r δ := by
  constructor
  · rintro ((h | h) | h)
    · obtain ⟨p, hp, h⟩ := Set.mem_iUnion₂.1 h
      exact Or.inl ⟨p, hp, h⟩
    · obtain ⟨p, hp, h⟩ := Set.mem_iUnion₂.1 h
      exact Or.inr (Or.inl ⟨p, hp, h⟩)
    · exact Or.inr (Or.inr h)
  · rintro (⟨p, hp, h⟩ | ⟨p, hp, h⟩ | h)
    · exact Or.inl (Or.inl (Set.mem_iUnion₂.2 ⟨p, hp, h⟩))
    · exact Or.inl (Or.inr (Set.mem_iUnion₂.2 ⟨p, hp, h⟩))
    · exact Or.inr h

/-- A pair with a point at distance less than `δ` from a marked point is in `badSet P r δ`. -/
theorem mk_mem_badSet_of_norm_sub_lt {r δ : ℝ} {w : orderedConfig P}
    {p : Metric.ball (0 : ℂ) 1} (hp : p ∈ P)
    (h : ‖(w.1.1 : ℂ) - (p : ℂ)‖ < δ ∨ ‖(w.1.2 : ℂ) - (p : ℂ)‖ < δ) :
    Quotient.mk (swapSetoid P) w ∈ badSet P r δ := by
  rw [mk_mem_badSet_iff]
  have hδ : 0 < δ := by
    rcases h with h | h
    · exact lt_of_le_of_lt (norm_nonneg _) h
    · exact lt_of_le_of_lt (norm_nonneg _) h
  rcases h with h | h
  · by_cases h' : δ < ‖(w.1.2 : ℂ) - (p : ℂ)‖
    · exact Or.inl ⟨p, hp, mk_mem_nearOne_iff.2 (Or.inl ⟨h, h'⟩)⟩
    · exact Or.inr (Or.inl ⟨p, hp, mk_mem_nearBoth_iff.2
        ⟨(lt_add_of_lt_of_nonneg h hδ.le).trans_eq (two_mul _).symm,
        (lt_add_of_le_of_pos (not_lt.1 h') hδ).trans_eq (two_mul _).symm⟩⟩)
  · by_cases h' : δ < ‖(w.1.1 : ℂ) - (p : ℂ)‖
    · exact Or.inl ⟨p, hp, mk_mem_nearOne_iff.2 (Or.inr ⟨h, h'⟩)⟩
    · exact Or.inr (Or.inl ⟨p, hp, mk_mem_nearBoth_iff.2
        ⟨(lt_add_of_le_of_pos (not_lt.1 h') hδ).trans_eq (two_mul _).symm,
        (lt_add_of_lt_of_nonneg h hδ.le).trans_eq (two_mul _).symm⟩⟩)

/-- A pair of points at distance less than `δ` from each other whose midpoint has norm less than
`r` is in `badSet P r δ`. -/
theorem mk_mem_badSet_of_norm_sub_lt_of_norm_lt {r δ : ℝ} {w : orderedConfig P}
    (h : ‖(w.1.1 : ℂ) - (w.1.2 : ℂ)‖ < δ) (hr : ‖((w.1.1 : ℂ) + (w.1.2 : ℂ)) / 2‖ < r) :
    Quotient.mk (swapSetoid P) w ∈ badSet P r δ := by
  rw [mk_mem_badSet_iff]
  by_cases hfar : ∀ p ∈ P, 3 * δ / 2 < ‖((w.1.1 : ℂ) + (w.1.2 : ℂ)) / 2 - (p : ℂ)‖
  · exact Or.inr (Or.inr (mk_mem_nearDiag_iff.2 ⟨h, hfar, hr⟩))
  · push Not at hfar
    obtain ⟨p, hp, hp'⟩ := hfar
    refine Or.inr (Or.inl ⟨p, hp, mk_mem_nearBoth_iff.2 ⟨?_, ?_⟩⟩)
    · have e : (w.1.1 : ℂ) - (p : ℂ) =
          (((w.1.1 : ℂ) + (w.1.2 : ℂ)) / 2 - (p : ℂ)) + ((w.1.1 : ℂ) - (w.1.2 : ℂ)) / 2 := by
        ring
      have h2 : ‖((w.1.1 : ℂ) - (w.1.2 : ℂ)) / 2‖ = ‖(w.1.1 : ℂ) - (w.1.2 : ℂ)‖ / 2 := by
        rw [norm_div]; norm_num
      calc ‖(w.1.1 : ℂ) - (p : ℂ)‖ ≤ _ + _ := by rw [e]; exact norm_add_le _ _
        _ < 2 * δ := by rw [h2]; linarith
    · have e : (w.1.2 : ℂ) - (p : ℂ) =
          (((w.1.1 : ℂ) + (w.1.2 : ℂ)) / 2 - (p : ℂ)) - ((w.1.1 : ℂ) - (w.1.2 : ℂ)) / 2 := by
        ring
      have h2 : ‖((w.1.1 : ℂ) - (w.1.2 : ℂ)) / 2‖ = ‖(w.1.1 : ℂ) - (w.1.2 : ℂ)‖ / 2 := by
        rw [norm_div]; norm_num
      calc ‖(w.1.2 : ℂ) - (p : ℂ)‖ ≤ _ + _ := by rw [e]; exact norm_sub_le _ _
        _ < 2 * δ := by rw [h2]; linarith

/-- A member of `badSet P r δ` has a point at distance less than `2 δ` from a marked point, or
its points are at distance less than `δ` from each other and their midpoint has norm less than
`r`. -/
theorem exists_of_mk_mem_badSet {r δ : ℝ} {w : orderedConfig P}
    (h : Quotient.mk (swapSetoid P) w ∈ badSet P r δ) :
    (∃ p ∈ P, ‖(w.1.1 : ℂ) - (p : ℂ)‖ < 2 * δ ∨ ‖(w.1.2 : ℂ) - (p : ℂ)‖ < 2 * δ) ∨
      (‖(w.1.1 : ℂ) - (w.1.2 : ℂ)‖ < δ ∧ ‖((w.1.1 : ℂ) + (w.1.2 : ℂ)) / 2‖ < r) := by
  rcases mk_mem_badSet_iff.1 h with ⟨p, hp, h⟩ | ⟨p, hp, h⟩ | h
  · refine Or.inl ⟨p, hp, ?_⟩
    rcases mk_mem_nearOne_iff.1 h with h | h
    · exact Or.inl (by linarith [h.1, norm_nonneg ((w.1.1 : ℂ) - (p : ℂ))])
    · exact Or.inr (by linarith [h.1, norm_nonneg ((w.1.2 : ℂ) - (p : ℂ))])
  · exact Or.inl ⟨p, hp, Or.inl (mk_mem_nearBoth_iff.1 h).1⟩
  · exact Or.inr ⟨(mk_mem_nearDiag_iff.1 h).1, (mk_mem_nearDiag_iff.1 h).2.2⟩

/-- The neighbourhoods of the ends grow with the scale. -/
theorem badSet_mono (r : ℝ) {δ δ' : ℝ} (h : δ ≤ δ') : badSet P r δ ⊆ badSet P r δ' := by
  intro c
  induction c using Quotient.inductionOn with
  | _ w =>
    intro hc
    rcases mk_mem_badSet_iff.1 hc with ⟨p, hp, h1⟩ | ⟨p, hp, h1⟩ | h1
    · rcases mk_mem_nearOne_iff.1 h1 with h1 | h1
      · exact mk_mem_badSet_of_norm_sub_lt hp (Or.inl (lt_of_lt_of_le h1.1 h))
      · exact mk_mem_badSet_of_norm_sub_lt hp (Or.inr (lt_of_lt_of_le h1.1 h))
    · have h2 := mk_mem_nearBoth_iff.1 h1
      exact mk_mem_badSet_iff.2 (Or.inr (Or.inl ⟨p, hp,
        mk_mem_nearBoth_iff.2 ⟨by linarith [h2.1], h2.2.trans_le
            (mul_le_mul_of_nonneg_left h zero_le_two)⟩⟩))
    · have h2 := mk_mem_nearDiag_iff.1 h1
      exact mk_mem_badSet_of_norm_sub_lt_of_norm_lt (lt_of_lt_of_le h2.1 h) h2.2.2

end PairConfig

end Braid
