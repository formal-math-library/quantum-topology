/-
Close states of a slice in terms of their elements in increasing order.
-/
import Canon.Lemmas.BorderedKnot.SliceStates
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Push

/-!
# Close states, element by element

Two sets of `k` natural numbers are close, in the sense that the numbers of their elements from
each position on interlace, exactly when for each `i` their `i`-th smallest elements differ by at
most one.

## Main results

* `ComparisonTheorems.SliceAlgebra.le_countFrom_iff`: at least `k - i` elements are at least `a` exactly
  when the `i`-th smallest element is.
* `ComparisonTheorems.SliceAlgebra.close_iff_orderEmbOfFin`: closeness, element by element.
-/

namespace ComparisonTheorems.SliceAlgebra

open BorderedKnot.SliceState

variable {k : ℕ} {x y : Finset ℕ}

/-- The number of elements of `x` that are at least `a`, counted over the places in the
increasing order of `x`. -/
theorem countFrom_eq_card_fin (hx : x.card = k) (a : ℕ) :
    countFrom x a = (Finset.univ.filter fun j : Fin k => a ≤ x.orderEmbOfFin hx j).card := by
  rw [countFrom, ← Finset.card_map (x.orderEmbOfFin hx).toEmbedding]
  congr 2
  ext b
  simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hb, hab⟩
    have : b ∈ Set.range (x.orderEmbOfFin hx) := by
      rw [Finset.range_orderEmbOfFin]
      exact hb
    obtain ⟨j, rfl⟩ := this
    exact ⟨j, hab, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨Finset.orderEmbOfFin_mem x hx j, hj⟩

/-- At least `k - i` elements of a set of `k` natural numbers are at least `a` exactly when its
`i`-th smallest element is, the places being counted from zero. -/
theorem le_countFrom_iff (hx : x.card = k) (i : Fin k) (a : ℕ) :
    (k : ℤ) - i ≤ countFrom x a ↔ a ≤ x.orderEmbOfFin hx i := by
  rw [countFrom_eq_card_fin hx]
  constructor
  · intro h
    by_contra hlt
    have hsub : (Finset.univ.filter fun j : Fin k => a ≤ x.orderEmbOfFin hx j) ⊆
        Finset.Ioi i := fun j hj => by
      rw [Finset.mem_Ioi]
      refine (x.orderEmbOfFin hx).lt_iff_lt.1 ?_
      exact lt_of_lt_of_le (not_le.1 hlt) (Finset.mem_filter.1 hj).2
    have := Finset.card_le_card hsub
    rw [Fin.card_Ioi] at this
    have := i.2
    omega
  · intro h
    have hsub : Finset.Ici i ⊆
        (Finset.univ.filter fun j : Fin k => a ≤ x.orderEmbOfFin hx j) := fun j hj =>
      Finset.mem_filter.2 ⟨Finset.mem_univ j,
        h.trans ((x.orderEmbOfFin hx).le_iff_le.2 (Finset.mem_Ici.1 hj))⟩
    have := Finset.card_le_card hsub
    rw [Fin.card_Ici] at this
    have := i.2
    omega

/-- The count of a set of `k` natural numbers from `a` on is at most the count of another one from
`b` on when the places at which `a` is reached in the first are places at which `b` is reached in
the second. -/
theorem countFrom_le_countFrom (hx : x.card = k) (hy : y.card = k) {a b : ℕ}
    (h : ∀ i : Fin k, a ≤ x.orderEmbOfFin hx i → b ≤ y.orderEmbOfFin hy i) :
    countFrom x a ≤ countFrom y b := by
  rw [countFrom_eq_card_fin hx, countFrom_eq_card_fin hy]
  exact_mod_cast Finset.card_le_card fun i hi =>
    Finset.mem_filter.2 ⟨Finset.mem_univ i, h i (Finset.mem_filter.1 hi).2⟩

/-- Two sets of `k` natural numbers are close exactly when their `i`-th smallest elements differ by
at most one for each `i`. -/
theorem close_iff_orderEmbOfFin (hx : x.card = k) (hy : y.card = k) :
    Close x y ↔ ∀ i : Fin k,
      |(x.orderEmbOfFin hx i : ℤ) - y.orderEmbOfFin hy i| ≤ 1 := by
  constructor
  · intro h i
    have h1 : x.orderEmbOfFin hx i ≤ y.orderEmbOfFin hy i + 1 := by
      rcases Nat.eq_zero_or_pos (x.orderEmbOfFin hx i) with h0 | h0
      · omega
      · have := (le_countFrom_iff hx i (x.orderEmbOfFin hx i - 1 + 1)).2 (by omega)
        have := (le_countFrom_iff hy i _).1 (this.trans (h _).1)
        omega
    have h2 : y.orderEmbOfFin hy i ≤ x.orderEmbOfFin hx i + 1 := by
      rcases Nat.eq_zero_or_pos (y.orderEmbOfFin hy i) with h0 | h0
      · omega
      · have := (le_countFrom_iff hy i (y.orderEmbOfFin hy i - 1 + 1)).2 (by omega)
        have := (le_countFrom_iff hx i _).1 (this.trans (h _).2)
        omega
    rw [abs_le]
    omega
  · intro h a
    constructor
    · refine countFrom_le_countFrom hx hy fun i hi => ?_
      have := abs_le.1 (h i)
      omega
    · refine countFrom_le_countFrom hy hx fun i hi => ?_
      have := abs_le.1 (h i)
      omega

end ComparisonTheorems.SliceAlgebra
