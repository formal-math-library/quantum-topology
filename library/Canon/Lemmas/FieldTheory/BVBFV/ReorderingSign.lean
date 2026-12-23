/-
The sign of a new order of the factors of a product as a sorting sign.
-/
import Canon.FieldTheory.BVBFV.GraphOrder
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.SortingSign

/-!
# The sign of a new order by sorting

The factors of a product are put in another order by sorting them by any key that increases along
the new order.

## Main results

* `BVBFV.reorderingSign_eq_sortingSign`: **the sign of a new order is that of sorting by a key.**
-/

noncomputable section

namespace BVBFV

variable {α β : Type*} [LinearOrder β]

/-- Places in a list that is sorted by a key compare as the keys do. -/
theorem idxOf_lt_idxOf_iff [DecidableEq α] {l : List α} {key : α → β}
    (h : l.Pairwise fun a b => key a < key b) {a b : α} (ha : a ∈ l) (hb : b ∈ l) :
    l.idxOf a < l.idxOf b ↔ key a < key b := by
  have key' : ∀ {a b}, a ∈ l → b ∈ l → l.idxOf a < l.idxOf b → key a < key b := by
    intro a b ha hb hab
    have := List.pairwise_iff_getElem.1 h _ _ (List.idxOf_lt_length_iff.2 ha)
      (List.idxOf_lt_length_iff.2 hb) hab
    rwa [List.getElem_idxOf, List.getElem_idxOf] at this
  refine ⟨key' ha hb, fun hab => ?_⟩
  rcases lt_trichotomy (l.idxOf a) (l.idxOf b) with h' | h' | h'
  · exact h'
  · exact absurd hab (((List.idxOf_inj ha).1 h') ▸ lt_irrefl _)
  · exact absurd hab (key' hb ha h').asymm

/-- **The sign of a new order is that of sorting by a key** that increases along it. -/
theorem reorderingSign_eq_sortingSign {α : Type} (degree : α → ℤ) {l l' : List α} {key : α → β}
    (h : l'.Pairwise fun a b => key a < key b) (hl : ∀ a ∈ l, a ∈ l') :
    reorderingSign degree l l' = sortingSign (keyed degree key l) := by
  classical
  exact sortingSign_congr_key degree l fun a ha b hb => idxOf_lt_idxOf_iff h (hl a ha) (hl b hb)

end BVBFV

end
