/-
Intervals of noncrossing partitions as smaller intervals and products.
-/
import Canon.Lemmas.Combinatorics.NoncrossingBlocks
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Basic

/-!
# Intervals of noncrossing partitions

An interval with a point alone at its top is an interval for one point fewer. An interval whose
top has the union `S` of some blocks is the product of the intervals of the parts on `S` and on
the rest.

## Main results

* `NoncrossingPartition.exists_equiv_removePoint`: forgetting a point alone.
* `NoncrossingPartition.exists_equiv_keep`: splitting at a union of blocks.
-/

open Set

namespace NoncrossingPartition

variable {n : ℕ}

/-- An interval with `i` alone at its top is the interval of the other points, with the ranks. -/
theorem exists_equiv_removePoint {i : Fin (n + 1)} {a b : NoncrossingPartition (n + 1)}
    (hab : a ≤ b) (hb : ∀ x, b.1 i x → x = i) :
    ∃ f : Icc a b ≃ Icc (removePoint i a) (removePoint i b),
      (∀ x y, f x ≤ f y ↔ x ≤ y) ∧ ∀ x, (f x).1.rank = x.1.rank := by
  have hall : ∀ z ≤ b, addPoint i (removePoint i z) = z := fun z hz =>
    addPoint_removePoint fun x hx => hb x (hz hx)
  refine ⟨⟨fun z => ⟨removePoint i z.1, removePoint_mono i z.2.1, removePoint_mono i z.2.2⟩,
    fun p => ⟨addPoint i p.1, ?_, ?_⟩, fun z => Subtype.ext (hall z.1 z.2.2),
    fun p => Subtype.ext (removePoint_addPoint i p.1)⟩, fun x y => ⟨fun h => ?_, fun h => ?_⟩,
    fun x => ?_⟩
  · exact (hall a hab).ge.trans (addPoint_mono i p.2.1)
  · exact (addPoint_mono i p.2.2).trans (hall b le_rfl).le
  · show x.1 ≤ y.1
    rw [← hall x.1 x.2.2, ← hall y.1 y.2.2]
    exact addPoint_mono i h
  · exact removePoint_mono i h
  · show (removePoint i x.1).rank = x.1.rank
    conv_rhs => rw [← hall x.1 x.2.2, rank_addPoint]

/-- An interval with top `b` is the product of its parts on a union `S` of blocks of `b` and on
the rest, and the ranks add up. -/
theorem exists_equiv_keep {a b : NoncrossingPartition n} {S : Fin n → Prop} (hab : a ≤ b)
    (hS : ∀ u v, b.1 u v → (S u ↔ S v)) :
    ∃ f : Icc a b ≃ Icc (a.keep S) (b.keep S) ×
        Icc (a.keep fun u => ¬ S u) (b.keep fun u => ¬ S u),
      (∀ x y, f x ≤ f y ↔ x ≤ y) ∧ ∀ x, (f x).1.1.rank + (f x).2.1.rank = x.1.rank := by
  have hsat : ∀ z ≤ b, ∀ u v, z.1 u v → (S u ↔ S v) := fun z hz u v h => hS u v (hz h)
  let g : Icc (a.keep S) (b.keep S) × Icc (a.keep fun u => ¬ S u) (b.keep fun u => ¬ S u) →
      NoncrossingPartition n := fun p =>
    glueParts b S hS p.1.1 p.2.1 (p.1.2.2.trans (keep_le b S)) (p.2.2.2.trans (keep_le b _))
  have hg : ∀ p, (g p).keep S = p.1.1 ∧ ((g p).keep fun u => ¬ S u) = p.2.1 := fun p =>
    keep_glueParts p.1.2.2 p.2.2.2
  have hgle : ∀ p, a ≤ g p ∧ g p ≤ b := fun p => by
    classical
    have hb' : g p ≤ b := fun u v h => by
      by_cases hu : S u
      · change if S u then S v ∧ p.1.1.1 u v else ¬ S v ∧ p.2.1.1 u v at h
        rw [if_pos hu] at h
        exact keep_le b S (p.1.2.2 h.2)
      · change if S u then S v ∧ p.1.1.1 u v else ¬ S v ∧ p.2.1.1 u v at h
        rw [if_neg hu] at h
        exact keep_le b _ (p.2.2.2 h.2)
    exact ⟨(le_iff_keep_le (hsat a hab)).2 ⟨(hg p).1 ▸ p.1.2.1, (hg p).2 ▸ p.2.2.1⟩, hb'⟩
  let f : Icc a b → Icc (a.keep S) (b.keep S) ×
      Icc (a.keep fun u => ¬ S u) (b.keep fun u => ¬ S u) := fun z =>
    (⟨z.1.keep S, keep_mono S z.2.1, keep_mono S z.2.2⟩,
      ⟨z.1.keep _, keep_mono _ z.2.1, keep_mono _ z.2.2⟩)
  have hord : ∀ x y, f x ≤ f y ↔ x ≤ y := fun x y =>
    (le_iff_keep_le (hsat x.1 x.2.2)).symm
  refine ⟨⟨f, fun p => ⟨g p, hgle p⟩, fun z => ?_, fun p => ?_⟩, hord,
    fun x => rank_keep_add_rank_keep (hsat x.1 x.2.2)⟩
  · have e : f ⟨g (f z), hgle (f z)⟩ = f z :=
      Prod.ext (Subtype.ext (hg (f z)).1) (Subtype.ext (hg (f z)).2)
    exact le_antisymm ((hord _ _).1 e.le) ((hord _ _).1 e.ge)
  · exact Prod.ext (Subtype.ext (hg p).1) (Subtype.ext (hg p).2)

end NoncrossingPartition
