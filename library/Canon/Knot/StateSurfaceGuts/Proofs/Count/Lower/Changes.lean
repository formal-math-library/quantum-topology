/-
The ends and long sides of bands, and preconnected sets in unions of closed sets.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Count.Lower.Crossings
import Mathlib.Topology.Order.IntermediateValue

/-!
# Ends and long sides of bands

The two ends of the unit interval named by truth values, the long side of a band, and a
preconnected set in a union of finitely many disjoint closed sets.

## Main results

* `SkeinStructure.Guts.exists_subset_of_isPreconnected`.
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X]

/-- The end of the unit interval named by a truth value. -/
def endOf (b : Bool) : I :=
  if b then 1 else 0

/-- An end is one of the two. -/
theorem endOf_eq (b : Bool) : endOf b = 0 ∨ endOf b = 1 := by
  cases b <;> simp [endOf]

/-- Different truth values name different ends. -/
theorem endOf_injective : Function.Injective endOf := fun a b h => by
  cases a <;> cases b <;> simp_all [endOf]

/-- Each end is named. -/
theorem exists_endOf {s : I} (hs : s = 0 ∨ s = 1) : ∃ b, endOf b = s :=
  hs.elim (fun h => ⟨false, h.symm⟩) fun h => ⟨true, h.symm⟩

/-- The long side `0` of a strip. -/
def longSide (q : C(I × I, X)) : Path (q (0, 0)) (q (1, 0)) where
  toFun t := q (t, 0)
  continuous_toFun := by fun_prop
  source' := rfl
  target' := rfl

/-- A preconnected set covered by finitely many disjoint closed sets lies in one of them. -/
theorem exists_subset_of_isPreconnected {ι : Type*} [Finite ι] {S : ι → Set X}
    (hS : ∀ i, IsClosed (S i)) (hd : Pairwise fun i j => Disjoint (S i) (S j)) {V : Set X}
    (hV : IsPreconnected V) (hne : V.Nonempty) (h : V ⊆ ⋃ i, S i) : ∃ i, V ⊆ S i := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, hi⟩ := mem_iUnion.1 (h hx)
  refine ⟨i, fun y hy => by_contra fun hyi => ?_⟩
  obtain ⟨z, -, hzi, hzo⟩ := isPreconnected_closed_iff.1 hV (S i)
    (⋃ j : {j // j ≠ i}, S j) (hS i) (isClosed_iUnion_of_finite fun j => hS j)
    (fun z hz => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (h hz)
      by_cases e : j = i
      · exact Or.inl (e ▸ hj)
      · exact Or.inr (mem_iUnion.2 ⟨⟨j, e⟩, hj⟩))
    ⟨x, hx, hi⟩ (by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (h hy)
      exact ⟨y, hy, mem_iUnion.2 ⟨⟨j, fun e => hyi (e ▸ hj)⟩, hj⟩⟩)
  obtain ⟨j, hj⟩ := mem_iUnion.1 hzo
  exact disjoint_left.1 (hd j.2) hj hzi

end SkeinStructure.Guts

end
