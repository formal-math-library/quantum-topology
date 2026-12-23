/-
Sums over functions on a sum of two types.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Basic

/-!
# Sums over functions on a sum of two types

A function on a sum of two types is a pair of functions.  So sums over such functions are double
sums.

## Main results

* `Finset.sum_filter_sumPi`, `Finset.sum_filter_sumPi_of_isEmpty`
-/

/-- Sums over the functions on a sum of two types with a property of both parts. -/
theorem Finset.sum_filter_sumPi {α γ : Type*} [Fintype α] [Fintype γ] [DecidableEq α]
    [DecidableEq γ] {β : α ⊕ γ → Type*} [∀ i, Fintype (β i)] {p : (∀ i, β i) → Prop}
    {q : (∀ i, β (.inl i)) → Prop} {r : (∀ k, β (.inr k)) → Prop} [DecidablePred p]
    [DecidablePred q] [DecidablePred r] (h : ∀ x y, p (Sum.rec x y) ↔ q x ∧ r y) {R : Type*}
    [AddCommMonoid R] (f : (∀ i, β i) → R) :
    ∑ x with p x, f x = ∑ x with q x, ∑ y with r y, f (Sum.rec x y) := by
  rw [← Finset.sum_product']
  refine (Finset.sum_equiv (Equiv.sumPiEquivProdPi β).symm (fun x => ?_) fun _ _ => rfl).symm
  simp [← h]
  rfl

/-- Sums over the functions on a sum of two types the second of which is empty. -/
theorem Finset.sum_filter_sumPi_of_isEmpty {α γ : Type*} [Fintype α] [Fintype γ] [IsEmpty γ]
    [DecidableEq α] [DecidableEq γ] {β : α ⊕ γ → Type*} [∀ i, Fintype (β i)] {p : (∀ i, β i) → Prop}
    {q : (∀ i, β (.inl i)) → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ x, p (Sum.rec x isEmptyElim) ↔ q x) {R : Type*} [AddCommMonoid R]
    (f : (∀ i, β i) → R) :
    ∑ x with p x, f x = ∑ x with q x, f (Sum.rec x isEmptyElim) := by
  refine (Finset.sum_filter_sumPi (r := fun _ => True) (fun x y => ?_) f).trans
    (Finset.sum_congr rfl fun x _ => ?_)
  · rw [and_true, ← h, Subsingleton.elim y isEmptyElim]
  · rw [Finset.filter_true, Fintype.sum_subsingleton _ isEmptyElim]
