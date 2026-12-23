/-
A sum over classes does not depend on the representatives.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Sums over classes

If every member of a class has the value of the class and a member has one value only, then the
sum over a complete list of representatives is the same for every such list.

## Main results

* `ContactCurves.ConormalDGA.sum_classes_eq`: two such sums are equal.
-/

namespace ContactCurves.ConormalDGA

/-- Two complete lists of representatives, in each of which every counted member carries the value
of its class, give one sum. -/
theorem sum_classes_eq {Disc V A : Type*} [AddCommMonoid A] {counted : Disc → Prop}
    {same : Disc → Disc → Prop} {value : Disc → V → Prop}
    (htrans : ∀ {D E F}, same D E → same E F → same D F)
    (hvalue : ∀ {D v v'}, value D v → value D v' → v = v')
    (g : V → Disc → A) (hg : ∀ {D E} (v), same D E → g v D = g v E)
    {n n' : ℕ} {D : Fin n → Disc} {D' : Fin n' → Disc} {v : Fin n → V} {v' : Fin n' → V}
    (hD : ∀ i, counted (D i) ∧ value (D i) (v i)) (hD' : ∀ j, counted (D' j))
    (hinj : ∀ i j, same (D i) (D j) → i = j) (hinj' : ∀ i j, same (D' i) (D' j) → i = j)
    (hall : ∀ E, counted E → ∃ i, same (D i) E ∧ value E (v i))
    (hall' : ∀ E, counted E → ∃ j, same (D' j) E ∧ value E (v' j)) :
    ∑ i, g (v i) (D i) = ∑ j, g (v' j) (D' j) := by
  choose f hf using fun i => hall' (D i) (hD i).1
  choose k hk using fun j => hall (D' j) (hD' j)
  let e : Fin n ≃ Fin n' := ⟨f, k, fun i => hinj _ _ (htrans (hk (f i)).1 (hf i).1),
    fun j => hinj' _ _ (htrans (hf (k j)).1 (hk j).1)⟩
  refine Fintype.sum_equiv e _ _ fun i => ?_
  change g (v i) (D i) = g (v' (f i)) (D' (f i))
  rw [hvalue (hD i).2 (hf i).2, hg _ (hf i).1]

end ContactCurves.ConormalDGA
