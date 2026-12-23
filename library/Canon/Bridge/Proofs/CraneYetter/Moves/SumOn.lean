import Canon.Bridge.Proofs.CraneYetter.Moves.FacetSum

/-!
# Iterated sums over the values of a function

Laws of the sum over the values on a finite set of arguments: the sum over a disjoint union is the
iterated one, the sum may be transported along a bijection of the arguments and permutations of
the values, and it does not see the values outside the set when the summand does not.

## Main results

* `CraneYetter.Bridge.sumOn_union`: the sum over a disjoint union.
* `CraneYetter.Bridge.sumOn_reindex`: transport along bijections.
-/

namespace CraneYetter.Bridge

variable {α α' β : Type*} {A : Type*} [DecidableEq α] [DecidableEq α'] [Fintype β] [AddCommMonoid A]
  {T U : Finset α} {F G : (α → β) → A} {g g' : α → β}

/-- Summands agreeing on the functions that agree with `g` outside `T` have the same sum. -/
theorem sumOn_congr (h : ∀ x, (∀ a ∉ T, x a = g a) → F x = G x) : sumOn T F g = sumOn T G g :=
  Finset.sum_congr rfl fun x _ => h _ fun a ha => by simp [Function.updateFinset, ha]

/-- The sum over the empty set is the value itself. -/
@[simp]
theorem sumOn_empty : sumOn ∅ F g = F g := by
  simp [sumOn]

/-- The sum over a disjoint union is the iterated sum. -/
theorem sumOn_union (h : Disjoint T U) :
    sumOn (T ∪ U) F g = sumOn T (fun x => sumOn U F x) g := by
  simp only [sumOn]
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv (Equiv.piFinsetUnion (fun _ => β) h) _ _ fun x => ?_).symm
  exact congrArg F (Function.updateFinset_updateFinset h)

/-- The sum over one argument. -/
theorem sumOn_singleton (a : α) : sumOn {a} F g = ∑ b, F (Function.update g a b) := by
  refine Fintype.sum_equiv (Equiv.funUnique ({a} : Finset α) β) _ _ fun x => ?_
  refine congrArg F (funext fun a' => ?_)
  by_cases h : a' = a
  · subst h
    simp [Function.updateFinset, Equiv.funUnique]
    exact congrArg x (Subtype.ext rfl)
  · simp [Function.updateFinset, Function.update, h]

/-- The sum over one more argument. -/
theorem sumOn_insert {a : α} (h : a ∉ T) :
    sumOn (insert a T) F g = ∑ b, sumOn T F (Function.update g a b) := by
  rw [Finset.insert_eq, sumOn_union (Finset.disjoint_singleton_left.2 h), sumOn_singleton]

/-- The sum over one argument and the others. -/
theorem sumOn_erase {a : α} (h : a ∈ T) :
    sumOn T F g = sumOn (T.erase a) (fun x => ∑ b, F (Function.update x a b)) g := by
  conv_lhs => rw [← Finset.insert_erase h, Finset.insert_eq, Finset.union_comm]
  rw [sumOn_union (Finset.disjoint_singleton_right.2 (Finset.notMem_erase a T))]
  exact sumOn_congr fun x _ => sumOn_singleton a

/-- The sum transported along a bijection of the arguments and permutations of the values. -/
theorem sumOn_reindex {T' : Finset α'} (e : T ≃ T') (v : T → β ≃ β) {F' : (α' → β) → A}
    {h' : α' → β} (h : ∀ x : T → β, F (Function.updateFinset g T x) =
      F' (Function.updateFinset h' T' fun a => v (e.symm a) (x (e.symm a)))) :
    sumOn T F g = sumOn T' F' h' := by
  refine Fintype.sum_equiv
    ((Equiv.piCongrRight v).trans (Equiv.arrowCongr e (Equiv.refl β))) _ _ fun x => ?_
  exact h x

section Ring

variable {R : Type*} [CommSemiring R] {F : (α → β) → R}

/-- A constant factor comes out of the sum. -/
theorem sumOn_const_mul (c : R) : sumOn T (fun x => c * F x) g = c * sumOn T F g :=
  (Finset.mul_sum ..).symm

/-- A factor that does not see the arguments in `T` comes out of the sum. -/
theorem sumOn_mul {G : (α → β) → R} (h : ∀ x, (∀ a ∉ T, x a = g a) → G x = G g) :
    sumOn T (fun x => G x * F x) g = G g * sumOn T F g := by
  rw [← sumOn_const_mul]
  exact sumOn_congr fun x hx => by rw [h x hx]

end Ring

end CraneYetter.Bridge
