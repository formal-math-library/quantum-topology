import Canon.Bridge.Proofs.CraneYetter.Moves.SumOn

/-!
# Sums over states

A state gives labels to some arguments and indices to others. The weighted sum over all states of a
factor can be split into a sum over the states of a part and an inner sum over the states of the
rest, and it can be transported along bijections of the arguments.

## Main definitions

* `CraneYetter.Bridge.sumStates`: the sum.

## Main results

* `CraneYetter.Bridge.sumStates_union`: splitting off a part.
* `CraneYetter.Bridge.sumStates_reindex`: transport.
-/

namespace CraneYetter.Bridge

variable {α β α' β' ι κ R : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq α']
  [DecidableEq β'] [Fintype ι] [Fintype κ] [CommSemiring R]

/-- The sum over the labels on `S` and the indices on `T` of the product of the weights `d` of the
labels with the factor `t`; the other labels and indices are those of `f` and `j`. -/
def sumStates (d : ι → R) (S : Finset α) (T : Finset β) (t : (α → ι) → (β → κ) → R) (f : α → ι)
    (j : β → κ) : R :=
  sumOn S (fun f => (∏ q ∈ S, d (f q)) * sumOn T (t f) j) f

variable {d : ι → R} {S S₁ S₂ : Finset α} {T T₁ T₂ : Finset β} {t t' : (α → ι) → (β → κ) → R}
  {f f' : α → ι} {j j' : β → κ}

/-- The sum over the labels and the indices at once. -/
theorem sumStates_eq_sum : sumStates d S T t f j = ∑ β : (S → ι) × (T → κ),
    (∏ a, d (β.1 a)) * t (Function.updateFinset f S β.1) (Function.updateFinset j T β.2) := by
  simp only [sumStates, sumOn, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => congrArg (· * _) ?_
  rw [← Finset.prod_coe_sort]
  exact Finset.prod_congr rfl fun a _ => by simp [Function.updateFinset]

/-- The sum depends on the factor at the states that agree with the given one outside alone. -/
theorem sumStates_congr (h : ∀ f' j', (∀ a ∉ S, f' a = f a) → (∀ b ∉ T, j' b = j b) →
    t f' j' = t' f' j') : sumStates d S T t f j = sumStates d S T t' f j :=
  sumOn_congr fun _ hf => congrArg _ (sumOn_congr fun _ hj => h _ _ hf hj)

/-- A factor that does not see the labels and indices that are summed over comes out of the sum. -/
theorem sumStates_mul (h : ∀ f' j', (∀ a ∉ S, f' a = f a) → (∀ b ∉ T, j' b = j b) →
    t f' j' = t f j) : sumStates d S T (fun f j => t f j * t' f j) f j =
      t f j * sumStates d S T t' f j := by
  unfold sumStates
  rw [← sumOn_const_mul]
  refine sumOn_congr fun x hx => ?_
  have key : sumOn T (fun y => t x y * t' x y) j = t f j * sumOn T (t' x) j := by
    rw [← sumOn_const_mul]
    exact sumOn_congr fun y hy => by rw [h x y hx hy]
  exact (congrArg _ key).trans (mul_left_comm _ _ _)

/-- Splitting off the states on `S₂` and `T₂`, which the first factor does not see. -/
theorem sumStates_union (hS : Disjoint S₁ S₂) (hT : Disjoint T₁ T₂)
    (ht : ∀ f f' j j', (∀ a ∉ S₂, f a = f' a) → (∀ b ∉ T₂, j b = j' b) → t f j = t f' j') :
    sumStates d (S₁ ∪ S₂) (T₁ ∪ T₂) (fun f j => t f j * t' f j) f j =
      sumStates d S₁ T₁ (fun f j => t f j * sumStates d S₂ T₂ t' f j) f j := by
  unfold sumStates
  rw [sumOn_union hS]
  refine sumOn_congr fun f _ => ?_
  have key : ∀ x, (∀ a ∉ S₂, x a = f a) →
      (∏ q ∈ S₁ ∪ S₂, d (x q)) * sumOn (T₁ ∪ T₂) (fun j => t x j * t' x j) j =
        sumOn T₁ (fun j => (∏ q ∈ S₁, d (f q)) *
          (t f j * ((∏ q ∈ S₂, d (x q)) * sumOn T₂ (t' x) j))) j := by
    intro x hx
    rw [Finset.prod_union hS, sumOn_union hT, ← sumOn_const_mul]
    refine sumOn_congr fun j _ => ?_
    rw [sumOn_mul (G := t x) fun y hy => ht _ _ _ _ (fun _ _ => rfl) hy,
      ht x f j j hx fun _ _ => rfl, Finset.prod_congr rfl fun q hq => congrArg d
        (hx q (Finset.disjoint_left.1 hS hq))]
    ring
  rw [sumOn_congr key]
  simp only [sumOn, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- The sum transported along bijections of the arguments. -/
theorem sumStates_reindex {S' : Finset α'} {T' : Finset β'} (e : S ≃ S') (e' : T ≃ T')
    {t' : (α' → ι) → (β' → κ) → R} {f' : α' → ι} {j' : β' → κ}
    (h : ∀ x y, t (Function.updateFinset f S fun a => x (e a))
      (Function.updateFinset j T fun b => y (e' b)) =
        t' (Function.updateFinset f' S' x) (Function.updateFinset j' T' y)) :
    sumStates d S T t f j = sumStates d S' T' t' f' j' := by
  refine (Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl ι)) _ _ fun x => ?_).symm
  refine congr_arg₂ (· * ·) ?_
    (Fintype.sum_equiv (Equiv.arrowCongr e'.symm (Equiv.refl κ)) _ _ fun y => (h x y).symm)
  rw [← Finset.prod_coe_sort S', ← Finset.prod_coe_sort S]
  refine (Fintype.prod_equiv e _ _ fun a => ?_).symm
  simp [Function.updateFinset]

end CraneYetter.Bridge
