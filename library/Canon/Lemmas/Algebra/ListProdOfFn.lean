/-
Ordered products of commuting families in a monoid.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.List.FinRange
import Mathlib.GroupTheory.Submonoid.Centralizer

/-!
# Ordered products of commuting families in a monoid

Lemmas on the product of a list of elements of a monoid that need not be commutative: factors
equal to `1` may be left out, and the product of a finite family of pairwise commuting elements
may be renumbered and regrouped into powers.

## Main results

* `List.ofFn_comp_get`: the values of a function at the entries of a list.
* `List.prod_map_filter_of_eq_one`, `List.sum_map_filter_of_eq_zero`: removing the elements of
  a list that are equal to `1` (to `0`) does not change its product (its sum).
* `List.prod_ofFn_eq_of_equiv`: renumbering a family of pairwise commuting elements does not
  change its ordered product.
* `List.prod_ofFn_comp_eq_prod_pow_card`: the ordered product of a family of pairwise commuting
  elements with repetitions is the product of the powers of the elements that occur.
-/

/-- The family of the values of a function at the entries of a list is the image of the list
under the function. -/
theorem List.ofFn_comp_get {α β : Type*} (l : List α) (y : α → β) :
    (List.ofFn fun t => y (l.get t)) = l.map y := by
  have h := List.map_ofFn (f := l.get) (g := y)
  rw [List.ofFn_get] at h
  exact h.symm

/-- The product of a list of elements of a monoid does not change when the elements equal to `1`
that a test rejects are removed. -/
theorem List.prod_map_filter_of_eq_one {α M : Type*} [Monoid M] (l : List α) (p : α → Bool)
    (y : α → M) (h : ∀ a ∈ l, p a = false → y a = 1) :
    ((l.filter p).map y).prod = (l.map y).prod := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih' := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    by_cases hp : p a = true
    · rw [List.filter_cons_of_pos hp, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
        ih']
    · rw [List.filter_cons_of_neg hp, List.map_cons, List.prod_cons, ih',
        h a List.mem_cons_self (by simpa using hp), one_mul]

/-- The sum of a list of elements of an additive monoid does not change when the elements equal
to `0` that a test rejects are removed. -/
theorem List.sum_map_filter_of_eq_zero {α M : Type*} [AddMonoid M] (l : List α) (p : α → Bool)
    (y : α → M) (h : ∀ a ∈ l, p a = false → y a = 0) :
    ((l.filter p).map y).sum = (l.map y).sum :=
  List.prod_map_filter_of_eq_one (M := Multiplicative M) l p y h

/-- The ordered product of a family of pairwise commuting elements of a monoid does not change
when the family is renumbered. -/
theorem List.prod_ofFn_eq_of_equiv {M : Type*} [Monoid M] {n n' : ℕ} (σ : Fin n ≃ Fin n')
    (y : Fin n → M) (y' : Fin n' → M) (hy : ∀ i, y' (σ i) = y i)
    (hcomm : ∀ i j, i ≠ j → Commute (y' i) (y' j)) :
    (List.ofFn y).prod = (List.ofFn y').prod := by
  obtain rfl : n = n' := Fin.equiv_iff_eq.1 ⟨σ⟩
  have hperm := Equiv.Perm.ofFn_comp_perm σ y'
  have hpair := List.pairwise_ofFn.2 fun i j (hij : i < j) => hcomm i j hij.ne
  have h1 : y = y' ∘ σ := funext fun i => (hy i).symm
  rw [h1]
  exact (hperm.symm.prod_eq' hpair).symm

/-- Regrouping an ordered product of pairwise commuting elements of a monoid along a map `r` of
the index set into the image of an injective family `e`: the product of the `x (r a)` is the
product of the powers `x (e i) ^ k i`, where `k i` is the number of `a` with `r a = e i`. -/
theorem List.prod_ofFn_comp_eq_prod_pow_card {M : Type*} [Monoid M] {N m : ℕ} (x : Fin N → M)
    (hcomm : ∀ a a', Commute (x a) (x a')) (r : Fin N → Fin N) (e : Fin m → Fin N)
    (he : Function.Injective e) (hr : ∀ a, r a ∈ Set.range e) :
    (List.ofFn fun a => x (r a)).prod =
      (List.ofFn fun i => x (e i) ^ (Finset.univ.filter fun a => r a = e i).card).prod := by
  classical
  have hs : ∀ y ∈ Set.range x, ∀ z ∈ Set.range x, y * z = z * y := by
    rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩
    exact (hcomm a a').eq
  have hcm : IsMulCommutative (Submonoid.closure (Set.range x)) :=
    Submonoid.isMulCommutative_closure M hs
  let _ : CommMonoid (Submonoid.closure (Set.range x)) :=
    { (inferInstance : Monoid (Submonoid.closure (Set.range x))) with
      mul_comm := fun a b => mul_comm' a b }
  set x' : Fin N → Submonoid.closure (Set.range x) := fun a =>
    ⟨x a, Submonoid.subset_closure (Set.mem_range_self a)⟩ with hx'
  have hkey : (List.ofFn fun a => x' (r a)).prod =
      (List.ofFn fun i => x' (e i) ^ (Finset.univ.filter fun a => r a = e i).card).prod := by
    rw [List.prod_ofFn, List.prod_ofFn]
    have h1 : ∀ a ∈ (Finset.univ : Finset (Fin N)), r a ∈ Finset.univ.image e := fun a _ => by
      obtain ⟨i, hi⟩ := hr a
      exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩
    rw [← Finset.prod_fiberwise_of_maps_to h1, Finset.prod_image fun i _ j _ h => he h]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2], Finset.prod_const]
  have h2 := congrArg (Submonoid.closure (Set.range x)).subtype hkey
  rw [map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn] at h2
  exact h2
