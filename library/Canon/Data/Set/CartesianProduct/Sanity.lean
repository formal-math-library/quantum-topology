import Canon.Data.Set.CartesianProduct
import Mathlib.Data.Set.Prod
import Mathlib.Data.Set.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for Cartesian products of finitely many sets

Membership and non-membership of explicit triples, the number of elements of a product, the cases
`n = 0, 1, 2`, products of copies of one set with their constant tuples, the agreement with
Mathlib's `Set.pi`, and the first properties: emptiness, monotonicity, intersections.
-/

namespace Set.cartesianProduct

section Values

/-- The triple `(1, 2, 3)` lies in `{0, 1} × {2} × {3, 4}`. -/
theorem triple_mem :
    ![1, 2, 3] ∈ Set.cartesianProduct ![({0, 1} : Set ℕ), {2}, {3, 4}] := by
  intro i
  fin_cases i <;> simp

/-- The triple `(2, 2, 3)` does not lie in `{0, 1} × {2} × {3, 4}`: its first entry is not in the
first factor. -/
theorem triple_not_mem :
    ![2, 2, 3] ∉ Set.cartesianProduct ![({0, 1} : Set ℕ), {2}, {3, 4}] := by
  intro h
  have h0 := h 0
  simp at h0

/-- The triple `(3, 2, 1)` does not lie in `{1} × {2} × {3}`, although `(1, 2, 3)` does: the order
of the entries matters. -/
theorem triple_order :
    ![1, 2, 3] ∈ Set.cartesianProduct ![({1} : Set ℕ), {2}, {3}] ∧
      ![3, 2, 1] ∉ Set.cartesianProduct ![({1} : Set ℕ), {2}, {3}] := by
  refine ⟨fun i => by fin_cases i <;> simp, fun h => ?_⟩
  have h0 := h 0
  simp at h0

/-- The triple `(7, 7, 7)` lies in the product of three copies of `{7, 8}`, and `(7, 9, 7)` does
not. -/
theorem power_values :
    (fun _ : Fin 3 => 7) ∈ Set.cartesianProduct (fun _ : Fin 3 => ({7, 8} : Set ℕ)) ∧
      ![7, 9, 7] ∉ Set.cartesianProduct (fun _ : Fin 3 => ({7, 8} : Set ℕ)) := by
  refine ⟨fun i => by simp, fun h => ?_⟩
  have h1 := h 1
  simp at h1

end Values

section Properties

variable {n : ℕ} {α : Fin n → Type*}

/-- The product is Mathlib's `Set.pi` over all indices. -/
theorem eq_univ_pi (S : ∀ i, Set (α i)) : Set.cartesianProduct S = Set.univ.pi S := by
  ext a
  exact ⟨fun h i _ => h i, fun h i => h i (Set.mem_univ i)⟩

/-- The product of no sets is the set of all tuples of length `0`, which has one element. -/
theorem zero_factors {β : Fin 0 → Type*} (S : ∀ i, Set (β i)) :
    Set.cartesianProduct S = Set.univ ∧ Nat.card (∀ i, β i) = 1 :=
  ⟨Set.eq_univ_of_forall fun _ i => i.elim0, Nat.card_unique⟩

/-- A tuple of length one lies in the product of one set exactly when its entry lies in it. -/
theorem one_factor {β : Fin 1 → Type*} (S : ∀ i, Set (β i)) (a : ∀ i, β i) :
    a ∈ Set.cartesianProduct S ↔ a 0 ∈ S 0 :=
  ⟨fun h => h 0, fun h i => by rwa [Subsingleton.elim i 0]⟩

/-- A pair `(a 0, a 1)` lies in the product of two sets exactly when it lies in Mathlib's binary
product `S ×ˢ T`. -/
theorem two_factors {β : Type*} (S T : Set β) (a : Fin 2 → β) :
    a ∈ Set.cartesianProduct ![S, T] ↔ (a 0, a 1) ∈ S ×ˢ T := by
  constructor
  · intro h
    exact ⟨h 0, h 1⟩
  · rintro ⟨h0, h1⟩ i
    fin_cases i
    · exact h0
    · exact h1

/-- A tuple lies in the product of `n` copies of `S` exactly when all its entries lie in `S`. -/
theorem mem_power {β : Type*} (S : Set β) (a : Fin n → β) :
    a ∈ Set.cartesianProduct (fun _ : Fin n => S) ↔ Set.range a ⊆ S :=
  ⟨fun h _ ⟨i, hi⟩ => hi ▸ h i, fun h i => h ⟨i, rfl⟩⟩

/-- For `n ≥ 1`, the tuple with `n` entries equal to `x` lies in the product of `n` copies of `S`
exactly when `x` lies in `S`. -/
theorem const_mem_power {β : Type*} (S : Set β) (x : β) (m : ℕ) :
    (fun _ : Fin (m + 1) => x) ∈ Set.cartesianProduct (fun _ : Fin (m + 1) => S) ↔ x ∈ S :=
  ⟨fun h => h 0, fun h _ => h⟩

/-- A product is empty exactly when one of its factors is. -/
theorem eq_empty_iff (S : ∀ i, Set (α i)) :
    Set.cartesianProduct S = ∅ ↔ ∃ i, S i = ∅ := by
  rw [eq_univ_pi, Set.univ_pi_eq_empty_iff]

/-- Products are monotone in each factor. -/
theorem mono {S T : ∀ i, Set (α i)} (h : ∀ i, S i ⊆ T i) :
    Set.cartesianProduct S ⊆ Set.cartesianProduct T :=
  fun _ ha i => h i (ha i)

/-- The product of the intersections is the intersection of the products. -/
theorem inter (S T : ∀ i, Set (α i)) :
    Set.cartesianProduct (fun i => S i ∩ T i) =
      Set.cartesianProduct S ∩ Set.cartesianProduct T := by
  ext a
  exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i, h.2 i⟩⟩

/-- The number of elements of a product of finite sets is the product of the numbers of elements
of the factors. -/
theorem card_eq_prod (S : ∀ i, Set (α i)) [∀ i, Finite (S i)] :
    Nat.card (Set.cartesianProduct S) = ∏ i, Nat.card (S i) := by
  rw [← Nat.card_pi]
  exact Nat.card_congr
    { toFun := fun a i => ⟨a.1 i, a.2 i⟩
      invFun := fun b => ⟨fun i => (b i).1, fun i => (b i).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The product `{0, 1} × {2} × {3, 4}` has four elements. -/
theorem card_triple :
    Nat.card (Set.cartesianProduct ![({0, 1} : Set ℕ), {2}, {3, 4}]) = 4 := by
  have hfin : ∀ i, Finite (![({0, 1} : Set ℕ), {2}, {3, 4}] i) := by
    intro i
    fin_cases i <;> simp <;> infer_instance
  rw [card_eq_prod, Fin.prod_univ_three]
  simp

end Properties

end Set.cartesianProduct
