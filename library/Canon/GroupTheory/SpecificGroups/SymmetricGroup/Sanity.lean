import Canon.GroupTheory.SpecificGroups.SymmetricGroup
import Mathlib.Data.Finite.Perm
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for `SymmetricGroup`

The product is composition and the elements are exactly the bijections of `{1, …, n}`; the group
is isomorphic to Mathlib's permutations of `Fin n` and has `n!` elements; `Σ_0` and `Σ_1` are
trivial, `Σ_2` has two elements, and `Σ_3` is not commutative.
-/

namespace SymmetricGroup

open Nat

/-- The product of the group is composition of maps. -/
theorem mul_apply {n : ℕ} (σ τ : SymmetricGroup n) (i : Set.Icc 1 n) : (σ * τ) i = σ (τ i) :=
  rfl

/-- The identity element is the identity map. -/
theorem one_apply {n : ℕ} (i : Set.Icc 1 n) : (1 : SymmetricGroup n) i = i :=
  rfl

/-- The inverse of an element is its inverse map. -/
theorem inv_apply_self {n : ℕ} (σ : SymmetricGroup n) (i : Set.Icc 1 n) : σ⁻¹ (σ i) = i :=
  Equiv.symm_apply_apply σ i

/-- Every element is a bijection of `{1, …, n}`. -/
theorem bijective {n : ℕ} (σ : SymmetricGroup n) : Function.Bijective σ :=
  Equiv.bijective σ

/-- Every bijection of `{1, …, n}` is an element, and only one element gives it. -/
theorem existsUnique_of_bijective {n : ℕ} (f : Set.Icc 1 n → Set.Icc 1 n)
    (hf : Function.Bijective f) : ∃! σ : SymmetricGroup n, ∀ i, σ i = f i :=
  ⟨Equiv.ofBijective f hf, fun _ ↦ rfl, fun _ h ↦ Equiv.ext h⟩

/-- The set `{1, …, n}` corresponds to `Fin n` by `i ↦ i - 1`. -/
def pointsEquivFin (n : ℕ) : Set.Icc 1 n ≃ Fin n where
  toFun i := ⟨i.1 - 1, by have := i.2.1; have := i.2.2; omega⟩
  invFun j := ⟨j.1 + 1, ⟨by omega, by omega⟩⟩
  left_inv i := Subtype.ext (by have := i.2.1; simp only []; omega)
  right_inv j := Fin.ext (by simp only []; omega)

/-- The symmetric group `Σ_n` is isomorphic to the group of permutations of `Fin n`. -/
def mulEquivPermFin (n : ℕ) : SymmetricGroup n ≃* Equiv.Perm (Fin n) :=
  (pointsEquivFin n).permCongrHom

/-- The symmetric group `Σ_n` has `n!` elements. -/
theorem card (n : ℕ) : Nat.card (SymmetricGroup n) = n ! := by
  rw [Nat.card_congr (mulEquivPermFin n).toEquiv, Nat.card_perm, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- The group `Σ_0` is trivial: its only element is the identity of the empty set. -/
theorem eq_one_of_zero (σ : SymmetricGroup 0) : σ = 1 :=
  Equiv.ext fun i ↦ absurd (i.2.1.trans i.2.2) (by decide)

/-- The group `Σ_1` is trivial. -/
theorem eq_one_of_one (σ : SymmetricGroup 1) : σ = 1 :=
  Equiv.ext fun i ↦ Subtype.ext <| by
    have h1 := (σ i).2
    have h2 := i.2
    rw [Set.mem_Icc] at h1 h2
    rw [Equiv.Perm.one_apply]
    omega

/-- The group `Σ_2` has two elements. -/
theorem card_two : Nat.card (SymmetricGroup 2) = 2 :=
  card 2

/-- The point `1` of `{1, 2, 3}`. -/
def one3 : Set.Icc 1 3 := ⟨1, by decide⟩

/-- The point `2` of `{1, 2, 3}`. -/
def two3 : Set.Icc 1 3 := ⟨2, by decide⟩

/-- The point `3` of `{1, 2, 3}`. -/
def three3 : Set.Icc 1 3 := ⟨3, by decide⟩

/-- In `Σ_3`, the transposition of `1` and `2` followed by that of `2` and `3` sends `1` to
`3`. -/
theorem swap_mul_swap_apply :
    ((Equiv.swap two3 three3 : SymmetricGroup 3) * Equiv.swap one3 two3) one3 = three3 := by
  decide

/-- The group `Σ_3` is not commutative. -/
theorem not_commutative_three : ∃ σ τ : SymmetricGroup 3, σ * τ ≠ τ * σ :=
  ⟨Equiv.swap one3 two3, Equiv.swap two3 three3, fun h ↦
    absurd (congrArg (fun ρ : SymmetricGroup 3 ↦ ρ one3) h) (by decide)⟩

/-- A transposition is its own inverse. -/
theorem swap_mul_self : (Equiv.swap one3 two3 : SymmetricGroup 3) * Equiv.swap one3 two3 = 1 :=
  Equiv.swap_mul_self one3 two3

end SymmetricGroup
