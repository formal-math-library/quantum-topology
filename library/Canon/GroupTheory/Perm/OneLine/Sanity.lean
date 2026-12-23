import Canon.GroupTheory.Perm.OneLine
import Canon.GroupTheory.Perm.Word
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases

/-!
# Tests for the one-line notation

The notation of the cyclic permutation `0 ↦ 1 ↦ 2 ↦ 0` is `(1, 2, 0)`, which tells the
convention `j ↦ I j` from its inverse and from reading the tuple from the right; the identity
and a transposition; a tuple with a repeated entry; the tuples of the symmetric group are the
tuples without repetition, and there are `n!` of them; the notation of a product; and the
agreement with `Equiv.Perm.ofWord`, which reads a list of letters instead of a tuple.
-/

namespace OneLine.Sanity

open Equiv

/-- The cyclic permutation `0 ↦ 1 ↦ 2 ↦ 0` of three letters. -/
def cycle : Equiv.Perm (Fin 3) := finRotate 3

/-- The cyclic permutation takes `0` to `1`, `1` to `2` and `2` to `0`; it is not its own
inverse. -/
theorem cycle_apply : cycle 0 = 1 ∧ cycle 1 = 2 ∧ cycle 2 = 0 ∧ cycle.symm 0 = 2 := by
  decide

/-- The tuple `(1, 2, 0)` has no repeated entry. -/
theorem injective_cycleTuple : Function.Injective (![1, 2, 0] : Fin 3 → Fin 3) := by
  decide

/-- Example. The one-line notation of the cyclic permutation `0 ↦ 1 ↦ 2 ↦ 0` is the tuple
`(1, 2, 0)` of its values.  The notation of its inverse is `(2, 0, 1)`, and read from the right
the tuple is `(0, 2, 1)`, so this entry by entry value fixes both conventions. -/
theorem oneLine_cycle : (Equiv.Perm.oneLineEquiv 3 cycle).1 = ![1, 2, 0] := by
  funext j
  fin_cases j <;> rfl

/-- Example, backwards. The tuple `(1, 2, 0)` stands for the permutation that takes `0` to `1`,
`1` to `2` and `2` to `0`: the letter in place `j` is the image of `j`. -/
theorem oneLine_symm_cycleTuple :
    (Equiv.Perm.oneLineEquiv 3).symm ⟨![1, 2, 0], injective_cycleTuple⟩ = cycle := by
  rw [Equiv.symm_apply_eq]
  exact Subtype.ext oneLine_cycle.symm

/-- The `j`-th entry of the notation of `π` is the value `π j`. -/
theorem oneLine_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) :
    (Equiv.Perm.oneLineEquiv n π).1 j = π j :=
  rfl

/-- A tuple `I` without repetition stands for the permutation taking `j` to `I j`. -/
theorem oneLine_symm_apply {n : ℕ} (I : {I : Fin n → Fin n // Function.Injective I})
    (j : Fin n) : (Equiv.Perm.oneLineEquiv n).symm I j = I.1 j :=
  rfl

/-- Value. The notation of the identity is the increasing tuple `(0, 1, …, n - 1)`. -/
theorem oneLine_one (n : ℕ) : (Equiv.Perm.oneLineEquiv n 1).1 = id :=
  rfl

/-- Value. The notation of the transposition of two letters is `(1, 0)`. -/
theorem oneLine_swap : (Equiv.Perm.oneLineEquiv 2 (Equiv.swap 0 1)).1 = ![1, 0] := by
  funext j
  fin_cases j <;> rfl

/-- Non-example. The tuple `(0, 0, 1)` has a repeated entry: it is the notation of no
permutation. -/
theorem oneLine_ne_repeat (π : Equiv.Perm (Fin 3)) :
    (Equiv.Perm.oneLineEquiv 3 π).1 ≠ ![0, 0, 1] := fun h =>
  absurd ((Equiv.Perm.oneLineEquiv 3 π).2 (a₁ := 0) (a₂ := 1) (by rw [h]; rfl)) (by decide)

/-- Non-example. A constant tuple of two or more letters is the notation of no permutation. -/
theorem oneLine_ne_const {n : ℕ} (a : Fin (n + 2)) (π : Equiv.Perm (Fin (n + 2))) :
    (Equiv.Perm.oneLineEquiv (n + 2) π).1 ≠ fun _ => a := fun h =>
  absurd ((Equiv.Perm.oneLineEquiv (n + 2) π).2 (a₁ := 0) (a₂ := 1) (by rw [h])) (by simp)

/-- The tuples of the symmetric group are exactly the tuples whose entries are pairwise
distinct: a tuple is the notation of some permutation if and only if the list of its entries
has no repetition. -/
theorem exists_oneLine_eq_iff_nodup {n : ℕ} (I : Fin n → Fin n) :
    (∃ π : Equiv.Perm (Fin n), (Equiv.Perm.oneLineEquiv n π).1 = I) ↔ (List.ofFn I).Nodup := by
  rw [List.nodup_ofFn]
  constructor
  · rintro ⟨π, rfl⟩
    exact (Equiv.Perm.oneLineEquiv n π).2
  · intro h
    exact ⟨(Equiv.Perm.oneLineEquiv n).symm ⟨I, h⟩,
      congrArg Subtype.val ((Equiv.Perm.oneLineEquiv n).apply_symm_apply ⟨I, h⟩)⟩

/-- A permutation is determined by its one-line notation. -/
theorem oneLine_injective (n : ℕ) :
    Function.Injective fun π : Equiv.Perm (Fin n) => (Equiv.Perm.oneLineEquiv n π).1 :=
  fun _ _ h => (Equiv.Perm.oneLineEquiv n).injective (Subtype.ext h)

/-- The notation of a product `σ τ` (first `τ`, then `σ`) is the notation of `τ` with `σ`
applied to each entry. -/
theorem oneLine_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    (Equiv.Perm.oneLineEquiv n (σ * τ)).1 = σ ∘ (Equiv.Perm.oneLineEquiv n τ).1 :=
  rfl

/-- The notation of the inverse lists, in place `I j`, the letter `j`. -/
theorem oneLine_inv_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) :
    (Equiv.Perm.oneLineEquiv n π⁻¹).1 ((Equiv.Perm.oneLineEquiv n π).1 j) = j :=
  π.symm_apply_apply j

/-- There are `n!` tuples of `n` letters of `{0, …, n - 1}` without repetition. -/
theorem natCard_injective (n : ℕ) :
    Nat.card {I : Fin n → Fin n // Function.Injective I} = n.factorial := by
  rw [← Nat.card_congr (Equiv.Perm.oneLineEquiv n), Nat.card_eq_fintype_card, Fintype.card_perm,
    Fintype.card_fin]

/-- Agreement with `Equiv.Perm.ofWord`, which reads a list: the list of the entries of the
notation of `π` is a word on the letters, and the permutation of that word is `π`. -/
theorem ofWord_ofFn_oneLine {n : ℕ} (π : Equiv.Perm (Fin n))
    (h : (List.ofFn (Equiv.Perm.oneLineEquiv n π).1).IsWord) :
    Equiv.Perm.ofWord (List.ofFn (Equiv.Perm.oneLineEquiv n π).1) h = π :=
  Equiv.Perm.ext_ofFn (Equiv.Perm.ofFn_ofWord _ _)

/-- Agreement with `Equiv.Perm.ofWord`, backwards: the notation of the permutation of a word
`w` lists the letters of `w` in order. -/
theorem ofFn_oneLine_ofWord {n : ℕ} (w : List (Fin n)) (h : w.IsWord) :
    List.ofFn (Equiv.Perm.oneLineEquiv n (Equiv.Perm.ofWord w h)).1 = w :=
  Equiv.Perm.ofFn_ofWord w h

end OneLine.Sanity
