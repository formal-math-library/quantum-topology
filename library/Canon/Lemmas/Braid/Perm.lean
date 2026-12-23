import Canon.Braid.Perm
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Index

/-!
# Lemmas on the permutation of a braid

Values of `Braid.BraidGroup.toPerm` on the Artin generators, surjectivity onto the symmetric
group, and the index of its kernel.
-/

namespace Braid

namespace BraidGroup

variable {n : ℕ}

/-- The permutation of the generator `σ i` is the transposition of the points `i` and `i + 1`. -/
@[simp]
theorem toPerm_σ (i : Fin (n - 1)) : toPerm n (σ i) = adjSwap n i :=
  lift_σ _ _ _ i

/-- The permutation of the generator `σ i`, written as a transposition. -/
theorem toPerm_σ_eq_swap (i : Fin (n - 1)) :
    toPerm n (σ i) = Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ :=
  toPerm_σ i

/-- The permutation of `σ i` sends the point `i` to the point `i + 1`. -/
theorem toPerm_σ_apply_left (i : Fin (n - 1)) :
    toPerm n (σ i) ⟨i.val, by omega⟩ = ⟨i.val + 1, by omega⟩ := by
  rw [toPerm_σ_eq_swap, Equiv.swap_apply_left]

/-- The permutation of `σ i` sends the point `i + 1` to the point `i`. -/
theorem toPerm_σ_apply_right (i : Fin (n - 1)) :
    toPerm n (σ i) ⟨i.val + 1, by omega⟩ = ⟨i.val, by omega⟩ := by
  rw [toPerm_σ_eq_swap, Equiv.swap_apply_right]

/-- The permutation of `σ i` fixes every point other than `i` and `i + 1`. -/
theorem toPerm_σ_apply_of_ne (i : Fin (n - 1)) (x : Fin n) (h₁ : x.val ≠ i.val)
    (h₂ : x.val ≠ i.val + 1) : toPerm n (σ i) x = x := by
  rw [toPerm_σ_eq_swap]
  exact Equiv.swap_apply_of_ne_of_ne (fun h => h₁ (congrArg Fin.val h))
    (fun h => h₂ (congrArg Fin.val h))

/-- The permutation of the inverse of a generator is the same transposition. -/
@[simp]
theorem toPerm_σ_inv (i : Fin (n - 1)) : toPerm n (σ i)⁻¹ = adjSwap n i := by
  rw [map_inv, toPerm_σ, adjSwap, Equiv.swap_inv]

/-- The square of a generator has trivial permutation. -/
theorem toPerm_σ_sq (i : Fin (n - 1)) : toPerm n (σ i ^ 2) = 1 := by
  rw [map_pow, toPerm_σ, adjSwap, pow_two, Equiv.swap_mul_self]

/-- The permutation of `σ i` is not the identity. -/
theorem toPerm_σ_ne_one (i : Fin (n - 1)) : toPerm n (σ i) ≠ 1 := by
  intro h
  have h1 := toPerm_σ_apply_left i
  rw [h, Equiv.Perm.one_apply, Fin.ext_iff] at h1
  simp at h1

/-- The transpositions of neighbouring points generate the symmetric group on `n` points, as a
monoid. -/
theorem mclosure_range_adjSwap (n : ℕ) :
    Submonoid.closure (Set.range (adjSwap n)) = ⊤ := by
  rcases n with _ | m
  · exact Subsingleton.elim _ _
  · have h := Equiv.Perm.mclosure_swap_castSucc_succ m
    have hrange : (Set.range fun i : Fin m => Equiv.swap i.castSucc i.succ) =
        Set.range (adjSwap (m + 1)) := by
      ext p
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨⟨i.val, by have := i.isLt; omega⟩, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨⟨i.val, by have := i.isLt; omega⟩, rfl⟩
    rw [← hrange]
    exact h

/-- Every permutation of `n` points is the permutation of a braid on `n` strands. -/
theorem toPerm_surjective (n : ℕ) : Function.Surjective (toPerm n) := by
  rw [← MonoidHom.mrange_eq_top, eq_top_iff, ← mclosure_range_adjSwap,
    Submonoid.closure_le]
  rintro _ ⟨i, rfl⟩
  exact ⟨σ i, toPerm_σ i⟩

/-- The range of the permutation homomorphism is the whole symmetric group. -/
theorem toPerm_range (n : ℕ) : (toPerm n).range = ⊤ :=
  MonoidHom.range_eq_top.2 (toPerm_surjective n)

/-- The kernel of the permutation homomorphism has index `n!` in the braid group. -/
theorem index_ker_toPerm (n : ℕ) : (toPerm n).ker.index = n.factorial := by
  rw [Subgroup.index_ker, toPerm_range, Nat.card_congr Subgroup.topEquiv.toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

end BraidGroup

end Braid
