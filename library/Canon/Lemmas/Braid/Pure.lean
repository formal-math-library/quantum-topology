import Canon.Braid.Pure
import Canon.Braid.ExponentSum
import Canon.Lemmas.Braid.Perm
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Group

/-!
# First lemmas on pure braid groups

Membership in `Braid.PureBraidGroup`, and the elementary properties of the pure braids
`Braid.PureBraidGroup.A s t`: symmetry, the value on neighbouring strands, the recursion
`A s (t + 1) = σ t * A s t * (σ t)⁻¹`, purity and the exponent sum.
-/

namespace Braid

namespace PureBraidGroup

open BraidGroup

variable {n : ℕ}

/-- A braid is pure if and only if its permutation is trivial. -/
theorem mem_iff {β : BraidGroup n} : β ∈ PureBraidGroup n ↔ toPerm n β = 1 :=
  MonoidHom.mem_ker

/-- The square of a generator is a pure braid. -/
theorem σ_sq_mem (i : Fin (n - 1)) : σ i ^ 2 ∈ PureBraidGroup n :=
  mem_iff.2 (toPerm_σ_sq i)

/-- A generator is not a pure braid. -/
theorem σ_not_mem (i : Fin (n - 1)) : σ i ∉ PureBraidGroup n := fun h =>
  toPerm_σ_ne_one i (mem_iff.1 h)

/-- There are `n - 1` generators. -/
@[simp]
theorem length_generators (n : ℕ) : (generators n).length = n - 1 := by
  simp [generators]

/-- The entry with index `k` of the list of generators is `σ k`. -/
theorem getElem_generators {k : ℕ} (h : k < (generators n).length) :
    (generators n)[k] = σ ⟨k, by simpa using h⟩ := by
  simp [generators]

/-- The entry with index `k` of the list of generators, read with the default value `1`. -/
theorem getD_generators {k : ℕ} (h : k < n - 1) : (generators n).getD k 1 = σ ⟨k, h⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), getElem_generators]

/-- The permutation of the square of an entry of the list of generators, read with the default
value `1`, is trivial. -/
theorem toPerm_getD_generators_sq (k : ℕ) : toPerm n ((generators n).getD k 1) ^ 2 = 1 := by
  by_cases h : k < n - 1
  · rw [getD_generators h, ← map_pow, toPerm_σ_sq]
  · rw [List.getD_eq_default _ _ (by simpa using h), map_one, one_pow]

/-- The braid `A s t` does not depend on the order of the two strands. -/
theorem A_symm (s t : Fin n) : A s t = A t s := by
  unfold A
  by_cases h : s = t
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h), max_comm, min_comm]

/-- On the diagonal the braid `A s s` is trivial. -/
@[simp]
theorem A_self (s : Fin n) : A s s = 1 := by
  simp [A]

/-- The braid `A s t` for `s < t`, as the conjugate of `σ s ^ 2` by `σ (t - 1) * ⋯ * σ (s + 1)`,
the latter written as the product of a segment of the list of generators in reverse order. -/
theorem A_of_lt {s t : Fin n} (h : s < t) :
    A s t = (((generators n).take t.val).drop (s.val + 1)).reverse.prod *
      σ ⟨s.val, by omega⟩ ^ 2 *
      ((((generators n).take t.val).drop (s.val + 1)).reverse.prod)⁻¹ := by
  have hst : s.val < t.val := h
  unfold A
  rw [if_neg (ne_of_lt h)]
  simp only [max_eq_right hst.le, min_eq_left hst.le]
  rw [getD_generators (by omega)]

/-- Every braid `A s t` is pure. -/
theorem A_mem (s t : Fin n) : A s t ∈ PureBraidGroup n := by
  rw [mem_iff]
  unfold A
  split_ifs with h
  · exact map_one _
  · simp only [map_mul, map_inv, map_pow, toPerm_getD_generators_sq, mul_one, mul_inv_cancel]

/-- On neighbouring strands, `A i (i + 1)` is the square of the generator `σ i`. -/
theorem A_adjacent (i : Fin (n - 1)) :
    A (⟨i.val, by omega⟩ : Fin n) ⟨i.val + 1, by omega⟩ = σ i ^ 2 := by
  rw [A_of_lt (by simp [Fin.lt_def])]
  simp only
  rw [List.drop_eq_nil_of_le (by simp)]
  simp

/-- The recursion in the second strand: `A s (t + 1) = σ t * A s t * (σ t)⁻¹` for `s < t`. -/
theorem A_succ_right {s t : Fin n} (h : s < t) (ht : t.val + 1 < n) :
    A s ⟨t.val + 1, ht⟩ = σ ⟨t.val, by omega⟩ * A s t * (σ ⟨t.val, by omega⟩)⁻¹ := by
  have hst : s.val < t.val := h
  have h' : s < (⟨t.val + 1, ht⟩ : Fin n) := by simp [Fin.lt_def]; omega
  rw [A_of_lt h', A_of_lt h]
  simp only
  have hlen : t.val < (generators n).length := by simp; omega
  rw [List.take_add_one, List.getElem?_eq_getElem hlen, Option.toList_some,
    List.drop_append_of_le_length (by simp; omega), List.reverse_append, List.prod_append,
    getElem_generators hlen]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.prod_singleton,
    mul_inv_rev]
  group

/-- The exponent sum of `A s t` is `2` when the two strands are distinct. -/
theorem exponentSum_A {s t : Fin n} (h : s ≠ t) :
    exponentSum n (A s t) = Multiplicative.ofAdd 2 := by
  wlog hst : s < t generalizing s t
  · rw [A_symm]
    exact this (Ne.symm h) (lt_of_le_of_ne (not_lt.mp hst) (Ne.symm h))
  rw [A_of_lt hst]
  simp only [map_mul, map_inv, map_pow]
  rw [mul_comm, ← mul_assoc, inv_mul_cancel, one_mul]
  show (exponentSum n (σ _)) ^ 2 = _
  rw [exponentSum, lift_σ]
  rfl

/-- The braid `A s t` is not trivial when the two strands are distinct. -/
theorem A_ne_one {s t : Fin n} (h : s ≠ t) : A s t ≠ 1 := by
  intro h1
  have h2 := exponentSum_A h
  rw [h1, map_one] at h2
  exact absurd (congrArg Multiplicative.toAdd h2) (by decide)

/-- The pure braid group has index `n!` in the braid group. -/
theorem index_eq (n : ℕ) : (PureBraidGroup n).index = n.factorial :=
  index_ker_toPerm n

/-- Two braids have the same permutation if and only if they lie in the same left coset of the
pure braid group. -/
theorem inv_mul_mem_iff {β γ : BraidGroup n} :
    β⁻¹ * γ ∈ PureBraidGroup n ↔ toPerm n β = toPerm n γ := by
  rw [mem_iff, map_mul, map_inv, inv_mul_eq_one]

/-- The pure braid group is the whole braid group when there is at most one strand. -/
theorem eq_top_of_le_one (h : n ≤ 1) : PureBraidGroup n = ⊤ := by
  have : Subsingleton (Equiv.Perm (Fin n)) := by
    have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 h
    infer_instance
  exact top_unique fun β _ => mem_iff.2 (Subsingleton.elim _ _)

end PureBraidGroup

end Braid
