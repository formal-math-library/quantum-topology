import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.Garside.PermBraid
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Sorting braids

Let `m + 1` strands stand side by side, the strand in the place `k` at the height `ζ k`. The
sorting braid `Braid.sortBraid ζ` is the positive permutation braid that brings the strands into
the order of decreasing heights (strands of the same height keep their order). It measures how
far the order of the places is from the order of the heights.

If the strands in two neighbouring places `i`, `i + 1` are at different heights and exchange their
places, the sorting braid changes by the generator `σ i` or its inverse, according to which of
the two strands is the higher one (`Braid.sortBraid_eq_σ_mul`, `Braid.sortBraid_eq_σ_inv_mul`).
Consequently the quotient of the sorting braids before and after a permutation `v` of the places
depends only on the order of the heights of those pairs of strands whose order is reversed by `v`
(`Braid.sortBraid_mul_inv_congr`).

These facts are the algebra behind the statement that a braid all of whose crossings respect a
fixed ranking of the strands by height is determined by its permutation.
-/

namespace Braid

open Garside.Perm

variable {m : ℕ} {α : Type*} [LinearOrder α]

/-- The Artin generators of the braid group on `m + 1` strands satisfy the braid relations. -/
theorem braidRel_σ (m : ℕ) : BraidRel fun i : Fin m => BraidGroup.σ (n := m + 1) i where
  comm _ _ h := BraidGroup.σ_comm h
  braid _ _ h := BraidGroup.σ_braid h

/-- The sorting braid of the heights `ζ` of `m + 1` strands standing side by side: the positive
permutation braid of the permutation that sorts the places by decreasing height, places of the
same height keeping their order. -/
noncomputable def sortBraid (ζ : Fin (m + 1) → α) : BraidGroup (m + 1) :=
  permBraid (fun i : Fin m => BraidGroup.σ (n := m + 1) i)
    (Tuple.sort fun k => OrderDual.toDual (ζ k))

/-- If the values of a tuple at the neighbouring places `i`, `i + 1` are different, the permutation
that sorts the tuple is the one that sorts the tuple with the two values exchanged, followed by
the transposition of `i` and `i + 1`. -/
theorem sort_eq_adjSwap_mul (f : Fin (m + 1) → α) (i : Fin m)
    (h : f i.castSucc ≠ f i.succ) :
    Tuple.sort f = adjSwap i * Tuple.sort (f ∘ adjSwap i) := by
  symm
  rw [Tuple.eq_sort_iff]
  refine ⟨?_, fun j k hjk hf => ?_⟩
  · have h1 := Tuple.monotone_sort (f ∘ adjSwap i)
    exact h1
  · have h1 : Tuple.sort (f ∘ adjSwap i) j < Tuple.sort (f ∘ adjSwap i) k :=
      (Tuple.eq_sort_iff.1 (rfl : Tuple.sort (f ∘ adjSwap i) = _)).2 j k hjk hf
    refine adjSwap_lt_adjSwap h1 ?_
    rintro ⟨h2, h3⟩
    apply h
    simp only [Equiv.Perm.coe_mul, Function.comp_apply] at hf
    rw [h2, h3] at hf
    simpa using hf.symm

/-- In the permutation that sorts a tuple, a place with a smaller value comes before a place with
a larger value. -/
theorem sort_symm_lt_of_lt {n : ℕ} (f : Fin n → α) {a b : Fin n}
    (h : f a < f b) : (Tuple.sort f)⁻¹ a < (Tuple.sort f)⁻¹ b := by
  by_contra hcon
  have h1 := Tuple.monotone_sort f (not_lt.1 hcon)
  simp only [Function.comp_apply, Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at h1
  exact absurd h (not_lt.2 h1)

/-- If the strand in the place `i` is lower than the strand in the place `i + 1`, the sorting braid
is the generator `σ i` followed by the sorting braid of the heights with the two strands
exchanged. -/
theorem sortBraid_eq_σ_mul (ζ : Fin (m + 1) → α) (i : Fin m) (h : ζ i.castSucc < ζ i.succ) :
    sortBraid ζ = BraidGroup.σ (n := m + 1) i * sortBraid (ζ ∘ adjSwap i) := by
  have h1 : (fun k => OrderDual.toDual (ζ k)) i.castSucc ≠
      (fun k => OrderDual.toDual (ζ k)) i.succ := by
    simp only [ne_eq, EmbeddingLike.apply_eq_iff_eq]
    exact h.ne
  have h2 : ((fun k => OrderDual.toDual (ζ k)) ∘ adjSwap i) =
      fun k => OrderDual.toDual ((ζ ∘ adjSwap i) k) := rfl
  have h3 : (Tuple.sort fun k => OrderDual.toDual ((ζ ∘ adjSwap i) k))⁻¹ i.castSucc <
      (Tuple.sort fun k => OrderDual.toDual ((ζ ∘ adjSwap i) k))⁻¹ i.succ := by
    apply sort_symm_lt_of_lt
    simp only [Function.comp_apply, adjSwap_castSucc, adjSwap_succ, OrderDual.toDual_lt_toDual]
    exact h
  unfold sortBraid
  rw [sort_eq_adjSwap_mul (fun k => OrderDual.toDual (ζ k)) i h1, h2,
    permBraid_mul (braidRel_σ m),
    permBraid_adjSwap (braidRel_σ m)]
  rw [invCount_adjSwap_mul_of_lt h3, invCount_adjSwap, add_comm]

/-- If the strand in the place `i` is higher than the strand in the place `i + 1`, the sorting
braid is the inverse of the generator `σ i` followed by the sorting braid of the heights with the
two strands exchanged. -/
theorem sortBraid_eq_σ_inv_mul (ζ : Fin (m + 1) → α) (i : Fin m) (h : ζ i.succ < ζ i.castSucc) :
    sortBraid ζ = (BraidGroup.σ (n := m + 1) i)⁻¹ * sortBraid (ζ ∘ adjSwap i) := by
  have h1 := sortBraid_eq_σ_mul (ζ ∘ adjSwap i) i (by simpa using h)
  have h2 : (ζ ∘ adjSwap i) ∘ adjSwap i = ζ := by
    funext k
    simp
  rw [h2] at h1
  rw [h1, inv_mul_cancel_left]

/-- The quotient of the sorting braids before and after a permutation `v` of the places depends
only on the order of the heights of the pairs of strands whose order is reversed by `v`: if two
height functions order each of these pairs strictly and in the same way, they give the same
quotient. -/
theorem sortBraid_mul_inv_congr (ζ₁ ζ₂ : Fin (m + 1) → α) (v : Equiv.Perm (Fin (m + 1)))
    (h : ∀ j k, j < k → v k < v j →
      (ζ₁ j < ζ₁ k ∧ ζ₂ j < ζ₂ k) ∨ (ζ₁ k < ζ₁ j ∧ ζ₂ k < ζ₂ j)) :
    sortBraid ζ₁ * (sortBraid (ζ₁ ∘ ⇑v⁻¹))⁻¹ = sortBraid ζ₂ * (sortBraid (ζ₂ ∘ ⇑v⁻¹))⁻¹ := by
  induction hn : invCount v using Nat.strong_induction_on generalizing ζ₁ ζ₂ v with
  | _ n ih =>
    by_cases hv : v = 1
    · subst hv
      simp
    · obtain ⟨i, hi⟩ := exists_descent_of_ne_one hv
      have hcount := invCount_mul_adjSwap_of_gt hi
      have hcomp : ∀ ζ : Fin (m + 1) → α, (ζ ∘ adjSwap i) ∘ ⇑(v * adjSwap i)⁻¹ = ζ ∘ ⇑v⁻¹ := by
        intro ζ
        funext k
        simp [mul_inv_rev]
      have hrec := ih (invCount (v * adjSwap i)) (Nat.lt_of_succ_le (hcount.le.trans_eq hn))
          (ζ₁ ∘ adjSwap i) (ζ₂ ∘ adjSwap i)
        (v * adjSwap i) (fun j k hjk hvjk => by
          have hne : ¬(j = i.castSucc ∧ k = i.succ) := by
            rintro ⟨rfl, rfl⟩
            simp only [Equiv.Perm.coe_mul, Function.comp_apply, adjSwap_succ,
              adjSwap_castSucc] at hvjk
            exact lt_asymm hi hvjk
          exact h _ _ (adjSwap_lt_adjSwap hjk hne) hvjk) rfl
      rw [hcomp, hcomp] at hrec
      rcases h _ _ (Fin.castSucc_lt_succ (i := i)) hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [sortBraid_eq_σ_mul ζ₁ i h1, sortBraid_eq_σ_mul ζ₂ i h2, mul_assoc, mul_assoc, hrec]
      · rw [sortBraid_eq_σ_inv_mul ζ₁ i h1, sortBraid_eq_σ_inv_mul ζ₂ i h2, mul_assoc, mul_assoc,
          hrec]

end Braid
