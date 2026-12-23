/-
Sums over the subsets of a finite set `Fin d`.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum

/-!
# Sums over the subsets of `Fin d`

Alternating sums in the theory of finite type invariants run over the subsets of the index set
`Fin d` of a family of `d` surgeries or crossing changes.  This file evaluates such sums for
`d = 0` and `d = 1`, shows that the signs alone add up to zero for `d > 0`, and splits a sum
over the subsets of `Fin (d + 1)` in two.

## Main statements

* `Finset.sum_finset_fin_zero`, `Finset.sum_finset_fin_one`: a sum over the subsets of `Fin 0`
  has one term, a sum over the subsets of `Fin 1` has two.
* `Finset.sum_neg_one_pow_card_fin`: the signs of the subsets of `Fin d` add up to zero for
  `d > 0`.
* `Finset.sum_finset_fin_succ`: a sum over the subsets of `Fin (d + 1)` splits according to
  whether the subset contains the last element.
-/

namespace Finset

/-- A sum over the subsets of the empty set has one term. -/
theorem sum_finset_fin_zero {A : Type*} [AddCommMonoid A] (f : Finset (Fin 0) → A) :
    ∑ s : Finset (Fin 0), f s = f ∅ := by
  have h : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by decide
  rw [h, Finset.sum_singleton]

/-- A sum over the subsets of a one-element set has two terms. -/
theorem sum_finset_fin_one {A : Type*} [AddCommMonoid A] (f : Finset (Fin 1) → A) :
    ∑ s : Finset (Fin 1), f s = f ∅ + f {0} := by
  have h : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
  rw [h, Finset.sum_pair (by decide)]

/-- The signs of the subsets of a non-empty finite set add up to zero. -/
theorem sum_neg_one_pow_card_fin (R : Type*) [CommRing R] {d : ℕ} (hd : 0 < d) :
    ∑ s : Finset (Fin d), (-1 : R) ^ s.card = 0 := by
  have h := Finset.sum_powerset_neg_one_pow_card_of_nonempty
    (x := (Finset.univ : Finset (Fin d))) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  rw [Finset.powerset_univ] at h
  have h2 := congrArg (Int.cast : ℤ → R) h
  push_cast at h2
  exact h2

/-- A sum over the subsets of `Fin (d + 1)` splits into the sum over the subsets which do not
contain the last element and the sum over those which do. -/
theorem sum_finset_fin_succ {A : Type*} [AddCommMonoid A] {d : ℕ}
    (f : Finset (Fin (d + 1)) → A) :
    ∑ s : Finset (Fin (d + 1)), f s =
      ∑ s : Finset (Fin d), f (s.map Fin.castSuccEmb) +
        ∑ s : Finset (Fin d), f (insert (Fin.last d) (s.map Fin.castSuccEmb)) := by
  have h2 : ∀ g : Finset (Fin (d + 1)) → A,
      ∑ t ∈ (Finset.univ.map Fin.castSuccEmb).powerset, g t =
        ∑ s : Finset (Fin d), g (s.map Fin.castSuccEmb) := by
    intro g
    refine (Finset.sum_bij (fun s _ => s.map Fin.castSuccEmb) (fun s _ => ?_) (fun s _ t _ h => ?_)
      (fun t ht => ?_) (fun s _ => rfl)).symm
    · exact Finset.mem_powerset.2 (Finset.map_subset_map.2 (Finset.subset_univ s))
    · exact Finset.map_injective _ h
    · refine ⟨Finset.univ.filter fun i => Fin.castSuccEmb i ∈ t, Finset.mem_univ _, ?_⟩
      ext k
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hi
      · intro hk
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 (Finset.mem_powerset.1 ht hk)
        exact ⟨i, hk, rfl⟩
  have h1 : (Finset.univ : Finset (Finset (Fin (d + 1)))) =
      (insert (Fin.last d) (Finset.univ.map Fin.castSuccEmb)).powerset := by
    rw [← Finset.powerset_univ, Fin.univ_castSuccEmb, Finset.cons_eq_insert]
  rw [h1, Finset.sum_powerset_insert (by simp), h2, h2]

end Finset
