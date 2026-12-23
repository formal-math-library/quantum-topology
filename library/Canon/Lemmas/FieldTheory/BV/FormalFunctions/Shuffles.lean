/-
Shuffles as divisions of a list into two parts.
-/
import Canon.Lemmas.FieldTheory.BV.Tensor
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.PartSums
import Mathlib.Data.Fintype.Sort

/-!
# Shuffles and divisions

The shuffles of all sizes that add up to `m` are the ways to give the places `0, …, m - 1` to two
parts, and their Koszul sign is that of exchanging the two parts.

## Main definitions

* `BVTheory.partOf`: the division of a permutation.

## Main results

* `BVTheory.sum_antidiagonal_partOf`: the shuffles are the divisions.
* `BVTheory.prod_inversions_shuffle`: the signs.

This file contains lemmas and auxiliary definitions only.
-/

open Finset

noncomputable section

universe u

namespace BVTheory

open QuantisationTheory.BVBFV (partPositions)

/-- The places of a part, by an increasing map. -/
theorem partPositions_eq_ofFn {m k : ℕ} {f : Fin m → Bool} {b : Bool} {g : Fin k → Fin m}
    (hg : StrictMono g) (h : ∀ i, f i = b ↔ ∃ j, g j = i) : partPositions f b = List.ofFn g := by
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) ((List.pairwise_lt_finRange m).filter _)
    (List.pairwise_ofFn.2 fun _ _ hij => hg hij) fun i => ?_
  simp [partPositions, h, List.mem_ofFn]

/-- The part of a place under a permutation: the first `a` places are the first part. -/
def partOf {a b m : ℕ} (h : a + b = m) (π : Equiv.Perm (Fin (a + b))) (i : Fin m) : Bool :=
  decide (a ≤ (π (Fin.cast h.symm i) : ℕ))

section Parts

variable {a b m : ℕ} {h : a + b = m} {π : Equiv.Perm (Fin (a + b))}

/-- The places of the first part. -/
theorem partOf_eq_false_iff {i : Fin m} :
    partOf h π i = false ↔ ∃ j, Fin.cast h (π.symm (Fin.castAdd b j)) = i := by
  subst h
  simp only [partOf, Fin.cast_eq_self, decide_eq_false_iff_not, not_le, Equiv.symm_apply_eq]
  exact ⟨fun h => ⟨⟨π i, h⟩, rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.2⟩

/-- The places of the second part. -/
theorem partOf_eq_true_iff {i : Fin m} :
    partOf h π i = true ↔ ∃ j, Fin.cast h (π.symm (Fin.natAdd a j)) = i := by
  subst h
  simp only [partOf, Fin.cast_eq_self, decide_eq_true_eq, Equiv.symm_apply_eq]
  refine ⟨fun h => ⟨⟨π i - a, by omega⟩, Fin.ext ?_⟩, fun ⟨j, hj⟩ => hj ▸ Nat.le_add_right a j⟩
  simp [h]

end Parts

/-- **The shuffles are the divisions into parts of given sizes.** -/
theorem sum_shuffles_partOf {A : Type*} [AddCommMonoid A] {a b m : ℕ} (h : a + b = m)
    (H : (Fin m → Bool) → A) :
    ∑ π ∈ shuffles a b, H (partOf h π) = ∑ f with #{i | f i = false} = a, H f := by
  subst h
  have hmem {π : Equiv.Perm (Fin (a + b))} : π ∈ shuffles a b ↔
      StrictMono (π.symm ∘ Fin.castAdd b) ∧ StrictMono (π.symm ∘ Fin.natAdd a) := by
    simp [shuffles]
  have h1 (π : Equiv.Perm (Fin (a + b))) : #{i | partOf rfl π i = false} = a := by
    have : ({i | partOf rfl π i = false} : Finset (Fin (a + b))) =
        univ.map ⟨π.symm ∘ Fin.castAdd b, π.symm.injective.comp (Fin.castAdd_injective a b)⟩ := by
      ext i
      simp [partOf_eq_false_iff]
    rw [this, card_map, card_univ, Fintype.card_fin]
  have h2 (f : Fin (a + b) → Bool) (hf : #{i | f i = false} = a) :
      #({i | f i = false} : Finset (Fin (a + b)))ᶜ = b := by
    rw [card_compl, Fintype.card_fin, hf, Nat.add_sub_cancel_left]
  refine Finset.sum_nbij (partOf rfl) (fun π _ => by simp [h1]) (fun π hπ π' hπ' hf => ?_)
    (fun f hf => ?_) fun _ _ => rfl
  · have h3 {π : Equiv.Perm (Fin (a + b))} (hπ : π ∈ shuffles a b) (f) (hf : partOf rfl π = f)
        (hfa : #{i | f i = false} = a) : π.symm = finSumFinEquiv.symm.trans
          (finSumEquivOfFinset hfa (h2 f hfa)) := by
      subst hf
      refine Equiv.ext fun i => Fin.addCases (fun j => ?_) (fun j => ?_) i
      · have := congrFun (orderEmbOfFin_unique hfa (f := π.symm ∘ Fin.castAdd b)
          (fun j => by simp [partOf_eq_false_iff]) (hmem.1 hπ).1) j
        simpa using this
      · have := congrFun (orderEmbOfFin_unique (h2 _ hfa) (f := π.symm ∘ Fin.natAdd a)
          (fun j => by simp [partOf_eq_true_iff]) (hmem.1 hπ).2) j
        simpa using this
    have := (h3 hπ _ hf (h1 π')).trans (h3 hπ' _ rfl (h1 π')).symm
    exact Equiv.symm_bijective.injective this
  · have hfa : #{i | f i = false} = a := by simpa using hf
    let e := finSumEquivOfFinset hfa (h2 f hfa)
    refine ⟨e.symm.trans finSumFinEquiv, hmem.2 ⟨?_, ?_⟩, funext fun i => ?_⟩
    · intro i j hij
      simpa [e] using hij
    · intro i j hij
      simpa [e] using hij
    · obtain ⟨i | i, rfl⟩ := e.surjective i
      · have h4 := orderEmbOfFin_mem _ hfa i
        rw [mem_filter, ← finSumEquivOfFinset_inl hfa (h2 f hfa)] at h4
        exact (partOf_eq_false_iff.2 ⟨i, by simp [e]⟩).trans h4.2.symm
      · have h4 := orderEmbOfFin_mem _ (h2 f hfa) i
        rw [mem_compl, mem_filter, ← finSumEquivOfFinset_inr hfa (h2 f hfa)] at h4
        refine (partOf_eq_true_iff.2 ⟨i, by simp [e]⟩).trans ?_
        exact (Bool.not_eq_false _ ▸ fun h => h4 ⟨mem_univ _, h⟩ : f (e (Sum.inr i)) = true).symm

/-- **The shuffles of all sizes are the divisions into two parts.** -/
theorem sum_antidiagonal_partOf {A : Type*} [AddCommMonoid A] {m : ℕ} (H : (Fin m → Bool) → A) :
    ∑ p : antidiagonal m, ∑ π ∈ shuffles p.1.1 p.1.2, H (partOf (mem_antidiagonal.1 p.2) π) =
      ∑ f, H f := by
  simp only [sum_shuffles_partOf]
  rw [Finset.sum_coe_sort (antidiagonal m) fun p => ∑ f with #{i | f i = false} = p.1, H f,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact Finset.sum_fiberwise_of_maps_to (fun f _ => mem_range.2 (Nat.lt_succ_of_le
    ((card_le_univ _).trans (Fintype.card_fin m).le))) H

/-- **The Koszul sign of a shuffle** is that of exchanging the second part with the first. -/
theorem prod_inversions_shuffle {a b : ℕ} {π : Equiv.Perm (Fin (a + b))} (hπ : π ∈ shuffles a b)
    (D : Fin (a + b) → ℤ) :
    (∏ i, ∏ j, if i < j ∧ π j < π i then (-1 : ℝ) ^ (D i * D j) else 1) =
      ((Int.negOnePow (BVBFV.crossParity
        (List.ofFn fun j => (D (π.symm (Fin.castAdd b j)), (π.symm (Fin.castAdd b j) : ℕ)))
        (List.ofFn fun j => (D (π.symm (Fin.natAdd a j)), (π.symm (Fin.natAdd a j) : ℕ)))) : ℤˣ) :
          ℤ) := by
  have hmono : StrictMono (π.symm ∘ Fin.castAdd b) ∧ StrictMono (π.symm ∘ Fin.natAdd a) := by
    simpa [shuffles] using hπ
  have h1 (i j : Fin a) : ¬(π.symm (Fin.castAdd b i) < π.symm (Fin.castAdd b j) ∧
      Fin.castAdd b j < Fin.castAdd b i) := fun h => lt_asymm (hmono.1.lt_iff_lt.1 h.1) h.2
  have h2 (i j : Fin b) : ¬(π.symm (Fin.natAdd a i) < π.symm (Fin.natAdd a j) ∧
      Fin.natAdd a j < Fin.natAdd a i) := fun h =>
    lt_asymm (hmono.2.lt_iff_lt.1 h.1) ((Fin.strictMono_natAdd a).lt_iff_lt.1 h.2)
  have h3 (i : Fin a) (j : Fin b) : Fin.castAdd b i < Fin.natAdd a j := by
    simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega
  have h0 : (∏ i, ∏ j, if i < j ∧ π j < π i then (-1 : ℝ) ^ (D i * D j) else 1) =
      ∏ i, ∏ j, if π.symm i < π.symm j ∧ j < i then
        (-1 : ℝ) ^ (D (π.symm i) * D (π.symm j)) else 1 := by
    rw [← Equiv.prod_comp π.symm]
    refine prod_congr rfl fun i _ => ?_
    rw [← Equiv.prod_comp π.symm]
    simp only [Equiv.apply_symm_apply]
  rw [h0]
  simp only [Fin.prod_univ_add, h1, h2, h3, (h3 _ _).not_gt, and_true, and_false,
    if_false, prod_const_one, one_mul, mul_one]
  rw [prod_comm, Int.cast_negOnePow, BVBFV.crossParity]
  rw [List.map_ofFn, List.sum_ofFn, neg_one_zpow_sum]
  refine prod_congr rfl fun y _ => ?_
  have h4 (l : List (ℤ × ℕ)) (k : ℕ) : ((l.filter fun z => z.2 < k).map Prod.fst).sum =
      (l.map fun z => if z.2 < k then z.1 else 0).sum := by simp [List.sum_map_ite]
  rw [Function.comp_apply, h4, List.map_ofFn, List.sum_ofFn, mul_sum, neg_one_zpow_sum]
  refine prod_congr rfl fun x _ => ?_
  simp only [Function.comp_apply, Fin.val_fin_lt]
  split_ifs
  · rw [mul_comm]
  · simp

end BVTheory
