/-
Sums over the gatherings of the elements of a multiset.
-/
import Canon.Lemmas.Combinatorics.GraphSum.Factor
import Canon.Lemmas.Combinatorics.SplitProduct

/-!
# Gatherings of the elements of a multiset

The sum over the gatherings of flags into vertices depends only on the multiset of their values.  As
a function of this multiset it is the exponential of the weight of a vertex for the split product:
inserting an element multiplies it by the weight with this element inserted.

## Main definitions

* `GraphSum.gatheringSum`: the sum over the gatherings of the elements.

## Main results

* `GraphSum.gatheringSum_map`: the sum for labelled flags.
* `GraphSum.gatheringSum_cons`: the recursion at an element.
-/

noncomputable section

open Finset SplitProduct

namespace GraphSum

variable {R : Type*} [CommRing R] [Algebra ℚ R] {A : Type*} (φ : Multiset A → R)

/-- The sum over all gatherings of the elements of a multiset into unordered vertices. -/
def gatheringSum (T : Multiset A) : R :=
  setPartitionSum φ fun j : Fin T.toList.length => T.toList[j]

/-- Any listing of the elements gives the sum. -/
theorem gatheringSum_map {H : Type*} [Fintype H] (v : H → A) :
    gatheringSum φ (univ.val.map v) = setPartitionSum φ v := by
  refine setPartitionSum_eq_of_map_eq _ _ ?_
  rw [Fin.univ_val_map]
  exact (congrArg _ List.ofFn_getElem).trans (Multiset.coe_toList _)

@[simp]
theorem gatheringSum_zero : gatheringSum φ 0 = 1 := by
  have h := gatheringSum_map φ (Empty.elim : Empty → A)
  rw [univ_eq_empty, empty_val, Multiset.map_zero] at h
  exact h.trans (setPartitionSum_empty φ _)

/-- The values may be changed along a map. -/
theorem gatheringSum_map_eq {B : Type*} (f : B → A) (T : Multiset B) :
    gatheringSum φ (T.map f) = gatheringSum (fun U => φ (U.map f)) T := by
  have h : (univ.val.map fun j : Fin T.toList.length => f T.toList[j]) = T.map f := by
    rw [show (fun j : Fin T.toList.length => f T.toList[j]) = f ∘ fun j => T.toList[j] from rfl,
      ← Multiset.map_map, Fin.univ_val_map]
    exact congrArg _ ((congrArg _ List.ofFn_getElem).trans T.coe_toList)
  rw [← h, gatheringSum_map, gatheringSum, setPartitionSum, setPartitionSum]
  simp only [labelledSum, weight, valuesAt, Multiset.map_map]
  rfl

/-- A sum over the ways to split a multiset of values is a sum over sets of labels. -/
theorem sum_map_antidiagonal {H M : Type*} [DecidableEq H] [AddCommMonoid M] (v : H → A)
    (J : Finset H) (f : Multiset A × Multiset A → M) :
    ((J.val.map v).antidiagonal.map f).sum =
      ∑ I ∈ J.powerset, f (I.val.map v, (J \ I).val.map v) := by
  induction J using Finset.induction_on generalizing f with
  | empty => simp
  | insert i J hi ih =>
    rw [insert_val_of_notMem hi, Multiset.map_cons, Multiset.antidiagonal_cons, Multiset.map_add,
      Multiset.sum_add, Multiset.map_map, Multiset.map_map, ih, ih, sum_powerset_insert hi]
    congr 1
    · refine sum_congr rfl fun I hI => ?_
      have hiI : i ∉ I := fun h => hi (mem_powerset.1 hI h)
      rw [insert_sdiff_of_notMem _ hiI, insert_val_of_notMem fun h => hi (mem_sdiff.1 h).1,
        Multiset.map_cons]
      rfl
    · refine sum_congr rfl fun I hI => ?_
      have hiI : i ∉ I := fun h => hi (mem_powerset.1 hI h)
      rw [insert_sdiff_insert, sdiff_insert_of_notMem hi, insert_val_of_notMem hiI,
        Multiset.map_cons]
      rfl

variable {φ}

/-- **The recursion at an element**: the sum is the exponential of the weight of a vertex. -/
theorem gatheringSum_cons (hφ : φ 0 = 0) (x : A) (T : Multiset A) :
    gatheringSum φ (x ::ₘ T) = splitMul (fun U => φ (x ::ₘ U)) (gatheringSum φ) T := by
  classical
  obtain ⟨n, v, rfl⟩ : ∃ (n : ℕ) (v : Fin n → A), univ.val.map v = T :=
    ⟨_, fun j : Fin T.toList.length => T.toList[j], by
      rw [Fin.univ_val_map]
      exact (congrArg _ List.ofFn_getElem).trans T.coe_toList⟩
  let W : Option (Fin n) → A := fun h => h.elim x v
  have hW : ∀ J : Finset (Fin n), (insertNone J).val.map W = x ::ₘ J.val.map v := fun J => by
    simp [insertNone, W, Function.comp_def]
  have hu : univ.val.map W = x ::ₘ univ.val.map v := hW univ
  rw [← hu, gatheringSum_map, setPartitionSum_eq_sum hφ none, splitMul, sum_map_antidiagonal,
    powerset_univ]
  refine (sum_of_injOn insertNone insertNone.injective.injOn (fun _ _ => mem_univ _)
    (fun U _ hU => if_neg fun h => hU ⟨eraseNone U, mem_univ _, ?_⟩) fun J _ => ?_).symm
  · ext i
    cases i <;> simp [h]
  · rw [if_pos (by simp), hW, ← gatheringSum_map]
    refine congrArg₂ (· * ·) rfl (congrArg _ (Eq.symm ?_))
    rw [univ_eq_attach, attach_val]
    refine ((Multiset.attach_map_val' _ W).trans (congrArg
      (fun S : Finset (Option (Fin n)) => S.val.map W) (Finset.ext fun h => ?_ :
        _ = (univ \ J).map Function.Embedding.some))).trans ?_
    · cases h <;> simp
    · rw [map_val, Multiset.map_map]
      rfl

end GraphSum
