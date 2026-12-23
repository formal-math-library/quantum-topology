/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Sums over assignments of indices

A contraction of tensors is a sum, over the assignments of an index below `r i` to every slot `i`
in a finite set `S`, of a product of entries.  We keep the assignments as functions on all slots,
equal to a given one `β` off `S`, so that a local change of the slots and of the factors at them
is a change of `S` and of the summand only.

## Main definitions

* `DefectTQFT.indexSum S r F β`: the sum.

## Main results

* `DefectTQFT.indexSum_union`: summing over two disjoint sets of slots in turn;
* `DefectTQFT.indexSum_eq_of_local`: a local change that keeps the local contraction keeps the sum;
* `DefectTQFT.indexSum_image`: the sum over a family of indices in `Fin`.
-/

open Finset

namespace DefectTQFT

variable {ι : Type*} [DecidableEq ι] {R : Type*} [CommSemiring R]

/-- The sum of `F` over the assignments that are below `r` on `S` and equal to `β` off `S`. -/
def indexSum (S : Finset ι) (r : ι → ℕ) (F : (ι → ℕ) → R) (β : ι → ℕ) : R :=
  ∑ a ∈ S.pi fun i => range (r i), F fun i => if h : i ∈ S then a i h else β i

variable {S T C L L' : Finset ι} {r : ι → ℕ} {F F' G H H' : (ι → ℕ) → R} {β : ι → ℕ}

/-- Summands that agree on the assignments have equal sums. -/
theorem indexSum_congr (h : ∀ α, (∀ i ∈ S, α i < r i) → (∀ i ∉ S, α i = β i) → F α = F' α) :
    indexSum S r F β = indexSum S r F' β := by
  refine sum_congr rfl fun a ha => h _ (fun i hi => ?_) fun i hi => dif_neg hi
  simpa [dif_pos hi] using mem_pi.1 ha i hi

/-- No slots leave the summand at `β`. -/
@[simp]
theorem indexSum_empty : indexSum ∅ r F β = F β := by
  simp [indexSum]

/-- A slot outside the others is summed first. -/
theorem indexSum_insert {i : ι} (hi : i ∉ S) :
    indexSum (insert i S) r F β =
      ∑ v ∈ range (r i), indexSum S r F (Function.update β i v) := by
  rw [indexSum, pi_insert hi, sum_biUnion]
  · refine sum_congr rfl fun v _ => ?_
    rw [sum_image fun _ _ _ _ h => Pi.cons_injective hi h]
    refine sum_congr rfl fun a _ => congrArg F (funext fun j => ?_)
    rcases eq_or_ne j i with rfl | hj
    · rw [dif_pos (mem_insert_self _ _), dif_neg hi, Pi.cons_same, Function.update_self]
    · by_cases hjS : j ∈ S
      · rw [dif_pos (mem_insert_of_mem hjS), dif_pos hjS, Pi.cons_ne hj.symm]
      · rw [dif_neg (by simp [hj, hjS]), dif_neg hjS, Function.update_of_ne hj]
  · intro v _ w _ hvw
    refine disjoint_left.2 fun a ha ha' => hvw ?_
    obtain ⟨b, _, rfl⟩ := mem_image.1 ha
    obtain ⟨c, _, hc⟩ := mem_image.1 ha'
    have h := congrFun (congrFun hc i) (mem_insert_self _ _)
    rwa [Pi.cons_same, Pi.cons_same, eq_comm] at h

/-- Two disjoint sets of slots may be summed in turn. -/
theorem indexSum_union (hST : Disjoint S T) :
    indexSum (S ∪ T) r F β = indexSum S r (fun α => indexSum T r F α) β := by
  induction S using Finset.induction generalizing β with
  | empty => simp
  | @insert i S hi ih =>
    obtain ⟨hiT, hST'⟩ := disjoint_insert_left.1 hST
    rw [insert_union, indexSum_insert (by simp [hi, hiT]), indexSum_insert hi]
    exact sum_congr rfl fun v _ => ih hST'

/-- A factor that ignores the slots comes out of the sum. -/
theorem indexSum_mul (h : ∀ α, (∀ i ∉ S, α i = β i) → G α = G β) :
    indexSum S r (fun α => G α * F α) β = G β * indexSum S r F β := by
  rw [indexSum, indexSum, mul_sum]
  exact sum_congr rfl fun a _ => by rw [h _ fun i hi => dif_neg hi]

/-- Replacing the slots `L` by `L'` and the factor at them by one with the same local contraction
keeps the sum. -/
theorem indexSum_eq_of_local (hL : Disjoint C L) (hL' : Disjoint C L')
    (hF : ∀ α, F α = G α * H α) (hF' : ∀ α, F' α = G α * H' α)
    (hG : ∀ α α', (∀ i ∉ L, α i = α' i) → G α = G α')
    (hG' : ∀ α α', (∀ i ∉ L', α i = α' i) → G α = G α')
    (hloc : ∀ α, (∀ i ∈ C, α i < r i) → (∀ i ∉ C, α i = β i) →
      indexSum L r H α = indexSum L' r H' α) :
    indexSum (C ∪ L) r F β = indexSum (C ∪ L') r F' β := by
  rw [indexSum_union hL, indexSum_union hL']
  refine indexSum_congr fun α h₁ h₂ => ?_
  rw [indexSum_congr (F' := fun γ => G γ * H γ) fun γ _ _ => hF γ,
    indexSum_congr (F := F') (F' := fun γ => G γ * H' γ) fun γ _ _ => hF' γ,
    indexSum_mul fun γ h => hG γ α h, indexSum_mul fun γ h => hG' γ α h, hloc α h₁ h₂]

/-- Renaming the slots by a map that is injective on them. -/
theorem indexSum_map {κ : Type*} [DecidableEq κ] {e : ι → κ} (he : Set.InjOn e S) {r' : κ → ℕ}
    (hr : ∀ i ∈ S, r' (e i) = r i) {F : (κ → ℕ) → R} {β' : κ → ℕ}
    (hF : ∀ α α', (∀ i ∈ S, α i < r i) → (∀ i ∉ S, α i = β i) → (∀ i ∈ S, α' (e i) = α i) →
      (∀ j ∉ S.image e, α' j = β' j) → F α' = G α) :
    indexSum (S.image e) r' F β' = indexSum S r G β := by
  refine sum_bij (fun a _ i hi => a (e i) (mem_image_of_mem e hi)) ?_ ?_ ?_ fun a ha => ?_
  · intro a ha
    exact mem_pi.2 fun i hi => mem_range.2
      ((mem_range.1 (mem_pi.1 ha _ _)).trans_eq (hr i hi))
  · intro a _ a' _ h
    funext j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hj
    exact congrFun (congrFun h i) hi
  · intro b hb
    refine ⟨fun j hj => b _ (mem_image.1 hj).choose_spec.1,
      mem_pi.2 fun j hj => ?_, funext fun i => funext fun hi => ?_⟩
    · obtain ⟨h, hj'⟩ := (mem_image.1 hj).choose_spec
      exact mem_range.2 ((mem_range.1 (mem_pi.1 hb _ h)).trans_eq
        ((hr _ h).symm.trans (congrArg r' hj')))
    · obtain ⟨h, hi'⟩ := (mem_image.1 (mem_image_of_mem e hi)).choose_spec
      have := he h hi hi'
      congr!
  · refine hF _ _ (fun i hi => ?_) (fun i hi => dif_neg hi) (fun i hi => ?_) fun j hj => dif_neg hj
    · rw [dif_pos hi]
      exact (mem_range.1 (mem_pi.1 ha _ _)).trans_eq (hr i hi)
    · rw [dif_pos (mem_image_of_mem e hi), dif_pos hi]

/-- The sum over the slots `e '' I` as a sum over families of indices. -/
theorem indexSum_image {I : Type*} [Fintype I] [DecidableEq I] {e : I → ι}
    (he : Function.Injective e) (m : I → ℕ) (hm : ∀ i, r (e i) = m i) (f : (∀ i, Fin (m i)) → R)
    (hF : ∀ (a : ∀ i, Fin (m i)) (α : ι → ℕ),
      (∀ i, α (e i) = a i) → (∀ j ∉ Set.range e, α j = β j) → F α = f a) :
    indexSum (univ.image e) r F β = ∑ a, f a := by
  refine sum_bij (fun a ha i => ⟨a (e i) (mem_image_of_mem e (mem_univ i)),
    (mem_range.1 (mem_pi.1 ha _ _)).trans_eq (hm i)⟩) (fun a _ => mem_univ _) ?_ ?_ fun a _ =>
      hF _ _ (fun i => dif_pos (mem_image_of_mem e (mem_univ i))) fun j hj => dif_neg fun h => ?_
  · intro a _ a' _ h
    funext j hj
    obtain ⟨i, -, rfl⟩ := mem_image.1 hj
    exact Fin.mk.inj (congrFun h i)
  · intro b _
    refine ⟨fun j hj => b (mem_image.1 hj).choose, mem_pi.2 fun j hj => ?_, funext fun i => ?_⟩
    · obtain ⟨-, hj'⟩ := (mem_image.1 hj).choose_spec
      exact mem_range.2 ((b _).2.trans_eq ((hm _).symm.trans (congrArg r hj')))
    · have hi := (mem_image.1 (mem_image_of_mem e (mem_univ i))).choose_spec.2
      exact Fin.ext (congrArg (fun i => (b i : ℕ)) (he hi))
  · obtain ⟨i, -, rfl⟩ := mem_image.1 h
    exact hj ⟨i, rfl⟩

end DefectTQFT
