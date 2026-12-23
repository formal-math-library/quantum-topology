import Mathlib.Order.Preorder.Chain
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Layers of non-negative weights

Non-negative weights with finite support are in exactly one way a positive combination of the
indicators of a chain of nonempty sets: the sets are those above each level. So the barycentric
coordinates of a simplex are piecewise linearly those of its barycentric subdivision.

Everything here serves the proof that the orbifold of a defect theory is a closed theory.

## Main definitions

* `DefectTQFT.layerSum`: a combination of indicators.

## Main results

* `DefectTQFT.exists_layerSum`, `DefectTQFT.layerSum_injective`: existence and uniqueness.
-/

open Finset

namespace DefectTQFT

variable {ι : Type*} [DecidableEq ι]

/-- The combination with coefficients `a` of the indicators of the sets in `C`. -/
noncomputable def layerSum (C : Finset (Finset ι)) (a : Finset ι → ℝ) (v : ι) : ℝ :=
  ∑ r ∈ C, if v ∈ r then a r else 0

/-- The union of a nonempty chain is a member. -/
theorem biUnion_mem_of_isChain {C : Finset (Finset ι)}
    (hC : IsChain (· ⊆ ·) (C : Set (Finset ι))) (hne : C.Nonempty) : C.biUnion id ∈ C := by
  obtain ⟨U, hU, hmax⟩ := C.exists_max_image Finset.card hne
  suffices e : C.biUnion id = U from e ▸ hU
  refine subset_antisymm (biUnion_subset.2 fun r hr => ?_) (subset_biUnion_of_mem id hU)
  rcases hC.total hU hr with h | h
  · exact (eq_of_subset_of_card_le h (hmax r hr)).ge
  · exact h

/-- A positive combination vanishes off the union. -/
theorem layerSum_eq_zero {C : Finset (Finset ι)} {a : Finset ι → ℝ} {v : ι}
    (hv : v ∉ C.biUnion id) : layerSum C a v = 0 :=
  sum_eq_zero fun r hr => if_neg fun h => hv (mem_biUnion.2 ⟨r, hr, h⟩)

/-- A positive combination is positive on the union. -/
theorem layerSum_pos {C : Finset (Finset ι)} {a : Finset ι → ℝ} (ha : ∀ r ∈ C, 0 < a r) {v : ι}
    (hv : v ∈ C.biUnion id) : 0 < layerSum C a v := by
  obtain ⟨r, hr, hvr⟩ := mem_biUnion.1 hv
  refine sum_pos' (fun s hs => ?_) ⟨r, hr, by rw [if_pos (show v ∈ r from hvr)]; exact ha r hr⟩
  split_ifs
  · exact (ha s hs).le
  · exact le_rfl

/-- The coefficient of the union is the least value on it. -/
theorem layerSum_top {C : Finset (Finset ι)} {a : Finset ι → ℝ}
    (hC : IsChain (· ⊆ ·) (C : Set (Finset ι))) (hne : C.Nonempty)
    (hCne : ∀ r ∈ C, r.Nonempty) (ha : ∀ r ∈ C, 0 < a r) :
    (∀ v ∈ C.biUnion id, a (C.biUnion id) ≤ layerSum C a v) ∧
      ∃ v ∈ C.biUnion id, layerSum C a v = a (C.biUnion id) := by
  have hU := biUnion_mem_of_isChain hC hne
  refine ⟨fun v hv => ?_, ?_⟩
  · refine le_trans (le_of_eq (if_pos hv).symm)
      (single_le_sum (f := fun r => if v ∈ r then a r else 0) (fun s hs => ?_) hU)
    split_ifs
    · exact (ha s hs).le
    · exact le_rfl
  · obtain ⟨v, hv, hv'⟩ : ∃ v ∈ C.biUnion id, v ∉ (C.erase (C.biUnion id)).biUnion id := by
      by_cases h : (C.erase (C.biUnion id)).Nonempty
      · have hm := biUnion_mem_of_isChain (hC.mono (coe_subset.2 (erase_subset _ _))) h
        refine exists_of_ssubset (Finset.ssubset_iff_subset_ne.2
          ⟨biUnion_subset_biUnion_of_subset_left _
          (erase_subset _ _), (mem_erase.1 hm).1⟩)
      · obtain ⟨v, hv⟩ := hCne _ hU
        rw [not_nonempty_iff_eq_empty] at h
        exact ⟨v, hv, by simp [h]⟩
    refine ⟨v, hv, ?_⟩
    rw [layerSum, ← add_sum_erase _ _ hU, if_pos hv]
    exact add_eq_left.2 (layerSum_eq_zero hv')

/-- Non-negative weights on a finite set are a positive combination of a chain. -/
theorem exists_layerSum (F : Finset ι) (y : ι → ℝ) (hy : ∀ v ∈ F, 0 < y v)
    (hy0 : ∀ v ∉ F, y v = 0) :
    ∃ (C : Finset (Finset ι)) (a : Finset ι → ℝ), IsChain (· ⊆ ·) (C : Set (Finset ι)) ∧
      (∀ r ∈ C, r ⊆ F ∧ r.Nonempty ∧ 0 < a r) ∧ layerSum C a = y := by
  induction F using Finset.strongInduction generalizing y with
  | H F ih =>
    rcases F.eq_empty_or_nonempty with rfl | hF
    · exact ⟨∅, 0, by simp [IsChain], by simp, funext fun v => by simp [layerSum, hy0 v]⟩
    obtain ⟨w, hw, hmin⟩ := F.exists_min_image y hF
    set y' : ι → ℝ := fun v => if v ∈ F then y v - y w else 0 with hy'
    set F' := F.filter fun v => y w < y v with hF'
    have hss : F' ⊂ F := filter_ssubset.2 ⟨w, hw, lt_irrefl _⟩
    obtain ⟨C, a, hC, hCF, hsum⟩ := ih F' hss y'
      (fun v hv => by
        obtain ⟨hvF, hlt⟩ := mem_filter.1 hv
        simpa [hy', hvF] using hlt)
      (fun v hv => by
        by_cases hvF : v ∈ F
        · simp only [hy', if_pos hvF]
          have := hmin v hvF
          have : ¬ y w < y v := fun h => hv (mem_filter.2 ⟨hvF, h⟩)
          linarith
        · simp [hy', hvF])
    have hFC : F ∉ C := fun h => hss.not_subset (hCF F h).1
    classical
    refine ⟨insert F C, Function.update a F (y w), ?_, fun r hr => ?_, funext fun v => ?_⟩
    · rw [coe_insert]
      exact hC.insert fun r hr _ => Or.inr ((hCF r hr).1.trans hss.subset)
    · rcases mem_insert.1 hr with rfl | hr
      · exact ⟨subset_rfl, hF, by rw [Function.update_self]; exact hy w hw⟩
      · refine ⟨(hCF r hr).1.trans hss.subset, (hCF r hr).2.1, ?_⟩
        rw [Function.update_of_ne fun h : r = F => hFC (h ▸ hr)]
        exact (hCF r hr).2.2
    · rw [layerSum, sum_insert hFC, Function.update_self]
      have e : ∀ r ∈ C, (if v ∈ r then Function.update a F (y w) r else 0) =
          if v ∈ r then a r else 0 := fun r hr => by
        rw [Function.update_of_ne fun h : r = F => hFC (h ▸ hr)]
      rw [sum_congr rfl e, ← layerSum, hsum]
      by_cases hv : v ∈ F <;> simp [hy', hv, hy0]

/-- The chain and the positive coefficients are determined by the weights. -/
theorem layerSum_injective {C C' : Finset (Finset ι)} {a a' : Finset ι → ℝ}
    (hC : IsChain (· ⊆ ·) (C : Set (Finset ι))) (hC' : IsChain (· ⊆ ·) (C' : Set (Finset ι)))
    (ha : ∀ r ∈ C, r.Nonempty ∧ 0 < a r) (ha' : ∀ r ∈ C', r.Nonempty ∧ 0 < a' r)
    (h : layerSum C a = layerSum C' a') : C = C' ∧ ∀ r ∈ C, a r = a' r := by
  induction C using Finset.strongInduction generalizing C' with
  | H C ih =>
    have hUnion : C.biUnion id = C'.biUnion id := by
      ext v
      refine ⟨fun hv => ?_, fun hv => ?_⟩ <;> by_contra hn
      · exact (layerSum_pos (fun r hr => (ha r hr).2) hv).ne'
          ((congrFun h v).trans (layerSum_eq_zero hn))
      · exact (layerSum_pos (fun r hr => (ha' r hr).2) hv).ne'
          ((congrFun h v).symm.trans (layerSum_eq_zero hn))
    rcases C.eq_empty_or_nonempty with rfl | hne
    · refine ⟨(eq_empty_of_forall_notMem fun r hr => ?_).symm, by simp⟩
      obtain ⟨v, hv⟩ := (ha' r hr).1
      simpa [← hUnion] using mem_biUnion.2 ⟨r, hr, (show v ∈ id r from hv)⟩
    have hne' : C'.Nonempty := by
      obtain ⟨r, hr⟩ := hne
      obtain ⟨v, hv⟩ := (ha r hr).1
      obtain ⟨r', hr', -⟩ := mem_biUnion.1
        (hUnion ▸ mem_biUnion.2 ⟨r, hr, (show v ∈ id r from hv)⟩)
      exact ⟨r', hr'⟩
    have hU := biUnion_mem_of_isChain hC hne
    have hU' : C.biUnion id ∈ C' := hUnion ▸ biUnion_mem_of_isChain hC' hne'
    obtain ⟨hle, v, hv, hval⟩ := layerSum_top hC hne (fun r hr => (ha r hr).1)
      (fun r hr => (ha r hr).2)
    obtain ⟨hle', v', hv', hval'⟩ := layerSum_top hC' hne' (fun r hr => (ha' r hr).1)
      (fun r hr => (ha' r hr).2)
    have htop : a (C.biUnion id) = a' (C.biUnion id) := by
      rw [← hUnion] at hle' hv' hval'
      have h1 := hle' v hv
      rw [← h, hval] at h1
      have h2 := hle v' hv'
      rw [h, hval'] at h2
      exact le_antisymm h2 h1
    obtain ⟨he, hae⟩ := ih _ (erase_ssubset hU) (hC.mono (coe_subset.2 (erase_subset _ _)))
      (hC'.mono (coe_subset.2 (erase_subset (C.biUnion id) C')))
      (fun r hr => ha r (mem_of_mem_erase hr)) (fun r hr => ha' r (mem_of_mem_erase hr))
      (funext fun w => by
        have hw := congrFun h w
        rw [layerSum, layerSum, ← add_sum_erase _ _ hU, ← add_sum_erase _ _ hU', htop] at hw
        exact add_left_cancel hw)
    refine ⟨by rw [← insert_erase hU, he, insert_erase hU'], fun r hr => ?_⟩
    by_cases hrU : r = C.biUnion id
    · rw [hrU, htop]
    · exact hae r (mem_erase.2 ⟨hrU, hr⟩)

end DefectTQFT
