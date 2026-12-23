/-
Gatherings of flags and cumulants.
-/
import Canon.Lemmas.Combinatorics.GraphSum.SetPartition
import Canon.Lemmas.Homfly.TorusKnot.RecursionLocal
import Canon.Lemmas.Homfly.TorusKnot.Splittings

/-!
# Gatherings and cumulants

A symmetric function of lists whose cumulants are the weights of the vertices is the sum over the
gatherings of the flags.

## Main results

* `GraphSum.setPartitionSum_eq_of_cumulant`: the identification.
-/

noncomputable section

open Finset Homfly.TorusKnot

namespace GraphSum

variable {R : Type*} [CommRing R] [Algebra ℚ R] {A : Type*}

/-- **Gatherings from cumulants**: if the cumulants of the symmetric `G` are the weights of the
vertices, `G` is the sum over the gatherings. -/
theorem setPartitionSum_eq_of_cumulant {φ : Multiset A → R} (hφ : φ 0 = 0) {G : List A → R}
    (hG : G [] = 1) (hperm : ∀ L L', L.Perm L' → G L = G L')
    (hc : ∀ m K, cumulant G m K = φ ↑(m :: K)) {H : Type*} [Fintype H] (w : H → A) {L : List A}
    (hL : univ.val.map w = ↑L) : setPartitionSum φ w = G L := by
  induction hn : Fintype.card H using Nat.strong_induction_on generalizing H L with
  | _ n ih =>
    classical
    rcases isEmpty_or_nonempty H with he | ⟨⟨i⟩⟩
    · have h0 : L = [] := by
        have := congrArg Multiset.card hL
        simpa [Fintype.card_eq_zero, eq_comm] using this
      rw [setPartitionSum_empty, h0, hG]
    set s : Finset H := univ.erase i with hs
    have hLs : List.Perm L (w i :: s.toList.map w) := by
      rw [← Multiset.coe_eq_coe, ← hL, ← Multiset.cons_coe, ← Multiset.map_coe,
        Finset.coe_toList, ← Multiset.map_cons]
      refine congrArg _ ?_
      rw [hs, Finset.erase_val, Multiset.cons_erase (mem_univ_val i)]
    rw [hperm _ _ hLs, ← sum_splits_cumulant G hG, setPartitionSum_eq_sum hφ i w, splitSum,
      splits_map, List.map_map]
    refine Eq.trans ?_ (sum_splits s.toList s.nodup_toList
      (fun A B => cumulant G (w i) (A.map w) * G (B.map w)) fun A A' B B' hA hB => by
        rw [hc, hc, hperm _ _ (hB.map w)]
        exact congrArg (φ · * _) (Multiset.coe_eq_coe.2 ((hA.map w).cons _))).symm
    rw [← sum_filter, Finset.toList_toFinset]
    refine Finset.sum_nbij' (fun U => U.erase i) (fun J => insert i J) (fun U hU => ?_)
      (fun J hJ => ?_) (fun U hU => ?_) (fun J hJ => ?_) fun U hU => ?_
    · exact Finset.mem_powerset.2 (Finset.erase_subset_erase i (Finset.subset_univ U))
    · exact Finset.mem_filter.2 ⟨mem_univ _, mem_insert_self i J⟩
    · exact Finset.insert_erase (Finset.mem_filter.1 hU).2
    · exact Finset.erase_insert fun h => (Finset.mem_erase.1 (Finset.mem_powerset.1 hJ h)).1 rfl
    · have hiU := (Finset.mem_filter.1 hU).2
      have hsd : s \ U.erase i = Uᶜ := by
        ext x
        by_cases hx : x = i <;> simp [hs, hx, hiU]
      rw [hc, hsd]
      congr 1
      · refine congrArg φ ?_
        rw [← Multiset.cons_coe, ← Multiset.map_coe, Finset.coe_toList, ← Multiset.map_cons,
          Finset.erase_val, Multiset.cons_erase hiU]
      · refine ih (Fintype.card ↥Uᶜ) ?_ _ ?_ rfl
        · rw [← hn, Fintype.card_coe, ← Finset.card_univ]
          exact Finset.card_lt_card (Finset.ssubset_univ_iff.2 fun e => by
            have : i ∈ Uᶜ := by rw [e]; exact mem_univ _
            exact Finset.mem_compl.1 this hiU)
        · rw [← Multiset.map_coe, Finset.coe_toList, univ_eq_attach, attach_val]
          exact Multiset.attach_map_val' Uᶜ.val w

end GraphSum
