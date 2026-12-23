/-
A subfamily of a family of closed sets with connected complement.
-/
import Mathlib.Data.Set.Card
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Subfamilies with connected complement

Let finitely many closed sets with empty interior, pairwise disjoint, be given in a connected
locally connected space, and let the finite set `W` meet every component of their complement.
Then all but at most `#W - 1` of them still have connected complement: as long as the complement
is disconnected, some set touches two components, and its removal joins them.  For the `g + k - 1`
attaching circles of one side of a diagram with `k` basepoints this gives `g` circles with
connected complement.

## Main results

* `FloerAnalysis.isPreconnected_biUnion_compl_mono`: fewer sets keep the complement connected.
* `FloerAnalysis.exists_subfamily_isPreconnected_compl`: the subfamily.
-/

open Set

namespace FloerAnalysis

variable {X : Type*} [TopologicalSpace X] {ι : Type*}

/-- The union of finitely many closed sets with empty interior has dense complement. -/
theorem dense_biUnion_compl {C : ι → Set X} (hC : ∀ i, IsClosed (C i))
    (hint : ∀ i, Dense (C i)ᶜ) (T : Finset ι) : Dense (⋃ i ∈ T, C i)ᶜ := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | insert i T _ ih =>
    rw [Finset.set_biUnion_insert, compl_union]
    exact (hint i).inter_of_isOpen_left ih (hC i).isOpen_compl

/-- If the complement of some of the sets is connected, so is that of fewer of them. -/
theorem isPreconnected_biUnion_compl_mono {C : ι → Set X} (hC : ∀ i, IsClosed (C i))
    (hint : ∀ i, Dense (C i)ᶜ) {T T' : Finset ι} (h : T' ⊆ T)
    (hT : IsPreconnected (⋃ i ∈ T, C i)ᶜ) : IsPreconnected (⋃ i ∈ T', C i)ᶜ :=
  hT.subset_closure (compl_subset_compl.2 (biUnion_subset_biUnion_left h))
    (by rw [(dense_biUnion_compl hC hint T).closure_eq]; exact subset_univ _)

/-- **A subfamily with connected complement.**  All but at most `#W - 1` of the sets, and hence
any smaller number, have connected complement. -/
theorem exists_subfamily_isPreconnected_compl [Fintype ι] [ConnectedSpace X]
    [LocallyConnectedSpace X] {C : ι → Set X} (hC : ∀ i, IsClosed (C i))
    (hint : ∀ i, Dense (C i)ᶜ) (hd : Pairwise fun i j => Disjoint (C i) (C j)) {W : Finset X}
    (hW : ∀ x ∉ ⋃ i, C i, ∃ w ∈ W, w ∈ connectedComponentIn (⋃ i, C i)ᶜ x) {m : ℕ}
    (hm : m + W.card ≤ Fintype.card ι + 1) :
    ∃ T : Finset ι, T.card = m ∧ IsPreconnected (⋃ i ∈ T, C i)ᶜ := by
  classical
  suffices key : ∀ (N : ℕ) (T : Finset ι) (W : Finset X), T.card = N →
      (∀ x ∉ ⋃ i ∈ T, C i, ∃ w ∈ W, w ∈ connectedComponentIn (⋃ i ∈ T, C i)ᶜ x) →
      ∀ m, m + W.card ≤ T.card + 1 →
      ∃ T' : Finset ι, T'.card = m ∧ IsPreconnected (⋃ i ∈ T', C i)ᶜ from
    key _ Finset.univ W rfl (fun x hx => by simpa using hW x (by simpa using hx)) m
      (by simpa using hm)
  intro N
  induction N with
  | zero =>
    intro T W hT hW m hm
    rw [Finset.card_eq_zero] at hT
    subst hT
    refine ⟨∅, ?_, by simpa using isPreconnected_univ⟩
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    obtain ⟨w, hw, -⟩ := hW x (by simp)
    have := Finset.card_pos.2 ⟨w, hw⟩
    simp only [Finset.card_empty] at hm ⊢
    omega
  | succ N ih =>
    intro T W hT hW m hm
    set D := (⋃ i ∈ T, C i)ᶜ with hD
    have hDo : IsOpen D := (T.finite_toSet.isClosed_biUnion fun i _ => hC i).isOpen_compl
    have hDd : Dense D := dense_biUnion_compl hC hint T
    by_cases hpre : IsPreconnected D
    · by_cases hmT : m ≤ T.card
      · obtain ⟨T', hT', hT'c⟩ := Finset.exists_subset_card_eq hmT
        exact ⟨T', hT'c, isPreconnected_biUnion_compl_mono hC hint hT' hpre⟩
      · obtain ⟨x, hx⟩ := hDd.nonempty
        obtain ⟨w, hw, -⟩ := hW x hx
        have := Finset.card_pos.2 ⟨w, hw⟩
        omega
    · -- two components whose closures meet
      have hne : D.Nonempty := by
        by_contra h
        exact hpre (by rw [not_nonempty_iff_eq_empty.1 h]; exact isPreconnected_empty)
      obtain ⟨x, hx⟩ := hne
      set U := connectedComponentIn D x with hU
      set V := D \ U with hV
      have hVo : IsOpen V := by
        refine isOpen_iff_forall_mem_open.2 fun y hy =>
          ⟨connectedComponentIn D y, fun z hz => ⟨connectedComponentIn_subset _ _ hz, fun hzU =>
            hy.2 ?_⟩, hDo.connectedComponentIn, mem_connectedComponentIn hy.1⟩
        rw [hU, connectedComponentIn_eq hzU, ← connectedComponentIn_eq hz]
        exact mem_connectedComponentIn hy.1
      have hVne : V.Nonempty := by
        by_contra h
        rw [not_nonempty_iff_eq_empty, hV, sdiff_eq_empty] at h
        exact hpre (h.antisymm (connectedComponentIn_subset _ _) ▸
          isPreconnected_connectedComponentIn)
      obtain ⟨p, -, hpU, hpV⟩ : (univ ∩ (closure U ∩ closure V)).Nonempty := by
        refine isPreconnected_closed_iff.1 isPreconnected_univ _ _ isClosed_closure
          isClosed_closure ?_ ⟨x, trivial, subset_closure (mem_connectedComponentIn hx)⟩
          (hVne.imp fun y hy => ⟨trivial, subset_closure hy⟩)
        rw [← closure_union, hV, union_sdiff_cancel (connectedComponentIn_subset _ _),
          hDd.closure_eq]
      have hpD : p ∉ D := fun hp => by
        by_cases hpU' : p ∈ U
        · obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hpV U hDo.connectedComponentIn hpU'
          exact hy'.2 hy
        · obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hpU V hVo ⟨hp, hpU'⟩
          exact hy.2 hy'
      obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.1 (not_not.1 hpD)
      set D' := (⋃ j ∈ T.erase i, C j)ᶜ with hD'
      have hD'o : IsOpen D' :=
        ((T.erase i).finite_toSet.isClosed_biUnion fun j _ => hC j).isOpen_compl
      have hsub : D ⊆ D' :=
        compl_subset_compl.2 (biUnion_subset_biUnion_left (Finset.erase_subset _ _))
      have hpD' : p ∈ D' := fun h => by
        obtain ⟨j, hj, hpj⟩ := mem_iUnion₂.1 h
        exact Set.disjoint_left.1 (hd (Finset.ne_of_mem_erase hj)) hpj hpi
      set K := connectedComponentIn D' p with hK
      have hcomp : ∀ y ∈ D, y ∈ K → connectedComponentIn D y ⊆ K := fun y hy hyK => by
        rw [hK, connectedComponentIn_eq hyK]
        exact connectedComponentIn_mono y hsub
      obtain ⟨u, huK, huU⟩ :=
        mem_closure_iff.1 hpU K hD'o.connectedComponentIn (mem_connectedComponentIn hpD')
      obtain ⟨v, hvK, hvV⟩ :=
        mem_closure_iff.1 hpV K hD'o.connectedComponentIn (mem_connectedComponentIn hpD')
      have huD := connectedComponentIn_subset _ _ huU
      obtain ⟨a, ha, hau⟩ := hW u huD
      obtain ⟨b, hb, hbv⟩ := hW v hvV.1
      have hab : a ≠ b := fun e => hvV.2 (by
        have h1 := connectedComponentIn_eq hau
        have h2 := connectedComponentIn_eq hbv
        rw [hU, connectedComponentIn_eq huU, h1, e, ← h2]
        exact mem_connectedComponentIn hvV.1)
      refine ih (T.erase i) (W.erase b) ?_ (fun y hy => ?_) m ?_
      · rw [Finset.card_erase_of_mem hi, hT]
        rfl
      · obtain ⟨z, hz, hzD⟩ := hDd.inter_open_nonempty _ hD'o.connectedComponentIn
          ⟨y, mem_connectedComponentIn hy⟩
        obtain ⟨w, hw, hwz⟩ := hW z hzD
        have hwy : w ∈ connectedComponentIn D' y := by
          rw [connectedComponentIn_eq hz]
          exact connectedComponentIn_mono z hsub hwz
        by_cases hwb : w = b
        · refine ⟨a, Finset.mem_erase.2 ⟨hab, ha⟩, ?_⟩
          rw [connectedComponentIn_eq hwy, hwb, ← connectedComponentIn_eq (hcomp v hvV.1 hvK hbv)]
          exact hcomp u huD huK hau
        · exact ⟨w, Finset.mem_erase.2 ⟨hwb, hw⟩, hwy⟩
      · have h1 := Finset.card_erase_of_mem hb
        have h2 := Finset.card_erase_of_mem hi
        have h3 := Finset.card_pos.2 ⟨b, hb⟩
        have h4 := Finset.card_pos.2 ⟨i, hi⟩
        omega

end FloerAnalysis
