/-
The outside of a part of a prime diagram falls into parts with four ends.
-/
import Canon.Lemmas.Diagram.Tilings

/-!
# The largest parts with four ends

Two parts with four ends that have a crossing in common, and do not make up the whole diagram, are
together a part with four ends.  So what lies outside a part of a prime diagram falls into largest
parts with four ends.

## Main result

* `Diagram.PD.IsPrime.exists_isTiling`: the outside of a part of a prime diagram falls into largest
  parts with four ends.
-/

open Diagram

namespace RefinedNotions

variable {D : PD} {S : Set D.Crossing}

/-- **The outside of a part of a prime diagram falls into largest parts with four ends**: each part
with four ends outside `S` lies in one of them. -/
theorem _root_.Diagram.PD.IsPrime.exists_isTiling (hP : D.IsPrime) (hS : S.Nonempty) :
    ∃ t M, IsTiling D t M ∧ t ⁻¹' {0} = S ∧
      ∀ T, Disjoint S T → D.numOut T ≤ 4 → ∃ i, T ⊆ t ⁻¹' {i} := by
  classical
  have hloop : ∀ c ∉ S, D.numOut {c} ≤ 4 := fun c hc => by
    obtain ⟨x, hx⟩ := hS
    exact (PD.numOut_singleton (hP.edge_fst_ne_self (ne_of_mem_of_not_mem hx hc) c)).le
  -- the largest part with four ends round a crossing
  have hmax : ∀ c ∉ S, ∃ T : Set D.Crossing, (c ∈ T ∧ Disjoint S T ∧ D.numOut T ≤ 4) ∧
      ∀ T', (T' ∩ T).Nonempty → Disjoint S T' → D.numOut T' ≤ 4 → T' ⊆ T := by
    intro c hc
    obtain ⟨T, ⟨h1, h2, h3⟩, h4⟩ := Set.exists_max_image
      {T : Set D.Crossing | c ∈ T ∧ Disjoint S T ∧ D.numOut T ≤ 4} Set.ncard (Set.toFinite _)
      ⟨{c}, rfl, Set.disjoint_singleton_right.2 hc, hloop c hc⟩
    refine ⟨T, ⟨h1, h2, h3⟩, fun T' hT hT1 hT2 => ?_⟩
    have h5 := D.numOut_union_add_numOut_inter_le T' T
    have h6 := hP.four_le_numOut hT (hS.mono fun x hx hx' => Set.disjoint_left.1 h2 hx hx'.2)
    have h7 := h4 (T' ∪ T) ⟨Or.inr h1, hT1.union_right h2, by omega⟩
    exact Set.union_eq_right.1 (Set.eq_of_subset_of_ncard_le Set.subset_union_right h7).symm
  choose! T hT hT' using hmax
  have hTT : ∀ c ∉ S, ∀ d ∈ T c, d ∉ S ∧ T d = T c := by
    intro c hc d hd
    have h1 : d ∉ S := fun h1 => Set.disjoint_left.1 (hT c hc).2.1 h1 hd
    exact ⟨h1, (hT' c hc _ ⟨d, (hT d h1).1, hd⟩ (hT d h1).2.1 (hT d h1).2.2).antisymm
      (hT' d h1 _ ⟨d, hd, (hT d h1).1⟩ (hT c hc).2.1 (hT c hc).2.2)⟩
  let e := Finite.equivFin (T '' Sᶜ)
  let t : D.Crossing → ℕ := fun c => if h : c ∈ S then 0 else e ⟨T c, c, h, rfl⟩ + 1
  have ht0 : t ⁻¹' {0} = S := by
    ext c
    by_cases h : c ∈ S <;> simp [t, h]
  have ht : ∀ c ∉ S, t ⁻¹' {t c} = T c := by
    intro c hc
    ext d
    by_cases hd : d ∈ S
    · have h1 : d ∉ T c := fun h1 => (hTT c hc d h1).1 hd
      simp [t, hc, hd, h1]
    · simp only [t, hc, hd, dite_false, Set.mem_preimage, Set.mem_singleton_iff,
        Nat.add_right_cancel_iff, Fin.val_inj, e.apply_eq_iff_eq]
      exact ⟨fun h1 => (congrArg Subtype.val h1).subset (hT d hd).1,
        fun h1 => Subtype.ext (hTT c hc d h1).2⟩
  have hex : ∀ {i}, 0 < i → i ≤ Nat.card (T '' Sᶜ) → ∃ c ∉ S, t c = i := by
    intro i h1 h2
    obtain ⟨c, hc, hc'⟩ := (e.symm ⟨i - 1, by omega⟩).2
    refine ⟨c, hc, ?_⟩
    have h3 : e ⟨T c, c, hc, rfl⟩ = ⟨i - 1, by omega⟩ := by
      rw [← e.eq_symm_apply]
      exact Subtype.ext hc'
    simp only [t, dif_neg (show c ∉ S from hc), h3]
    omega
  have hdisc : ∀ c ∉ S, D.IsDiscPart (T c) := fun c hc =>
    hP.isDiscPart_of_numOut_lt ⟨c, (hT c hc).1⟩ (by have := (hT c hc).2.2; omega)
  have hne : ∀ c ∉ S, (T c)ᶜ.Nonempty := fun c hc =>
    hS.mono (Set.subset_compl_iff_disjoint_right.2 (hT c hc).2.1)
  refine ⟨t, Nat.card (T '' Sᶜ), ⟨fun c => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩, ht0, ?_⟩
  · by_cases hc : c ∈ S
    · simp [t, hc]
    · simp only [t, dif_neg hc]
      exact (e ⟨T c, c, hc, rfl⟩).2
  · obtain ⟨c, hc, rfl⟩ := hex h1 h2
    rw [ht c hc]
    exact (hdisc c hc).inside
  · obtain ⟨c, hc, rfl⟩ := hex h1 h2
    rw [ht c hc]
    obtain ⟨l, hl⟩ := hP.exists_isRim (hdisc c hc) (hne c hc)
    exact ⟨l, hl, hl.length_eq.trans
      ((hT c hc).2.2.antisymm (hP.four_le_numOut ⟨c, (hT c hc).1⟩ (hne c hc)))⟩
  · intro U hU hU4
    rcases U.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
    · exact ⟨0, Set.empty_subset _⟩
    · have h1 : c ∉ S := fun h1 => Set.disjoint_left.1 hU h1 hc
      exact ⟨t c, (ht c h1).symm ▸ hT' c h1 U ⟨c, hc, (hT c h1).1⟩ hU hU4⟩

end RefinedNotions
