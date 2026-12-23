import Canon.Bridge.Proofs.Export.FiniteType.CrossingCountOlder
import Canon.Bridge.Proofs.Export.FiniteType.InsertionTransfer

/-!
# Realisations of matchings by pure braids of this library

A pure braid with one strand for each leaf and each ring, leaves linked along the matching and
each ring with its leaf, is a realisation of the matching in the older part of the library, all its numbers
zero.

## Main results

* `Export.isSlotRealisation_groupEquiv`
* `Export.slotExtension_matchingForm_self`
-/

noncomputable section

namespace Export

open Canon.BraidGroup (SlotLabel slotExtension IsSlotRealisation)

variable {n N : ℕ} {τ : Equiv.Perm (Fin n × Fin 3)}

/-- All numbers of the configuration of a matching vanish. -/
theorem slotExtension_matchingForm_self (hne : ∀ a, τ a ≠ a) (l : SlotLabel n (Fin 0)) :
    slotExtension (matchingForm τ) l l = 0 := by
  rcases l with (l | l) | l
  · exact l.elim0
  · simp [slotExtension, Canon.matchingMatrix, hne l]
  · simp [slotExtension]

/-- A pure braid with strands for leaves and rings and the linking numbers of a matching realises
it in the older part of the library. -/
theorem isSlotRealisation_groupEquiv {β : Braid.BraidGroup N}
    (hβ : β ∈ Braid.PureBraidGroup N) (leaf ring : Fin n × Fin 3 → Fin N)
    (e : (Fin n × Fin 3) ⊕ (Fin n × Fin 3) ≃ Fin N) (hleaf : ∀ s, e (.inl s) = leaf s)
    (hring : ∀ s, e (.inr s) = ring s)
    (hll : ∀ s t, s ≠ t →
      crossingCount β id s(leaf s, leaf t) = if τ s = t then 2 else 0)
    (hrl : ∀ s t, crossingCount β id s(ring s, leaf t) = if s = t then -2 else 0)
    (hrr : ∀ s t, s ≠ t → crossingCount β id s(ring s, ring t) = 0) :
    ∃ f : Fin N → SlotLabel n (Fin 0),
      IsSlotRealisation (matchingForm τ) (Bridge.Braid.groupEquiv N β) f ring := by
  set E : SlotLabel n (Fin 0) ≃ Fin N :=
    ((Equiv.emptySum (Fin 0) (Fin n × Fin 3)).sumCongr (Equiv.refl _)).trans e with hE
  have hpure : Bridge.Braid.groupEquiv N β ∈ Canon.BraidGroup.pureBraidGroup N := by
    rw [← Braid.map_groupEquiv_pureBraidGroup]
    exact Subgroup.mem_map_of_mem _ hβ
  refine ⟨E.symm, Canon.BraidGroup.isComponentLabelling_of_injective ⟨_, hpure⟩ E.symm.injective,
    E.symm.surjective, fun s => E.symm_apply_eq.2 (hring s).symm, fun s a ha => ?_,
    fun j k hjk => ?_⟩
  · exact (E.symm_apply_eq.1 ha).trans (hring s)
  have hswap : ∀ a b, crossingCount β id s(a, b) = crossingCount β id s(b, a) := fun a b => by
    rw [Sym2.eq_swap]
  obtain ⟨a, rfl⟩ := E.symm.surjective j
  obtain ⟨b, rfl⟩ := E.symm.surjective k
  rw [show Canon.BraidGroup.crossingCount (Bridge.Braid.groupEquiv N β) (⇑E.symm)
      s(E.symm a, E.symm b) = _ from
    Canon.BraidGroup.crossingCount_comp _ id E.symm.injective s(a, b), crossingCount_groupEquiv]
  obtain ⟨j, rfl⟩ := E.surjective a
  obtain ⟨k, rfl⟩ := E.surjective b
  simp only [E.symm_apply_apply, ne_eq] at hjk ⊢
  rcases j with (l | s) | s
  · exact l.elim0
  all_goals rcases k with (l | t) | t
  all_goals first
    | exact l.elim0
    | (simp only [hE, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
          Equiv.emptySum_apply_inr, Equiv.refl_apply, hleaf, hring]
       first
       | rw [hll s t (fun e => hjk (by rw [e]))]
       | rw [hrl s t]
       | (rw [hswap, hrl t s])
       | rw [hrr s t (fun e => hjk (by rw [e]))]
       clear hswap hll hrl hrr
       simp [slotExtension, Canon.matchingMatrix, Matrix.one_apply, eq_comm]
       try split_ifs <;> rfl)

end Export
