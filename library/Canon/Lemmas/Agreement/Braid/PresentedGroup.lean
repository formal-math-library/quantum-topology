import Mathlib.GroupTheory.PresentedGroup

/-!
# A group with a given presentation

A family in a group satisfies a set of relations, generates, and has no further relation exactly
when it is the image of the generators under an isomorphism from the presented group.
-/

namespace RefAgreement.Braid

variable {ι G : Type*} [Group G] {rels : Set (FreeGroup ι)} {f : ι → G}

/-- The three conditions "the relations hold, the family generates, no further relation holds"
say that some isomorphism from the presented group sends the generators to the family. -/
theorem presentation_iff_exists_mulEquiv :
    ((∀ r ∈ rels, FreeGroup.lift f r = 1) ∧ Subgroup.closure (Set.range f) = ⊤ ∧
        ∀ w, FreeGroup.lift f w = 1 → w ∈ Subgroup.normalClosure rels) ↔
      ∃ e : PresentedGroup rels ≃* G, ∀ i, e (PresentedGroup.of i) = f i := by
  constructor
  · rintro ⟨hrel, hgen, hker⟩
    refine ⟨MulEquiv.ofBijective (PresentedGroup.toGroup hrel) ⟨?_, ?_⟩,
      fun i => PresentedGroup.toGroup.of hrel⟩
    · refine (injective_iff_map_eq_one _).2 fun x hx => ?_
      obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective rels x
      exact (QuotientGroup.eq_one_iff w).2 (hker w hx)
    · rw [← MonoidHom.range_eq_top, eq_top_iff, ← hgen, Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨PresentedGroup.of i, PresentedGroup.toGroup.of hrel⟩
  · rintro ⟨e, he⟩
    have hcomp : FreeGroup.lift f = e.toMonoidHom.comp (PresentedGroup.mk rels) :=
      FreeGroup.ext_hom _ _ fun i => by rw [FreeGroup.lift_apply_of]; exact (he i).symm
    refine ⟨fun r hr => ?_, eq_top_iff.2 fun x _ => ?_, fun w hw => ?_⟩
    · rw [hcomp, MonoidHom.comp_apply, PresentedGroup.one_of_mem hr, map_one]
    · rw [← FreeGroup.range_lift_eq_closure, hcomp]
      obtain ⟨y, rfl⟩ := e.surjective x
      obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective rels y
      exact ⟨w, rfl⟩
    · rw [hcomp, MonoidHom.comp_apply] at hw
      exact (QuotientGroup.eq_one_iff w).1 (e.map_eq_one_iff.1 hw)

end RefAgreement.Braid
