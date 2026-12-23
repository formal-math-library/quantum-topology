import Canon.PrTensor.IndCompletion
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Compact objects of an ind-completion

In the ind-completion of an idempotent complete category the compact objects are exactly the
values of the completion functor, up to isomorphism.

## Main results

* `Export.isFinitelyPresentable_iff_exists_iso_obj`: the characterisation.
-/

open CategoryTheory CategoryTheory.Limits

namespace Export

universe u

/-- In the ind-completion of an idempotent complete category an object is compact exactly when it
is isomorphic to a value of the completion functor. -/
theorem isFinitelyPresentable_iff_exists_iso_obj {C : Type (u + 1)} [Category.{u} C]
    [IsIdempotentComplete C] {M : Type (u + 1)} [Category.{u} M] {I : C ⥤ M}
    (hI : PrTensor.IsIndCompletion I) (X : M) :
    IsFinitelyPresentable.{u} X ↔ ∃ A, Nonempty (X ≅ I.obj A) := by
  refine ⟨fun h ↦ ?_, fun ⟨A, ⟨e⟩⟩ ↦ ?_⟩
  · obtain ⟨J, _, _, F, c, ⟨hc⟩, ⟨e⟩⟩ := hI.exists_isColimit X
    obtain ⟨j, p, hp⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc e.inv
    have := hI.full
    have := hI.faithful
    let q : I.obj (F.obj j) ⟶ X := c.ι.app j ≫ e.hom
    have hpq : p ≫ q = 𝟙 X := by simp [q, reassoc_of% hp]
    obtain ⟨t, ht⟩ := I.map_surjective (q ≫ p)
    have htt : t ≫ t = t := I.map_injective (by simp [ht, reassoc_of% hpq])
    obtain ⟨B, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split (F.obj j) t htt
    refine ⟨B, ⟨⟨p ≫ I.map r, I.map i ≫ q, ?_, ?_⟩⟩⟩
    · rw [Category.assoc, ← I.map_comp_assoc, hri, ht, Category.assoc, hpq, Category.comp_id, hpq]
    · rw [Category.assoc, ← Category.assoc q, ← ht, ← hri, I.map_comp, ← Category.assoc,
        ← Category.assoc (I.map i), ← I.map_comp, hir, I.map_id, Category.id_comp, ← I.map_comp,
        hir, I.map_id]
  · have : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
    have := hI.isFinitelyPresentable_obj A
    exact isCardinalPresentable_of_iso e.symm _

end Export
