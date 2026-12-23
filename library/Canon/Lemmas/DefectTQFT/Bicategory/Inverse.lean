/-
Equivalences of bicategories are the pseudofunctors with an inverse.
-/
import Canon.DefectTQFT.Bicategory.Equivalence
import Canon.Lemmas.Bicategory.EquivalenceBiequivalence
import Canon.Lemmas.Bicategory.Whitehead

/-!
# Equivalences of bicategories and inverses

* `DefectTQFT.isBicategoryEquivalence_iff_exists_inverse`: a pseudofunctor is fully faithful and
  essentially surjective if and only if there is a pseudofunctor in the opposite direction such
  that both composites are equivalent to the identities.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace DefectTQFT

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- The two definitions of an equivalence of bicategories agree: by full faithfulness and
essential surjectivity, and by an inverse up to equivalence of pseudofunctors. -/
theorem isBicategoryEquivalence_iff_exists_inverse {F : Pseudofunctor B C} :
    IsBicategoryEquivalence F ↔ ∃ G : Pseudofunctor C B,
      Nonempty (F.comp G ≌ Pseudofunctor.id B) ∧ Nonempty (G.comp F ≌ Pseudofunctor.id C) := by
  refine ⟨fun h => ?_, fun ⟨G, ⟨s⟩, ⟨t⟩⟩ => ?_⟩
  · obtain ⟨G, ⟨f, g, ⟨a⟩, ⟨b⟩⟩, ⟨f', g', ⟨a'⟩, ⟨b'⟩⟩⟩ :=
      Pseudofunctor.IsBiequivalence.isEquivalence F h
    exact ⟨G, ⟨.mkOfAdjointifyCounit b'.symm a'.symm⟩, ⟨.mkOfAdjointifyCounit b.symm a.symm⟩⟩
  · exact Pseudofunctor.IsEquivalence.isBiequivalence
      ⟨G, ⟨t.inv, t.hom, ⟨t.counit.symm⟩, ⟨t.unit.symm⟩⟩,
        ⟨s.inv, s.hom, ⟨s.counit.symm⟩, ⟨s.unit.symm⟩⟩⟩

end DefectTQFT
