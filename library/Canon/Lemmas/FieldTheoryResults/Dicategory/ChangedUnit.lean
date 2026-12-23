/-
Symmetric monoidal categories with changed unitors.
-/
import Canon.Lemmas.FieldTheoryResults.Dicategory.Restructure
import Canon.FieldTheoryResults.ConcreteTwoCategory.SymmetricMonoidal

/-!
# Changed unitors

An automorphism `c` of the unit object of a symmetric monoidal category changes both unitors; the
products, the associator and the symmetry stay. The identity functor is an isomorphism of the two
symmetric monoidal categories, by `c` on the units.

## Main definitions

* `FieldTheoryResults.ConcreteTwoCategory.changedUnit`: the structure with the unitors changed by `c`.
-/

universe u v

noncomputable section

namespace FieldTheoryResults.ConcreteTwoCategory

open CategoryTheory MonoidalCategory

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D]
  (c : 𝟙_ D ≅ 𝟙_ D)

/-- The monoidal structure with unitors changed by an automorphism of the unit object. -/
abbrev changedMonoidal : MonoidalCategory D where
  tensorObj := tensorObj
  whiskerLeft X _ _ f := X ◁ f
  whiskerRight f Y := f ▷ Y
  tensorHom f g := f ⊗ₘ g
  tensorUnit := 𝟙_ D
  associator := associator
  leftUnitor X := whiskerRightIso c X ≪≫ λ_ X
  rightUnitor X := whiskerLeftIso X c ≪≫ ρ_ X
  tensorHom_def := tensorHom_def
  id_tensorHom_id := id_tensorHom_id
  tensorHom_comp_tensorHom := tensorHom_comp_tensorHom
  whiskerLeft_id := whiskerLeft_id
  id_whiskerRight := id_whiskerRight
  associator_naturality := associator_naturality
  leftUnitor_naturality {X Y} f := by
    show 𝟙_ D ◁ f ≫ c.hom ▷ Y ≫ (λ_ Y).hom = (c.hom ▷ X ≫ (λ_ X).hom) ≫ f
    rw [whisker_exchange_assoc, leftUnitor_naturality, Category.assoc]
  rightUnitor_naturality {X Y} f := by
    show f ▷ 𝟙_ D ≫ Y ◁ c.hom ≫ (ρ_ Y).hom = (X ◁ c.hom ≫ (ρ_ X).hom) ≫ f
    rw [← whisker_exchange_assoc, rightUnitor_naturality, Category.assoc]
  pentagon := pentagon
  triangle X Y := by simp

/-- The symmetry stays as it is. -/
abbrev changedSymmetric : @SymmetricCategory D _ (changedMonoidal c) :=
  @SymmetricCategory.mk D _ (changedMonoidal c)
    (@BraidedCategory.mk D _ (changedMonoidal c) (fun X Y => β_ X Y)
      BraidedCategory.braiding_naturality_right BraidedCategory.braiding_naturality_left
      BraidedCategory.hexagon_forward BraidedCategory.hexagon_reverse)
    SymmetricCategory.symmetry

/-- The structure with the unitors changed by an automorphism of the unit object. -/
abbrev changedStr : SymMonStr D := ⟨changedMonoidal c, changedSymmetric c⟩

/-- The identity functor to the changed structure. -/
def changedHom : smc.MapStr (⟨‹_›, ‹_›⟩ : SymMonStr D) (changedStr c) (𝟭 D) :=
  @Functor.Braided.mk D _ _ _ D _ (changedMonoidal c) (changedSymmetric c).toBraidedCategory (𝟭 D)
    (@Functor.CoreMonoidal.toMonoidal D _ _ D _ (changedMonoidal c) (𝟭 D)
      (@Functor.CoreMonoidal.mk D _ _ D _ (changedMonoidal c) (𝟭 D) c (fun _ _ => Iso.refl _)
        (fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
        (fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
        (fun X Y Z => by
          show 𝟙 (X ⊗ Y) ▷ Z ≫ 𝟙 ((X ⊗ Y) ⊗ Z) ≫ (α_ X Y Z).hom =
            (α_ X Y Z).hom ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 (X ⊗ Y ⊗ Z)
          simp)
        (fun _ => congrArg (_ ≫ ·) (Category.id_comp _).symm)
        (fun _ => congrArg (_ ≫ ·) (Category.id_comp _).symm)))
    (fun _ _ => (Category.id_comp _).trans (Category.comp_id _).symm)

/-- The identity functor from the changed structure. -/
def changedInv : smc.MapStr (changedStr c) (⟨‹_›, ‹_›⟩ : SymMonStr D) (𝟭 D) :=
  @Functor.Braided.mk D _ (changedMonoidal c) (changedSymmetric c).toBraidedCategory D _ _ _ (𝟭 D)
    (@Functor.CoreMonoidal.toMonoidal D _ (changedMonoidal c) D _ _ (𝟭 D)
      (@Functor.CoreMonoidal.mk D _ (changedMonoidal c) D _ _ (𝟭 D) c.symm (fun _ _ => Iso.refl _)
        (fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
        (fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
        (fun X Y Z => by
          show 𝟙 (X ⊗ Y) ▷ Z ≫ 𝟙 ((X ⊗ Y) ⊗ Z) ≫ (α_ X Y Z).hom =
            (α_ X Y Z).hom ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 (X ⊗ Y ⊗ Z)
          simp)
        (fun X => by
          show (λ_ X).hom = c.inv ▷ X ≫ 𝟙 (𝟙_ D ⊗ X) ≫ c.hom ▷ X ≫ (λ_ X).hom
          simp)
        (fun X => by
          show (ρ_ X).hom = X ◁ c.inv ≫ 𝟙 (X ⊗ 𝟙_ D) ≫ X ◁ c.hom ≫ (ρ_ X).hom
          simp)))
    (fun _ _ => (Category.id_comp _).trans (Category.comp_id _).symm)

/-- The object with the unitors changed by an automorphism of the unit object. -/
def changedUnit : Restructuring (K := smc.{u, v}) ⟨D, ⟨‹_›, ‹_›⟩⟩ where
  str := changedStr c
  hom := changedHom c
  inv := changedInv c
  hom_inv := braided_eq (F := 𝟭 D) (a := smc.compStr (changedHom c) (changedInv c)) c.inv_hom_id
    fun _ _ => Category.id_comp _
  inv_hom := @braided_eq D D _ _ (changedMonoidal c) (changedMonoidal c)
    (changedSymmetric c).toBraidedCategory (changedSymmetric c).toBraidedCategory (𝟭 D)
    (smc.compStr (changedInv c) (changedHom c)) _ c.hom_inv_id fun _ _ => Category.id_comp _

end FieldTheoryResults.ConcreteTwoCategory

end
