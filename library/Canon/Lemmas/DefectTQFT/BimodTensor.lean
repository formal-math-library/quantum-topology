/-
More on the quotient morphisms onto tensor products of bimodules.
-/
import Canon.Lemmas.Bimod.TensorPi

/-!
# Factorising through a tensored quotient morphism

Additions to `Bimod.tensorπ`: factorisation of morphisms out of `Z ⊗ (M ⊗ N)`, and the inverse
associator on the quotient morphisms.

* `DefectTQFT.BimodTensor.whiskerLeftDesc`: the factorisation.
-/

universe v u

namespace DefectTQFT.BimodTensor

open CategoryTheory MonoidalCategory Limits

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {R S T U : Mon C} (P : Bimod R S) (Q : Bimod S T)

/-- A morphism out of `Z ⊗ (P ⊗ Q)` that coequalises the middle actions factors through the
tensor product over the middle algebra. -/
noncomputable def whiskerLeftDesc (Z : C) {W : C} (h : Z ⊗ (P.X ⊗ Q.X) ⟶ W)
    (hh : Z ◁ (P.actRight ▷ Q.X) ≫ h = Z ◁ ((α_ _ _ _).hom ≫ P.X ◁ Q.actLeft) ≫ h) :
    Z ⊗ (P.tensorBimod Q).X ⟶ W :=
  (PreservesCoequalizer.iso (tensorLeft Z) _ _).inv ≫ coequalizer.desc h hh

/-- The factorisation restricts to the morphism along the quotient morphism. -/
@[reassoc]
theorem tensorπ_whiskerLeftDesc (Z : C) {W : C} (h : Z ⊗ (P.X ⊗ Q.X) ⟶ W)
    (hh : Z ◁ (P.actRight ▷ Q.X) ≫ h = Z ◁ ((α_ _ _ _).hom ≫ P.X ◁ Q.actLeft) ≫ h) :
    Z ◁ Bimod.tensorπ P Q ≫ whiskerLeftDesc P Q Z h hh = h :=
  id_tensor_π_preserves_coequalizer_inv_desc _ _ _ _

/-- The inverse associator on the quotient morphisms. -/
@[reassoc]
theorem tensorπ_associator_inv (L : Bimod T U) :
    P.X ◁ Bimod.tensorπ Q L ≫ Bimod.tensorπ P (Q.tensorBimod L) ≫
        (Bimod.associatorBimod P Q L).inv.hom =
      (α_ _ _ _).inv ≫ Bimod.tensorπ P Q ▷ L.X ≫ Bimod.tensorπ (P.tensorBimod Q) L := by
  rw [← cancel_epi (α_ P.X Q.X L.X).hom, Iso.hom_inv_id_assoc,
    ← Bimod.tensorπ_tensorπ_associator_hom_assoc, ← Bimod.comp_hom', Iso.hom_inv_id,
    Bimod.id_hom', Category.comp_id]

/-- The quotient morphism tensored from the left and then from the right is an epimorphism. -/
instance epi_whiskerRight_whiskerLeft_tensorπ (Y Z : C) :
    Epi ((Y ◁ Bimod.tensorπ P Q) ▷ Z) :=
  inferInstanceAs (Epi ((tensorLeft Y ⋙ tensorRight Z).map (coequalizer.π _ _)))

end DefectTQFT.BimodTensor
