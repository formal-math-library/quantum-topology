import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Localization.Predicate

/-!
# Adjunctions out of a localised category

Let `L : C ⥤ D` be a localisation functor and `F : D ⥤ E`. A right adjoint `R` of `L ⋙ F` gives
the right adjoint `R ⋙ L` of `F`. So a functor of derived categories has a right adjoint as soon
as its restriction to the homotopy category has one.

## Main definitions

* `CategoryTheory.Adjunction.ofLocalizationComp`
-/

noncomputable section

universe v v' v'' u u' u''

namespace CategoryTheory.Adjunction

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {E : Type u''}
  [Category.{v''} E] {L : C ⥤ D} (W : MorphismProperty C) [L.IsLocalization W] {F : D ⥤ E}
  {R : E ⥤ C}

/-- The unit of the adjunction out of the localised category. -/
def localizationCompUnit (adj : L ⋙ F ⊣ R) : 𝟭 D ⟶ F ⋙ R ⋙ L :=
  letI : Localization.Lifting L W (L ⋙ F ⋙ R ⋙ L) (F ⋙ R ⋙ L) := ⟨Iso.refl _⟩
  Localization.liftNatTrans L W L (L ⋙ F ⋙ R ⋙ L) _ _
    { app := fun X => L.map (adj.unit.app X)
      naturality := fun _ _ f =>
        (L.map_comp _ _).symm.trans ((congrArg L.map (adj.unit.naturality f)).trans
          (L.map_comp _ _)) }

lemma localizationCompUnit_app (adj : L ⋙ F ⊣ R) (X : C) :
    (localizationCompUnit W adj).app (L.obj X) = L.map (adj.unit.app X) := by
  simp [localizationCompUnit, Localization.Lifting.iso]

/-- A right adjoint on the category before localisation, followed by the localisation, is a right
adjoint after it. -/
def ofLocalizationComp (adj : L ⋙ F ⊣ R) : F ⊣ R ⋙ L :=
  .mkOfUnitCounit
    { unit := localizationCompUnit W adj
      counit :=
        { app := adj.counit.app
          naturality := fun _ _ f => adj.counit.naturality f }
      left_triangle := by
        refine Localization.natTrans_ext L W fun X => ?_
        simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
          Functor.whiskerLeft_app, Functor.comp_obj, Category.id_comp, localizationCompUnit_app]
        exact adj.left_triangle_components X
      right_triangle := by
        ext Y
        simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_inv_app,
          Functor.whiskerLeft_app, Functor.comp_obj, Category.id_comp, localizationCompUnit_app]
        exact (L.map_comp _ _).symm.trans
          ((congrArg L.map (adj.right_triangle_components Y)).trans (L.map_id _)) }

end CategoryTheory.Adjunction
