import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Quotient

/-!
# Adjunctions between quotient categories

An adjunction whose functors respect relations on morphisms gives one between the quotient
categories.
-/

namespace CategoryTheory

variable {C D : Type*} [Category C] [Category D] (r : HomRel C) (s : HomRel D)
  {F : C ⥤ D} {G : D ⥤ C}

/-- The adjunction between quotient categories given by an adjunction that respects the
relations. -/
def Adjunction.quotient (adj : F ⊣ G)
    (hF : ∀ (X Y : C) (f g : X ⟶ Y), r f g →
      (F ⋙ Quotient.functor s).map f = (F ⋙ Quotient.functor s).map g)
    (hG : ∀ (X Y : D) (f g : X ⟶ Y), s f g →
      (G ⋙ Quotient.functor r).map f = (G ⋙ Quotient.functor r).map g) :
    CategoryTheory.Quotient.lift r (F ⋙ Quotient.functor s) hF ⊣
      CategoryTheory.Quotient.lift s (G ⋙ Quotient.functor r) hG :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun X => (Quotient.functor r).map (adj.unit.app X.as)
          naturality := fun X Y φ => by
            obtain ⟨f, rfl⟩ := (Quotient.functor r).map_surjective φ
            exact (((Quotient.functor r).map_comp _ _).symm.trans
              (congrArg (Quotient.functor r).map (adj.unit.naturality f))).trans
                ((Quotient.functor r).map_comp _ _) }
      counit :=
        { app := fun X => (Quotient.functor s).map (adj.counit.app X.as)
          naturality := fun X Y φ => by
            obtain ⟨f, rfl⟩ := (Quotient.functor s).map_surjective φ
            exact (((Quotient.functor s).map_comp _ _).symm.trans
              (congrArg (Quotient.functor s).map (adj.counit.naturality f))).trans
                ((Quotient.functor s).map_comp _ _) }
      left_triangle := by
        ext X
        exact (congrArg _ (Category.id_comp _)).trans
          (((Quotient.functor s).map_comp _ _).symm.trans
            ((congrArg (Quotient.functor s).map (adj.left_triangle_components X.as)).trans
              ((Quotient.functor s).map_id _)))
      right_triangle := by
        ext X
        exact (congrArg _ (Category.id_comp _)).trans
          (((Quotient.functor r).map_comp _ _).symm.trans
            ((congrArg (Quotient.functor r).map (adj.right_triangle_components X.as)).trans
              ((Quotient.functor r).map_id _))) }

end CategoryTheory
