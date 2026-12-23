import Canon.AlgebraicGeometry.IndCoh.DerivedFiberProduct
import Canon.Lemmas.InfinityCat.OrdinaryMonads.Nerve
import Canon.Lemmas.InfinityCat.TwoCellComponents

/-!
# Classical objects in a derived geometry

A derived geometry contains the category on which it is built: the classical objects that become
isomorphic in its homotopy category are isomorphic.
-/

universe v u v₂ u₂

open CategoryTheory SSet Simplicial AlgebraicGeometry InfinityCat

namespace ComplementaryLemmas.DerivedTruncation

attribute [local instance] TwoCells.homCategoryQCat

variable {C : Type u} [Category.{v} C]

/-- If the unit of an adjunction between the nerve of a category and a quasicategory is
invertible, the left adjoint reflects isomorphism: objects that it makes isomorphic in the homotopy
category are isomorphic. -/
theorem nonempty_iso_of_isIso_unit {D : SSet.QCat.{max u v}}
    {F : (⟨nerve C, inferInstance⟩ : SSet.QCat.{max u v}) ⟶ D}
    {G : D ⟶ ⟨nerve C, inferInstance⟩} (adj : Bicategory.Adjunction F G) (h : IsIso adj.unit)
    {X Y : C} (e : (Truncated.HomotopyCategory.mk (V := (truncation 2).obj D.obj)
      (F.hom.app _ (nerveEquiv.symm X))) ≅
        Truncated.HomotopyCategory.mk (F.hom.app _ (nerveEquiv.symm Y))) : Nonempty (X ≅ Y) := by
  let u (Z : C) := @asIso _ _ _ _ (TwoCells.app adj.unit (nerveEquiv.symm Z))
    (@TwoCells.isIso_app _ _ _ _ adj.unit h _)
  let a : Truncated.HomotopyCategory.mk (V := (truncation 2).obj (nerve C)) (nerveEquiv.symm X) ≅
      Truncated.HomotopyCategory.mk (nerveEquiv.symm Y) :=
    u X ≪≫ (HoCat.functor G).mapIso e ≪≫ (u Y).symm
  exact ⟨(nerveToHo (C := C)).preimageIso a⟩

/-- Objects of `C` that are isomorphic in the homotopy category of a derived geometry on `C` are
isomorphic. -/
theorem nonempty_iso_of_hoObj_iso (G : DerivedGeometry.{v, u, v₂, u₂} C) {X Y : C}
    (e : G.hoObj (G.inclObj X) ≅ G.hoObj (G.inclObj Y)) : Nonempty (X ≅ Y) :=
  nonempty_iso_of_isIso_unit G.adj G.isIso_unit e

end ComplementaryLemmas.DerivedTruncation
