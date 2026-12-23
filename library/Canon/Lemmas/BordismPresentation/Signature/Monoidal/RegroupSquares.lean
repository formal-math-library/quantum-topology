/-
The squares of the regroupings of disjoint unions are structural.
-/
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.ClosedFamilies
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.RegroupFilling
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.SquareFilling

/-!
# Squares of regroupings

The regrouping of three summands, the removal of an empty summand and the exchange of two are
fillable, with their inverses.  So their squares have structural 2-morphisms of weight zero.

## Main results

* `GluingData.isOverMap_assoc`, `GluingData.isOverMap_left`, `GluingData.isOverMap_right`,
  `GluingData.isOverMap_braid`, with the inverses.
-/

open scoped Manifold ContDiff
open Set Function CategoryTheory Bicategory
open scoped CategoryTheory.Prod
open Oriented.CobBicat (isCellMap_of_isOver isCellMap_symm)

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig

namespace GluingData

variable (G : GluingData)

variable {hO : OperationLaws G.operations} {T : CompanionData G.operations}
  (hP : IsClosedCompanion G.operations T fun _ _ _ _ a => IsStructuralCell a)
  (hS : SumLaws G.operations) {a a' b b' c c' : SigCat hO}

/-- The square of the regrouping of three summands is structural. -/
theorem isOverMap_assoc (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    IsOverMap T (fun _ _ _ _ a => IsStructuralCell a)
      (f := (tensorLeftAssoc (sumFun hP hS)).map ((f ×ₘ g) ×ₘ h))
      (g := (tensorRightAssoc (sumFun hP hS)).map ((f ×ₘ g) ×ₘ h))
      (TightMap.sumAssoc a.as b.as c.as) (TightMap.sumAssoc a'.as b'.as c'.as)
      (sumAssocBordism (baseHom f) (baseHom g) (baseHom h)) :=
  G.isOverMap_of_isFillable T _ _ (isCellMap_of_isOver (isOver_sumAssocBordism _ _ _))
    (isFillable_sumAssoc f g h)

/-- The inverse square of the regrouping of three summands is structural. -/
theorem isOverMap_assocInv (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    IsOverMap T (fun _ _ _ _ a => IsStructuralCell a)
      (f := (tensorRightAssoc (sumFun hP hS)).map ((f ×ₘ g) ×ₘ h))
      (g := (tensorLeftAssoc (sumFun hP hS)).map ((f ×ₘ g) ×ₘ h))
      (TightMap.sumAssoc a.as b.as c.as).symm (TightMap.sumAssoc a'.as b'.as c'.as).symm
      (sumAssocBordism (baseHom f) (baseHom g) (baseHom h)).symm :=
  G.isOverMap_of_isFillable T _ _
    (isCellMap_of_isOver (isCellMap_symm (isOver_sumAssocBordism _ _ _)))
    ((isFillable_sumAssoc f g h).of_rightInverse
      (TightMap.sumAssoc a.as b.as c.as).bound.apply_symm_apply
      (TightMap.sumAssoc a'.as b'.as c'.as).bound.apply_symm_apply
      (sumAssocBordism (baseHom f) (baseHom g) (baseHom h)).apply_symm_apply)

/-- The square of the removal of an empty summand on the left is structural. -/
theorem isOverMap_left (f : a ⟶ a') :
    IsOverMap T (fun _ _ _ _ a => IsStructuralCell a) (f := (emptyLeft hP hS).map f) (g := f)
      (TightMap.emptySum a.as) (TightMap.emptySum a'.as) (emptySumBordism (baseHom f)) :=
  G.isOverMap_of_isFillable T _ _ (isCellMap_of_isOver (isOver_emptySumBordism _))
    (isFillable_emptySum (G.isProductOver_idData _) f)

/-- The inverse square of the removal of an empty summand on the left is structural. -/
theorem isOverMap_leftInv (f : a ⟶ a') :
    IsOverMap T (fun _ _ _ _ a => IsStructuralCell a) (f := f) (g := (emptyLeft hP hS).map f)
      (TightMap.emptySum a.as).symm (TightMap.emptySum a'.as).symm
      (emptySumBordism (baseHom f)).symm :=
  G.isOverMap_of_isFillable T _ _
    (isCellMap_of_isOver (isCellMap_symm (isOver_emptySumBordism _)))
    ((isFillable_emptySum (G.isProductOver_idData _) f).of_rightInverse
      (TightMap.emptySum a.as).bound.apply_symm_apply
      (TightMap.emptySum a'.as).bound.apply_symm_apply
      (emptySumBordism (baseHom f)).apply_symm_apply)

/-- The square of the removal of an empty summand on the right is structural. -/
theorem isOverMap_right (f : a ⟶ a') :
    IsOverMap T (fun _ _ _ _ a => IsStructuralCell a) (f := (emptyRight hP hS).map f) (g := f)
      (TightMap.sumEmpty a.as) (TightMap.sumEmpty a'.as) (sumEmptyBordism (baseHom f)) :=
  G.isOverMap_of_isFillable T _ _ (isCellMap_of_isOver (isOver_sumEmptyBordism _))
    (isFillable_sumEmpty (G.isProductOver_idData _) f)

/-- The inverse square of the removal of an empty summand on the right is structural. -/
theorem isOverMap_rightInv (f : a ⟶ a') :
    IsOverMap T (fun _ _ _ _ a => IsStructuralCell a) (f := f) (g := (emptyRight hP hS).map f)
      (TightMap.sumEmpty a.as).symm (TightMap.sumEmpty a'.as).symm
      (sumEmptyBordism (baseHom f)).symm :=
  G.isOverMap_of_isFillable T _ _
    (isCellMap_of_isOver (isCellMap_symm (isOver_sumEmptyBordism _)))
    ((isFillable_sumEmpty (G.isProductOver_idData _) f).of_rightInverse
      (TightMap.sumEmpty a.as).bound.apply_symm_apply
      (TightMap.sumEmpty a'.as).bound.apply_symm_apply
      (sumEmptyBordism (baseHom f)).apply_symm_apply)

/-- The square of the exchange of two summands is structural. -/
theorem isOverMap_braid (f : a ⟶ a') (g : b ⟶ b') :
    IsOverMap T (fun _ _ _ _ a => IsStructuralCell a) (f := (sumFun hP hS).map (f ×ₘ g))
      (g := (swappedSum hP hS).map (f ×ₘ g))
      (TightMap.sumComm a.as b.as) (TightMap.sumComm a'.as b'.as)
      (sumCommBordism (baseHom f) (baseHom g)) :=
  G.isOverMap_of_isFillable T _ _ (isCellMap_of_isOver (isOver_sumCommBordism _ _))
    (isFillable_sumComm f g)

/-- The inverse square of the exchange of two summands is structural. -/
theorem isOverMap_braidInv (f : a ⟶ a') (g : b ⟶ b') :
    IsOverMap T (fun _ _ _ _ a => IsStructuralCell a) (f := (swappedSum hP hS).map (f ×ₘ g))
      (g := (sumFun hP hS).map (f ×ₘ g))
      (TightMap.sumComm a.as b.as).symm (TightMap.sumComm a'.as b'.as).symm
      (sumCommBordism (baseHom f) (baseHom g)).symm :=
  G.isOverMap_of_isFillable T _ _
    (isCellMap_of_isOver (isCellMap_symm (isOver_sumCommBordism _ _)))
    ((isFillable_sumComm f g).of_rightInverse (TightMap.sumComm a.as b.as).bound.apply_symm_apply
      (TightMap.sumComm a'.as b'.as).bound.apply_symm_apply
      (sumCommBordism (baseHom f) (baseHom g)).apply_symm_apply)

end GluingData

end BordismPresentation.Signature

end
