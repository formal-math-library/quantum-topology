/-
What the associativity, unit and exchange squares of disjoint unions must satisfy.
-/
import Canon.Lemmas.Bordism.Oriented.SymmetricCompanions
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.TensorCompanions
import Canon.Lemmas.Bordism.SignatureEmpty

/-!
# Squares of regroupings with bounding manifolds

The regrouping of three summands, the removal of an empty summand and the exchange of two
summands of surfaces are to lie over those of the objects in both directions, so that their
squares have structural 2-morphisms, and these are to commute with all 2-morphisms.

## Main definitions

* `BordismPresentation.Signature.unitObj hO`: the empty object.
* `BordismPresentation.Signature.IsClosedFamilies hP hS`: the conditions.
-/

open CategoryTheory Bicategory BordismB BordismB.CSig
open scoped CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Signature

variable {O : Operations} {hO : OperationLaws O} {T : CompanionData O}
  {P : ∀ ⦃A B : Obj⦄ ⦃f g : CSig.Hom A B⦄, TwoClass f g → Prop}

variable (hO) in
/-- The empty object. -/
abbrev unitObj : SigCat hO :=
  Obj.empty

variable (hP : IsClosedCompanion O T P) (hS : SumLaws O)

/-- Taking the disjoint union with the empty object on the left. -/
abbrev emptyLeft : SigCat hO ⥤ᵖ SigCat hO :=
  (Bicategory.Prod.sectR (unitObj hO) (SigCat hO)).toPseudofunctor.comp (sumFun hP hS)

/-- Taking the disjoint union with the empty object on the right. -/
abbrev emptyRight : SigCat hO ⥤ᵖ SigCat hO :=
  (Bicategory.Prod.sectL (SigCat hO) (unitObj hO)).toPseudofunctor.comp (sumFun hP hS)

/-- The swapped disjoint union. -/
abbrev swappedSum : SigCat hO × SigCat hO ⥤ᵖ SigCat hO :=
  (Bicategory.Prod.swap (SigCat hO) (SigCat hO)).toPseudofunctor.comp (sumFun hP hS)

/-- The squares of the regroupings, of the removals of empty summands and of the exchanges are
structural in both directions and commute with 2-morphisms. -/
structure IsClosedFamilies (hO : OperationLaws O) (hP : IsClosedCompanion O T P)
    (hS : SumLaws O) : Prop where
  assoc {a a' b b' c c' : SigCat hO} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    IsOverMap T P (f := (tensorLeftAssoc (sumFun hP hS)).map ((f ×ₘ g) ×ₘ h))
      (g := (tensorRightAssoc (sumFun hP hS)).map ((f ×ₘ g) ×ₘ h))
      (TightMap.sumAssoc a.as b.as c.as) (TightMap.sumAssoc a'.as b'.as c'.as)
      (sumAssocBordism (baseHom f) (baseHom g) (baseHom h))
  assocInv {a a' b b' c c' : SigCat hO} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    IsOverMap T P (f := (tensorRightAssoc (sumFun hP hS)).map ((f ×ₘ g) ×ₘ h))
      (g := (tensorLeftAssoc (sumFun hP hS)).map ((f ×ₘ g) ×ₘ h))
      (TightMap.sumAssoc a.as b.as c.as).symm (TightMap.sumAssoc a'.as b'.as c'.as).symm
      (sumAssocBordism (baseHom f) (baseHom g) (baseHom h)).symm
  left {a a' : SigCat hO} (f : a ⟶ a') :
    IsOverMap T P (f := (emptyLeft hP hS).map f) (g := f)
      (TightMap.emptySum a.as) (TightMap.emptySum a'.as) (emptySumBordism (baseHom f))
  leftInv {a a' : SigCat hO} (f : a ⟶ a') :
    IsOverMap T P (f := f) (g := (emptyLeft hP hS).map f)
      (TightMap.emptySum a.as).symm (TightMap.emptySum a'.as).symm
      (emptySumBordism (baseHom f)).symm
  right {a a' : SigCat hO} (f : a ⟶ a') :
    IsOverMap T P (f := (emptyRight hP hS).map f) (g := f)
      (TightMap.sumEmpty a.as) (TightMap.sumEmpty a'.as) (sumEmptyBordism (baseHom f))
  rightInv {a a' : SigCat hO} (f : a ⟶ a') :
    IsOverMap T P (f := f) (g := (emptyRight hP hS).map f)
      (TightMap.sumEmpty a.as).symm (TightMap.sumEmpty a'.as).symm
      (sumEmptyBordism (baseHom f)).symm
  braid {a a' b b' : SigCat hO} (f : a ⟶ a') (g : b ⟶ b') :
    IsOverMap T P (f := (sumFun hP hS).map (f ×ₘ g)) (g := (swappedSum hP hS).map (f ×ₘ g))
      (TightMap.sumComm a.as b.as) (TightMap.sumComm a'.as b'.as)
      (sumCommBordism (baseHom f) (baseHom g))
  braidInv {a a' b b' : SigCat hO} (f : a ⟶ a') (g : b ⟶ b') :
    IsOverMap T P (f := (swappedSum hP hS).map (f ×ₘ g)) (g := (sumFun hP hS).map (f ×ₘ g))
      (TightMap.sumComm a.as b.as).symm (TightMap.sumComm a'.as b'.as).symm
      (sumCommBordism (baseHom f) (baseHom g)).symm
  assoc_natural {a a' b b' c c' : SigCat hO} {f f' : a ⟶ a'} {g g' : b ⟶ b'} {h h' : c ⟶ c'}
    (η : f ⟶ f') (θ : g ⟶ g') (ζ : h ⟶ h') :
    (tensorLeftAssoc (sumFun hP hS)).map₂
          ((η ×ₘ θ) ×ₘ ζ : ((f ×ₘ g) ×ₘ h : ((a, b), c) ⟶ ((a', b'), c')) ⟶ (f' ×ₘ g') ×ₘ h') ▷
        companionHom (a := (tensorLeftAssoc (sumFun hP hS)).obj ((a', b'), c'))
          (b := (tensorRightAssoc (sumFun hP hS)).obj ((a', b'), c')) T
          (TightMap.sumAssoc a'.as b'.as c'.as) ≫
        (overCell hP (assoc f' g' h')).hom =
      (overCell hP (assoc f g h)).hom ≫
        companionHom (a := (tensorLeftAssoc (sumFun hP hS)).obj ((a, b), c))
          (b := (tensorRightAssoc (sumFun hP hS)).obj ((a, b), c)) T
          (TightMap.sumAssoc a.as b.as c.as) ◁
          (tensorRightAssoc (sumFun hP hS)).map₂
            ((η ×ₘ θ) ×ₘ ζ : ((f ×ₘ g) ×ₘ h : ((a, b), c) ⟶ ((a', b'), c')) ⟶ (f' ×ₘ g') ×ₘ h')
  left_natural {a a' : SigCat hO} {f f' : a ⟶ a'} (η : f ⟶ f') :
    (emptyLeft hP hS).map₂ η ▷
        companionHom (a := (emptyLeft hP hS).obj a') (b := a') T (TightMap.emptySum a'.as) ≫
        (overCell hP (left f')).hom =
      (overCell hP (left f)).hom ≫
        companionHom (a := (emptyLeft hP hS).obj a) (b := a) T (TightMap.emptySum a.as) ◁ η
  right_natural {a a' : SigCat hO} {f f' : a ⟶ a'} (η : f ⟶ f') :
    (emptyRight hP hS).map₂ η ▷
        companionHom (a := (emptyRight hP hS).obj a') (b := a') T (TightMap.sumEmpty a'.as) ≫
        (overCell hP (right f')).hom =
      (overCell hP (right f)).hom ≫
        companionHom (a := (emptyRight hP hS).obj a) (b := a) T (TightMap.sumEmpty a.as) ◁ η
  braid_natural {a a' b b' : SigCat hO} {f f' : a ⟶ a'} {g g' : b ⟶ b'} (η : f ⟶ f')
    (θ : g ⟶ g') :
    (sumFun hP hS).map₂ (η ×ₘ θ : (f ×ₘ g : (a, b) ⟶ (a', b')) ⟶ f' ×ₘ g') ▷
        companionHom (a := (sumFun hP hS).obj (a', b')) (b := (swappedSum hP hS).obj (a', b')) T
          (TightMap.sumComm a'.as b'.as) ≫ (overCell hP (braid f' g')).hom =
      (overCell hP (braid f g)).hom ≫
        companionHom (a := (sumFun hP hS).obj (a, b)) (b := (swappedSum hP hS).obj (a, b)) T
          (TightMap.sumComm a.as b.as) ◁
        (swappedSum hP hS).map₂ (η ×ₘ θ : (f ×ₘ g : (a, b) ⟶ (a', b')) ⟶ f' ×ₘ g')

end BordismPresentation.Signature

end
