/-
The families of regroupings of disjoint unions are closed.
-/
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.RegroupNaturalEmpty

/-!
# Closed families of regroupings

The regroupings and the exchanges of disjoint unions of representatives are piece maps which
transport the weights, so their squares commute with all 2-morphisms.  Together with the removals
of empty summands they give closed families for the operations by chosen gluings.

## Main results

* `GluingData.assoc_natural`, `GluingData.braid_natural`.
* `GluingData.isClosedFamilies`.
-/

open scoped ContDiff
open CategoryTheory Bicategory
open scoped CategoryTheory.Prod
open Oriented.CobBicat (exists_related_sumAssoc exists_related_sumComm)

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig BordismB.TwoBordism

namespace GluingData

variable (G : GluingData) {hO : OperationLaws G.operations} {T : CompanionData G.operations}
  (hP : IsClosedCompanion G.operations T fun _ _ _ _ a => IsStructuralCell a)
  (hS : SumLaws G.operations) (hL : IsLocal) (hN : IsNeutral)

include hL hN

/-- **The regrouping of three summands commutes with 2-morphisms.** -/
theorem assoc_natural {a a' b b' c c' : SigCat hO} {f f' : a ⟶ a'} {g g' : b ⟶ b'}
    {h h' : c ⟶ c'} (η : f ⟶ f') (θ : g ⟶ g') (ζ : h ⟶ h') :
    (tensorLeftAssoc (sumFun hP hS)).map₂
          ((η ×ₘ θ) ×ₘ ζ : ((f ×ₘ g) ×ₘ h : ((a, b), c) ⟶ ((a', b'), c')) ⟶ (f' ×ₘ g') ×ₘ h') ▷
        companionHom (a := (tensorLeftAssoc (sumFun hP hS)).obj ((a', b'), c'))
          (b := (tensorRightAssoc (sumFun hP hS)).obj ((a', b'), c')) T
          (TightMap.sumAssoc a'.as b'.as c'.as) ≫
        (overCell hP (G.isOverMap_assoc hP hS f' g' h')).hom =
      (overCell hP (G.isOverMap_assoc hP hS f g h)).hom ≫
        companionHom (a := (tensorLeftAssoc (sumFun hP hS)).obj ((a, b), c))
          (b := (tensorRightAssoc (sumFun hP hS)).obj ((a, b), c)) T
          (TightMap.sumAssoc a.as b.as c.as) ◁
          (tensorRightAssoc (sumFun hP hS)).map₂
            ((η ×ₘ θ) ×ₘ ζ : ((f ×ₘ g) ×ₘ h : ((a, b), c) ⟶ ((a', b'), c')) ⟶
              (f' ×ₘ g') ×ₘ h') := by
  induction η using Quot.ind with | mk x => ?_
  induction θ using Quot.ind with | mk y => ?_
  induction ζ using Quot.ind with | mk v => ?_
  obtain ⟨j, i, hji, hj⟩ := exists_sumAssoc_piece x y v
  have e₁ : TwoClass.mk ((x.sum y).sum v) =
      classSum (classSum (TwoClass.mk x) (TwoClass.mk y)) (TwoClass.mk v) :=
    ((congrArg (classSum · _) (classSum_mk (hL.determine _ _) x y)).trans
      (classSum_mk (hL.determine _ _) _ _)).symm
  have e₂ : TwoClass.mk (x.sum (y.sum v)) =
      classSum (TwoClass.mk x) (classSum (TwoClass.mk y) (TwoClass.mk v)) :=
    ((congrArg (classSum _) (classSum_mk (hL.determine _ _) y v)).trans
      (classSum_mk (hL.determine _ _) _ _)).symm
  obtain ⟨W, W', e, h₁, h₂, he⟩ := exists_related_sumAssoc
    (Class.mk x.bordism) (Class.mk y.bordism) (Class.mk v.bordism)
  have c₁ := h₁.trans ((bordismClass_classSum (classSum (TwoClass.mk x) (TwoClass.mk y))
    (TwoClass.mk v)).trans (congrArg (Class.sum · _)
      (bordismClass_classSum (TwoClass.mk x) (TwoClass.mk y)))).symm
  have c₂ := h₂.trans ((bordismClass_classSum (TwoClass.mk x)
    (classSum (TwoClass.mk y) (TwoClass.mk v))).trans (congrArg (Class.sum _)
      (bordismClass_classSum (TwoClass.mk y) (TwoClass.mk v)))).symm
  exact G.natural_of_piece hP hL hN
    (f := (tensorLeftAssoc (sumFun hP hS)).map ((f ×ₘ g) ×ₘ h))
    (g := (tensorRightAssoc (sumFun hP hS)).map ((f ×ₘ g) ×ₘ h))
    (f₂ := (tensorLeftAssoc (sumFun hP hS)).map ((f' ×ₘ g') ×ₘ h'))
    (g₂ := (tensorRightAssoc (sumFun hP hS)).map ((f' ×ₘ g') ×ₘ h'))
    (η := classSum (classSum (TwoClass.mk x) (TwoClass.mk y)) (TwoClass.mk v))
    (θ := classSum (TwoClass.mk x) (classSum (TwoClass.mk y) (TwoClass.mk v)))
    (TightMap.sumAssoc a.as b.as c.as) (TightMap.sumAssoc a'.as b'.as c'.as)
    (isOver_sumAssocBordism (baseHom f) (baseHom g) (baseHom h))
    (isOver_sumAssocBordism (baseHom f') (baseHom g') (baseHom h'))
    (isFillable_sumAssoc f g h) (isFillable_sumAssoc f' g' h')
    (G.isOverMap_assoc hP hS f g h) (G.isOverMap_assoc hP hS f' g' h')
    e₁ e₂ hji hj ⟨W, W', e, c₁, c₂, he⟩

/-- **The exchange of two summands commutes with 2-morphisms.** -/
theorem braid_natural {a a' b b' : SigCat hO} {f f' : a ⟶ a'} {g g' : b ⟶ b'} (η : f ⟶ f')
    (θ : g ⟶ g') :
    (sumFun hP hS).map₂ (η ×ₘ θ : (f ×ₘ g : (a, b) ⟶ (a', b')) ⟶ f' ×ₘ g') ▷
        companionHom (a := (sumFun hP hS).obj (a', b')) (b := (swappedSum hP hS).obj (a', b')) T
          (TightMap.sumComm a'.as b'.as) ≫ (overCell hP (G.isOverMap_braid hP hS f' g')).hom =
      (overCell hP (G.isOverMap_braid hP hS f g)).hom ≫
        companionHom (a := (sumFun hP hS).obj (a, b)) (b := (swappedSum hP hS).obj (a, b)) T
          (TightMap.sumComm a.as b.as) ◁
        (swappedSum hP hS).map₂ (η ×ₘ θ : (f ×ₘ g : (a, b) ⟶ (a', b')) ⟶ f' ×ₘ g') := by
  induction η using Quot.ind with | mk x => ?_
  induction θ using Quot.ind with | mk y => ?_
  obtain ⟨j, i, hji, hj⟩ := exists_sumComm_piece x y
  obtain ⟨W, W', e, h₁, h₂, he⟩ := exists_related_sumComm
    (Class.mk x.bordism) (Class.mk y.bordism)
  have c₁ := h₁.trans (bordismClass_classSum (TwoClass.mk x) (TwoClass.mk y)).symm
  have c₂ := h₂.trans (bordismClass_classSum (TwoClass.mk y) (TwoClass.mk x)).symm
  exact G.natural_of_piece hP hL hN
    (f := (sumFun hP hS).map (f ×ₘ g)) (g := (swappedSum hP hS).map (f ×ₘ g))
    (f₂ := (sumFun hP hS).map (f' ×ₘ g')) (g₂ := (swappedSum hP hS).map (f' ×ₘ g'))
    (η := classSum (TwoClass.mk x) (TwoClass.mk y))
    (θ := classSum (TwoClass.mk y) (TwoClass.mk x))
    (TightMap.sumComm a.as b.as) (TightMap.sumComm a'.as b'.as)
    (isOver_sumCommBordism (baseHom f) (baseHom g))
    (isOver_sumCommBordism (baseHom f') (baseHom g'))
    (isFillable_sumComm f g) (isFillable_sumComm f' g')
    (G.isOverMap_braid hP hS f g) (G.isOverMap_braid hP hS f' g')
    (classSum_mk (hL.determine _ _) x y).symm (classSum_mk (hL.determine _ _) y x).symm
    hji hj ⟨W, W', e, c₁, c₂, he⟩

/-- **The regroupings, the removals of empty summands and the exchanges give closed families.** -/
theorem isClosedFamilies : IsClosedFamilies hO hP hS where
  assoc := G.isOverMap_assoc hP hS
  assocInv := G.isOverMap_assocInv hP hS
  left := G.isOverMap_left hP hS
  leftInv := G.isOverMap_leftInv hP hS
  right := G.isOverMap_right hP hS
  rightInv := G.isOverMap_rightInv hP hS
  braid := G.isOverMap_braid hP hS
  braidInv := G.isOverMap_braidInv hP hS
  assoc_natural := G.assoc_natural hP hS hL hN
  left_natural := G.left_natural hP hS hL hN
  right_natural := G.right_natural hP hS hL hN
  braid_natural := G.braid_natural hP hS hL hN

end GluingData

end BordismPresentation.Signature

end
