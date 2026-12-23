/-
The associativity, unit and exchange families with bounding manifolds.
-/
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.ClosedFamilies
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.Natural

/-!
# The families of regroupings with bounding manifolds

The regrouping of three summands, the removals of an empty summand and the exchange of two
summands are natural families of squares, with their inverses.  Their laws for identities and
composites are those of the families of the oriented bordism bicategory.

## Main definitions

* `BordismPresentation.Signature.assocEquiv`, `leftEquiv`, `rightEquiv`, `braidEquiv`.
-/

open CategoryTheory Bicategory BordismB BordismB.CSig
open scoped CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Signature

section Reassociation

variable {M : Type*} [Bicategory M] (F : M × M ⥤ᵖ M)

/-- The comparison of a right bracketing with an identity, without the reassociation. -/
theorem tensorRightAssoc_mapId_hom (X : (M × M) × M) :
    ((tensorRightAssoc F).mapId X).hom =
      ((((Pseudofunctor.id M).prod F).comp F).mapId (X.1.1, (X.1.2, X.2))).hom :=
  (congrArg (fun t => CategoryStruct.comp t
      ((((Pseudofunctor.id M).prod F).comp F).mapId (X.1.1, (X.1.2, X.2))).hom)
    ((((Pseudofunctor.id M).prod F).comp F).map₂_id _)).trans (Category.id_comp _)

/-- The comparison of a right bracketing with a composite, without the reassociation. -/
theorem tensorRightAssoc_mapComp_hom {X Y Z : (M × M) × M} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((tensorRightAssoc F).mapComp f g).hom =
      ((((Pseudofunctor.id M).prod F).comp F).mapComp (a := (X.1.1, (X.1.2, X.2)))
        (b := (Y.1.1, (Y.1.2, Y.2))) (c := (Z.1.1, (Z.1.2, Z.2)))
        (f.1.1 ×ₘ (f.1.2 ×ₘ f.2)) (g.1.1 ×ₘ (g.1.2 ×ₘ g.2))).hom :=
  (congrArg (fun t => CategoryStruct.comp t
      ((((Pseudofunctor.id M).prod F).comp F).mapComp (a := (X.1.1, (X.1.2, X.2)))
        (b := (Y.1.1, (Y.1.2, Y.2))) (c := (Z.1.1, (Z.1.2, Z.2)))
        (f.1.1 ×ₘ (f.1.2 ×ₘ f.2)) (g.1.1 ×ₘ (g.1.2 ×ₘ g.2))).hom)
    ((((Pseudofunctor.id M).prod F).comp F).map₂_id _)).trans (Category.id_comp _)

end Reassociation

variable {O : Operations} {hO : OperationLaws O} {T : CompanionData O}
  {P : ∀ ⦃A B : Obj⦄ ⦃f g : CSig.Hom A B⦄, TwoClass f g → Prop}
  {hP : IsClosedCompanion O T P} {hS : SumLaws O} (hF : IsClosedFamilies hO hP hS)

/-- The bracketing to the left has structural comparisons. -/
theorem isStructuralFunctor_leftAssoc :
    IsStructuralFunctor P (tensorLeftAssoc (sumFun hP hS (hO := hO))) :=
  IsStructuralFunctor.comp_sum hP hS
    (fun X => .sum hP hS ((IsStructuralFunctor.sum hP hS).mapId X.1)
      (.refl hP.toIsClosedStructural (𝟙 X.2)))
    fun f g => .sum hP hS ((IsStructuralFunctor.sum hP hS).mapComp f.1 g.1)
      (.refl hP.toIsClosedStructural (f.2 ≫ g.2))

/-- Adding the empty object on the left has structural comparisons. -/
theorem isStructuralFunctor_emptyLeft :
    IsStructuralFunctor P (emptyLeft hP hS (hO := hO)) :=
  IsStructuralFunctor.comp_sum hP hS
    (fun X => .sum hP hS (.refl hP.toIsClosedStructural (𝟙 _))
      (.refl hP.toIsClosedStructural (𝟙 X)))
    fun f g => .sum hP hS (.symm hP.toIsClosedStructural (.rightUnitor hP.toIsClosedStructural _))
      (.refl hP.toIsClosedStructural (f ≫ g))

/-- Adding the empty object on the right has structural comparisons. -/
theorem isStructuralFunctor_emptyRight :
    IsStructuralFunctor P (emptyRight hP hS (hO := hO)) :=
  IsStructuralFunctor.comp_sum hP hS
    (fun X => .sum hP hS (.refl hP.toIsClosedStructural (𝟙 X))
      (.refl hP.toIsClosedStructural (𝟙 _)))
    fun f g => .sum hP hS (.refl hP.toIsClosedStructural (f ≫ g))
      (.symm hP.toIsClosedStructural (.leftUnitor hP.toIsClosedStructural _))

/-- The swapped disjoint union has structural comparisons. -/
theorem isStructuralFunctor_swappedSum :
    IsStructuralFunctor P (swappedSum hP hS (hO := hO)) :=
  IsStructuralFunctor.comp_sum hP hS
    (fun X => .sum hP hS (.refl hP.toIsClosedStructural (𝟙 X.2))
      (.refl hP.toIsClosedStructural (𝟙 X.1)))
    fun f g => .sum hP hS (.refl hP.toIsClosedStructural (f.2 ≫ g.2))
      (.refl hP.toIsClosedStructural (f.1 ≫ g.1))

/-- The class of the swapped comparison of identities. -/
theorem baseCell_swappedSum_mapId (X : SigCat hO × SigCat hO) :
    baseCell ((swappedSum hP hS).mapId X).hom =
      ((((Bicategory.Prod.swap (Oriented.CobBicat 1) (Oriented.CobBicat 1)).toPseudofunctor.comp
        (Oriented.CobBicat.tensor 1))).mapId (base X.1, base X.2)).hom :=
  baseCell_comp_sum_mapId hP hS (Bicategory.Prod.swap (SigCat hO) (SigCat hO)).toPseudofunctor X
    (baseCell_id _) (baseCell_id _)

/-- The class of the swapped comparison of composites. -/
theorem baseCell_swappedSum_mapComp {X Y Z : SigCat hO × SigCat hO} (f : X ⟶ Y) (g : Y ⟶ Z) :
    baseCell ((swappedSum hP hS).mapComp f g).hom =
      ((((Bicategory.Prod.swap (Oriented.CobBicat 1) (Oriented.CobBicat 1)).toPseudofunctor.comp
        (Oriented.CobBicat.tensor 1))).mapComp (a := (base X.1, base X.2))
          (b := (base Y.1, base Y.2)) (c := (base Z.1, base Z.2))
          (baseHom f.1 ×ₘ baseHom f.2) (baseHom g.1 ×ₘ baseHom g.2)).hom :=
  baseCell_comp_sum_mapComp hP hS (Bicategory.Prod.swap (SigCat hO) (SigCat hO)).toPseudofunctor f g
    (baseCell_id _) (baseCell_id _)

/-- The natural family of the removal of an empty first summand. -/
def leftHom : (companions hP).Natural (emptyLeft hP hS) (Pseudofunctor.id (SigCat hO)) :=
  naturalOfBase isStructuralFunctor_emptyLeft (IsStructuralFunctor.id hP)
    (fun X => TightMap.emptySum X.as) (fun f => emptySumBordism (baseHom f)) (fun f => hF.left f)
    (fun η => hF.left_natural η)
    (fun X => by
      rw [baseCell_comp_sum_mapId hP hS _ X (baseCell_id _) (baseCell_id _)]
      refine Eq.trans ?_ ((Oriented.CobBicat.leftUnitFamily 1).natural.naturality_id (base X))
      exact congrArg (fun t => _ ≫ _ ◁ t) (baseCell_id _))
    fun f g => by
      rw [baseCell_comp_sum_mapComp hP hS _ f g (baseCell_rightUnitor_inv _) (baseCell_id _)]
      refine Eq.trans ?_
        ((Oriented.CobBicat.leftUnitFamily 1).natural.naturality_comp (baseHom f) (baseHom g))
      exact congrArg (fun t => _ ≫ _ ◁ t) (baseCell_id _)

/-- The class of the left bracketed comparison of identities. -/
theorem baseCell_leftAssoc_mapId (X : (SigCat hO × SigCat hO) × SigCat hO) :
    baseCell ((tensorLeftAssoc (sumFun hP hS)).mapId X).hom =
      ((tensorLeftAssoc (Oriented.CobBicat.tensor 1)).mapId
        ((base X.1.1, base X.1.2), base X.2)).hom :=
  baseCell_comp_sum_mapId hP hS ((sumFun hP hS).prod (Pseudofunctor.id (SigCat hO))) X
    (baseCell_mapId_hom hP hS X.1.1 X.1.2) (baseCell_id _)

/-- The class of the left bracketed comparison of composites. -/
theorem baseCell_leftAssoc_mapComp {X Y Z : (SigCat hO × SigCat hO) × SigCat hO} (f : X ⟶ Y)
    (g : Y ⟶ Z) :
    baseCell ((tensorLeftAssoc (sumFun hP hS)).mapComp f g).hom =
      ((tensorLeftAssoc (Oriented.CobBicat.tensor 1)).mapComp
        (a := ((base X.1.1, base X.1.2), base X.2)) (b := ((base Y.1.1, base Y.1.2), base Y.2))
        (c := ((base Z.1.1, base Z.1.2), base Z.2))
        ((baseHom f.1.1 ×ₘ baseHom f.1.2) ×ₘ baseHom f.2)
        ((baseHom g.1.1 ×ₘ baseHom g.1.2) ×ₘ baseHom g.2)).hom :=
  baseCell_comp_sum_mapComp hP hS ((sumFun hP hS).prod (Pseudofunctor.id (SigCat hO))) f g
    (baseCell_mapComp_hom hP hS f.1.1 g.1.1 f.1.2 g.1.2) (baseCell_id _)

/-- The class of the right bracketed comparison of identities. -/
theorem baseCell_rightAssoc_mapId (X : (SigCat hO × SigCat hO) × SigCat hO) :
    baseCell ((tensorRightAssoc (sumFun hP hS)).mapId X).hom =
      ((tensorRightAssoc (Oriented.CobBicat.tensor 1)).mapId
        ((base X.1.1, base X.1.2), base X.2)).hom :=
  ((congrArg baseCell (tensorRightAssoc_mapId_hom (sumFun hP hS) X)).trans
    (baseCell_comp_sum_mapId hP hS _ (X.1.1, (X.1.2, X.2))
      (baseCell_id _) (baseCell_mapId_hom hP hS X.1.2 X.2))).trans
    (tensorRightAssoc_mapId_hom (Oriented.CobBicat.tensor 1)
      ((base X.1.1, base X.1.2), base X.2)).symm

/-- The class of the right bracketed comparison of composites. -/
theorem baseCell_rightAssoc_mapComp {X Y Z : (SigCat hO × SigCat hO) × SigCat hO} (f : X ⟶ Y)
    (g : Y ⟶ Z) :
    baseCell ((tensorRightAssoc (sumFun hP hS)).mapComp f g).hom =
      ((tensorRightAssoc (Oriented.CobBicat.tensor 1)).mapComp
        (a := ((base X.1.1, base X.1.2), base X.2)) (b := ((base Y.1.1, base Y.1.2), base Y.2))
        (c := ((base Z.1.1, base Z.1.2), base Z.2))
        ((baseHom f.1.1 ×ₘ baseHom f.1.2) ×ₘ baseHom f.2)
        ((baseHom g.1.1 ×ₘ baseHom g.1.2) ×ₘ baseHom g.2)).hom :=
  ((congrArg baseCell (tensorRightAssoc_mapComp_hom (sumFun hP hS) f g)).trans
    (baseCell_comp_sum_mapComp hP hS _
      (X := (X.1.1, (X.1.2, X.2))) (Y := (Y.1.1, (Y.1.2, Y.2))) (Z := (Z.1.1, (Z.1.2, Z.2)))
      (f.1.1 ×ₘ (f.1.2 ×ₘ f.2)) (g.1.1 ×ₘ (g.1.2 ×ₘ g.2))
      (baseCell_id _) (baseCell_mapComp_hom hP hS f.1.2 g.1.2 f.2 g.2))).trans
    (tensorRightAssoc_mapComp_hom (Oriented.CobBicat.tensor 1)
      (X := ((base X.1.1, base X.1.2), base X.2)) (Y := ((base Y.1.1, base Y.1.2), base Y.2))
      (Z := ((base Z.1.1, base Z.1.2), base Z.2))
      ((baseHom f.1.1 ×ₘ baseHom f.1.2) ×ₘ baseHom f.2)
      ((baseHom g.1.1 ×ₘ baseHom g.1.2) ×ₘ baseHom g.2)).symm

/-- The bracketing to the right has structural comparisons. -/
theorem isStructuralFunctor_rightAssoc :
    IsStructuralFunctor P (tensorRightAssoc (sumFun hP hS (hO := hO))) where
  mapId X := .trans hP.toIsClosedStructural
    (.sum hP hS (.refl hP.toIsClosedStructural (𝟙 X.1.1)) (.sum hP hS
      (.refl hP.toIsClosedStructural (𝟙 X.1.2)) (.refl hP.toIsClosedStructural (𝟙 X.2))))
    (.trans hP.toIsClosedStructural (.sum hP hS (.refl hP.toIsClosedStructural (𝟙 X.1.1))
      ((IsStructuralFunctor.sum hP hS).mapId (X.1.2, X.2)))
      ((IsStructuralFunctor.sum hP hS).mapId _))
  mapComp f g := .trans hP.toIsClosedStructural
    (.sum hP hS (.refl hP.toIsClosedStructural (f.1.1 ≫ g.1.1)) (.sum hP hS
      (.refl hP.toIsClosedStructural (f.1.2 ≫ g.1.2)) (.refl hP.toIsClosedStructural (f.2 ≫ g.2))))
    (.trans hP.toIsClosedStructural (.sum hP hS (.refl hP.toIsClosedStructural (f.1.1 ≫ g.1.1))
      ((IsStructuralFunctor.sum hP hS).mapComp (f.1.2 ×ₘ f.2) (g.1.2 ×ₘ g.2)))
      ((IsStructuralFunctor.sum hP hS).mapComp _ _))

/-- The natural family of the regrouping. -/
def assocHom : (companions hP).Natural (tensorLeftAssoc (sumFun hP hS (hO := hO)))
    (tensorRightAssoc (sumFun hP hS (hO := hO))) :=
  naturalOfBase isStructuralFunctor_leftAssoc isStructuralFunctor_rightAssoc
    (fun X => TightMap.sumAssoc X.1.1.as X.1.2.as X.2.as)
    (fun f => sumAssocBordism (baseHom f.1.1) (baseHom f.1.2) (baseHom f.2))
    (fun f => hF.assoc f.1.1 f.1.2 f.2) (fun η => hF.assoc_natural η.1.1 η.1.2 η.2)
    (fun X => by
      rw [baseCell_leftAssoc_mapId, baseCell_rightAssoc_mapId]
      exact (Oriented.CobBicat.assocFamily 1).natural.naturality_id
        ((base X.1.1, base X.1.2), base X.2))
    fun f g => by
      rw [baseCell_leftAssoc_mapComp, baseCell_rightAssoc_mapComp]
      exact (Oriented.CobBicat.assocFamily 1).natural.naturality_comp
        ((baseHom f.1.1 ×ₘ baseHom f.1.2) ×ₘ baseHom f.2)
        ((baseHom g.1.1 ×ₘ baseHom g.1.2) ×ₘ baseHom g.2)

/-- The inverse squares of the regrouping commute with 2-morphisms. -/
theorem assocInv_natural {X Y : (SigCat hO × SigCat hO) × SigCat hO} {f g : X ⟶ Y} (η : f ⟶ g) :
    (tensorRightAssoc (sumFun hP hS)).map₂ η ▷
        companionHom (a := (tensorRightAssoc (sumFun hP hS)).obj Y)
          (b := (tensorLeftAssoc (sumFun hP hS)).obj Y) T
          (TightMap.sumAssoc Y.1.1.as Y.1.2.as Y.2.as).symm ≫
        (overCell hP (hF.assocInv g.1.1 g.1.2 g.2)).hom =
      (overCell hP (hF.assocInv f.1.1 f.1.2 f.2)).hom ≫
        companionHom (a := (tensorRightAssoc (sumFun hP hS)).obj X)
          (b := (tensorLeftAssoc (sumFun hP hS)).obj X) T
          (TightMap.sumAssoc X.1.1.as X.1.2.as X.2.as).symm ◁
          (tensorLeftAssoc (sumFun hP hS)).map₂ η :=
  (companions hP).naturality₂_of_inverse (hF.assoc f.1.1 f.1.2 f.2) (hF.assoc g.1.1 g.1.2 g.2)
    (hF.assocInv f.1.1 f.1.2 f.2) (hF.assocInv g.1.1 g.1.2 g.2) (TightMap.trans_symm _)
    (TightMap.trans_symm _) (TightMap.symm_trans _)
    (funext (sumAssocBordism (baseHom f.1.1) (baseHom f.1.2) (baseHom f.2)).symm_apply_apply)
    (funext (sumAssocBordism (baseHom g.1.1) (baseHom g.1.2) (baseHom g.2)).symm_apply_apply)
    (hF.assoc_natural η.1.1 η.1.2 η.2)

/-- The inverse natural family of the regrouping. -/
def assocInv : (companions hP).Natural (tensorRightAssoc (sumFun hP hS (hO := hO)))
    (tensorLeftAssoc (sumFun hP hS (hO := hO))) :=
  naturalOfBase isStructuralFunctor_rightAssoc isStructuralFunctor_leftAssoc
    (fun X => (TightMap.sumAssoc X.1.1.as X.1.2.as X.2.as).symm)
    (fun f => (sumAssocBordism (baseHom f.1.1) (baseHom f.1.2) (baseHom f.2)).symm)
    (fun f => hF.assocInv f.1.1 f.1.2 f.2) (fun η => assocInv_natural hF η)
    (fun X => by
      rw [baseCell_leftAssoc_mapId, baseCell_rightAssoc_mapId]
      exact (Oriented.CobBicat.assocFamily 1).symm.natural.naturality_id
        ((base X.1.1, base X.1.2), base X.2))
    fun f g => by
      rw [baseCell_leftAssoc_mapComp, baseCell_rightAssoc_mapComp]
      exact (Oriented.CobBicat.assocFamily 1).symm.natural.naturality_comp
        ((baseHom f.1.1 ×ₘ baseHom f.1.2) ×ₘ baseHom f.2)
        ((baseHom g.1.1 ×ₘ baseHom g.1.2) ×ₘ baseHom g.2)

/-- The inverse natural family of the removal of an empty first summand. -/
def leftInv : (companions hP).Natural (Pseudofunctor.id (SigCat hO)) (emptyLeft hP hS) :=
  naturalOfBase (IsStructuralFunctor.id hP) isStructuralFunctor_emptyLeft
    (fun X => (TightMap.emptySum X.as).symm) (fun f => (emptySumBordism (baseHom f)).symm)
    (fun f => hF.leftInv f)
    (fun {X Y f g} η => (companions hP).naturality₂_of_inverse
      (hF.left _) (hF.left _) (hF.leftInv _)
      (hF.leftInv _) (TightMap.trans_symm _) (TightMap.trans_symm _) (TightMap.symm_trans _)
      (funext (emptySumBordism (baseHom f)).symm_apply_apply)
      (funext (emptySumBordism (baseHom g)).symm_apply_apply)
      (hF.left_natural η))
    (fun X => by
      rw [baseCell_comp_sum_mapId hP hS _ X (baseCell_id _) (baseCell_id _)]
      refine Eq.trans ?_ (Eq.trans
        ((Oriented.CobBicat.leftUnitFamily 1).symm.natural.naturality_id (base X)) ?_)
      · rfl
      · exact congrArg (fun t => t ▷ _ ≫ _) (baseCell_id (𝟙 X)).symm)
    fun f g => by
      rw [baseCell_comp_sum_mapComp hP hS _ f g (baseCell_rightUnitor_inv _) (baseCell_id _)]
      refine Eq.trans ?_ (Eq.trans
        ((Oriented.CobBicat.leftUnitFamily 1).symm.natural.naturality_comp
        (baseHom f) (baseHom g)) ?_)
      · rfl
      · exact congrArg (fun t => t ▷ _ ≫ _) (baseCell_id (f ≫ g)).symm

/-- The natural family of the removal of an empty second summand. -/
def rightHom : (companions hP).Natural (emptyRight hP hS) (Pseudofunctor.id (SigCat hO)) :=
  naturalOfBase isStructuralFunctor_emptyRight (IsStructuralFunctor.id hP)
    (fun X => TightMap.sumEmpty X.as) (fun f => sumEmptyBordism (baseHom f)) (fun f => hF.right f)
    (fun η => hF.right_natural η)
    (fun X => by
      rw [baseCell_comp_sum_mapId hP hS _ X (baseCell_id _) (baseCell_id _)]
      refine Eq.trans ?_ ((Oriented.CobBicat.rightUnitFamily 1).natural.naturality_id (base X))
      exact congrArg (fun t => _ ≫ _ ◁ t) (baseCell_id _))
    fun f g => by
      rw [baseCell_comp_sum_mapComp hP hS _ f g (baseCell_id _) (baseCell_leftUnitor_inv _)]
      refine Eq.trans ?_
        ((Oriented.CobBicat.rightUnitFamily 1).natural.naturality_comp (baseHom f) (baseHom g))
      exact congrArg (fun t => _ ≫ _ ◁ t) (baseCell_id _)

/-- The inverse natural family of the removal of an empty second summand. -/
def rightInv : (companions hP).Natural (Pseudofunctor.id (SigCat hO)) (emptyRight hP hS) :=
  naturalOfBase (IsStructuralFunctor.id hP) isStructuralFunctor_emptyRight
    (fun X => (TightMap.sumEmpty X.as).symm) (fun f => (sumEmptyBordism (baseHom f)).symm)
    (fun f => hF.rightInv f)
    (fun {X Y f g} η => (companions hP).naturality₂_of_inverse
      (hF.right _) (hF.right _) (hF.rightInv _)
      (hF.rightInv _) (TightMap.trans_symm _) (TightMap.trans_symm _) (TightMap.symm_trans _)
      (funext (sumEmptyBordism (baseHom f)).symm_apply_apply)
      (funext (sumEmptyBordism (baseHom g)).symm_apply_apply)
      (hF.right_natural η))
    (fun X => by
      rw [baseCell_comp_sum_mapId hP hS _ X (baseCell_id _) (baseCell_id _)]
      refine Eq.trans ?_ (Eq.trans
        ((Oriented.CobBicat.rightUnitFamily 1).symm.natural.naturality_id (base X)) ?_)
      · rfl
      · exact congrArg (fun t => t ▷ _ ≫ _) (baseCell_id (𝟙 X)).symm)
    fun f g => by
      rw [baseCell_comp_sum_mapComp hP hS _ f g (baseCell_id _) (baseCell_leftUnitor_inv _)]
      refine Eq.trans ?_ (Eq.trans
        ((Oriented.CobBicat.rightUnitFamily 1).symm.natural.naturality_comp
        (baseHom f) (baseHom g)) ?_)
      · rfl
      · exact congrArg (fun t => t ▷ _ ≫ _) (baseCell_id (f ≫ g)).symm

/-- The natural family of the exchange. -/
def braidHom : (companions hP).Natural (sumFun hP hS) (swappedSum hP hS (hO := hO)) :=
  naturalOfBase (IsStructuralFunctor.sum hP hS) isStructuralFunctor_swappedSum
    (fun X => TightMap.sumComm X.1.as X.2.as)
    (fun f => sumCommBordism (baseHom f.1) (baseHom f.2)) (fun f => hF.braid f.1 f.2)
    (fun η => hF.braid_natural η.1 η.2)
    (fun X => by
      rw [baseCell_swappedSum_mapId, baseCell_mapId_hom hP hS X.1 X.2]
      exact (Oriented.CobBicat.braidFamily 1).natural.naturality_id (base X.1, base X.2))
    fun f g => by
      rw [baseCell_swappedSum_mapComp, show baseCell ((sumFun hP hS).mapComp f g).hom = _ from
        baseCell_mapComp_hom hP hS f.1 g.1 f.2 g.2]
      exact (Oriented.CobBicat.braidFamily 1).natural.naturality_comp
        (baseHom f.1 ×ₘ baseHom f.2) (baseHom g.1 ×ₘ baseHom g.2)

/-- The inverse natural family of the exchange. -/
def braidInv : (companions hP).Natural (swappedSum hP hS (hO := hO)) (sumFun hP hS) :=
  naturalOfBase isStructuralFunctor_swappedSum (IsStructuralFunctor.sum hP hS)
    (fun X => (TightMap.sumComm X.1.as X.2.as).symm)
    (fun f => (sumCommBordism (baseHom f.1) (baseHom f.2)).symm)
    (fun f => hF.braidInv f.1 f.2)
    (fun {X Y f g} η => (companions hP).naturality₂_of_inverse (hF.braid _ _) (hF.braid _ _)
      (hF.braidInv _ _) (hF.braidInv _ _) (TightMap.trans_symm _) (TightMap.trans_symm _)
      (TightMap.symm_trans _) (funext (sumCommBordism (baseHom f.1) (baseHom f.2)).symm_apply_apply)
      (funext (sumCommBordism (baseHom g.1) (baseHom g.2)).symm_apply_apply)
      (hF.braid_natural η.1 η.2))
    (fun X => by
      rw [baseCell_swappedSum_mapId, baseCell_mapId_hom hP hS X.1 X.2]
      exact (Oriented.CobBicat.braidFamily 1).symm.natural.naturality_id (base X.1, base X.2))
    fun f g => by
      rw [baseCell_swappedSum_mapComp, show baseCell ((sumFun hP hS).mapComp f g).hom = _ from
        baseCell_mapComp_hom hP hS f.1 g.1 f.2 g.2]
      exact (Oriented.CobBicat.braidFamily 1).symm.natural.naturality_comp
        (baseHom f.1 ×ₘ baseHom f.2) (baseHom g.1 ×ₘ baseHom g.2)

/-- The regrouping, as inverse natural families of squares. -/
def assocEquiv : (companions hP).NaturalEquiv (tensorLeftAssoc (sumFun hP hS (hO := hO)))
    (tensorRightAssoc (sumFun hP hS (hO := hO))) where
  hom := assocHom hF
  inv := assocInv hF
  hom_inv_app _ := TightMap.trans_symm _
  inv_hom_app _ := TightMap.symm_trans _
  hom_inv_core f :=
    funext (sumAssocBordism (baseHom f.1.1) (baseHom f.1.2) (baseHom f.2)).symm_apply_apply
  inv_hom_core f :=
    funext (sumAssocBordism (baseHom f.1.1) (baseHom f.1.2) (baseHom f.2)).apply_symm_apply

/-- The removal of an empty first summand, as inverse natural families of squares. -/
def leftEquiv : (companions hP).NaturalEquiv (emptyLeft hP hS)
    (Pseudofunctor.id (SigCat hO)) where
  hom := leftHom hF
  inv := leftInv hF
  hom_inv_app _ := TightMap.trans_symm _
  inv_hom_app _ := TightMap.symm_trans _
  hom_inv_core f := funext (emptySumBordism (baseHom f)).symm_apply_apply
  inv_hom_core f := funext (emptySumBordism (baseHom f)).apply_symm_apply

/-- The removal of an empty second summand, as inverse natural families of squares. -/
def rightEquiv : (companions hP).NaturalEquiv (emptyRight hP hS)
    (Pseudofunctor.id (SigCat hO)) where
  hom := rightHom hF
  inv := rightInv hF
  hom_inv_app _ := TightMap.trans_symm _
  inv_hom_app _ := TightMap.symm_trans _
  hom_inv_core f := funext (sumEmptyBordism (baseHom f)).symm_apply_apply
  inv_hom_core f := funext (sumEmptyBordism (baseHom f)).apply_symm_apply

/-- The exchange, as inverse natural families of squares. -/
def braidEquiv : (companions hP).NaturalEquiv (sumFun hP hS) (swappedSum hP hS (hO := hO)) where
  hom := braidHom hF
  inv := braidInv hF
  hom_inv_app _ := TightMap.trans_symm _
  inv_hom_app _ := TightMap.symm_trans _
  hom_inv_core f := funext (sumCommBordism (baseHom f.1) (baseHom f.2)).symm_apply_apply
  inv_hom_core f := funext (sumCommBordism (baseHom f.1) (baseHom f.2)).apply_symm_apply

end BordismPresentation.Signature

end
