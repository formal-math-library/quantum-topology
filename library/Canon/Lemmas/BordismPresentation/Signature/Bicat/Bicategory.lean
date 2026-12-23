/-
The bicategory of the cells with bounding manifolds, from operations on them and their laws.
-/
import Canon.Bordism.SignatureGluing
import Canon.Lemmas.BordismPresentation.Signature.Bicat.Operations

/-!
# The bicategory of the cells with bounding manifolds

Operations on the cells with bounding manifolds which satisfy the laws give a bicategory on a
copy of the objects.  Its coherence cells are the 2-morphisms of weight zero over the mapping
cylinders: an equation between composites of these follows from the equation below it, as
signatures determine classes.

## Main definitions

* `BordismPresentation.Signature.SigBicat`: the objects, a copy of `BordismB.CSig.Obj`.
* `BordismPresentation.Signature.bicategory O hO`: the bicategory.

## Main results

* `BordismPresentation.Signature.OperationLaws.eq_of_structural`: two structural 2-morphisms
  over one class of bordisms are equal.
-/

open scoped Manifold ContDiff
open Set Function CategoryTheory

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig BordismB.TwoBordism

variable {O : Operations} {A B C D : Obj}

section Classes

variable (O)

/-- The class of the 2-morphism over a mapping cylinder. -/
@[simp]
theorem Operations.bordismClass_cyl (f g : CSig.Hom A B) (p : CollarDiffeo f.bordism g.bordism) :
    (O.cyl f g p).bordismClass = Class.ofDiffeo p :=
  O.bordismClass_lift _ _ _

/-- The class of an identity 2-morphism. -/
@[simp]
theorem Operations.bordismClass_idCell (f : CSig.Hom A B) :
    (O.idCell f).bordismClass = Class.id f.bordism :=
  (O.bordismClass_cyl f f _).trans (Class.ofDiffeo_refl _)

end Classes

namespace OperationLaws

/-- Two 2-morphisms which lie in a closed class of weight zero and have the same class of
bordisms are equal. -/
theorem eq_of_structural (hO : OperationLaws O)
    {P : ∀ ⦃A B : Obj⦄ ⦃f g : CSig.Hom A B⦄, TwoClass f g → Prop} (hP : IsClosedStructural O P)
    {f g : CSig.Hom A B} {a b : TwoClass f g} (ha : P a) (hb : P b)
    (h : a.bordismClass = b.bordismClass) : a = b :=
  WeightsDetermine.eq_of_hasZeroSignature (hO.determine A B) (hP.hasZeroSignature ha)
    (hP.hasZeroSignature hb) h

/-- The associator followed by its inverse. -/
theorem assocHom_vcomp_inv (hO : OperationLaws O) (f : CSig.Hom A B) (g : CSig.Hom B C)
    (h : CSig.Hom C D) : O.vcomp (O.assocHom f g h) (O.assocInv f g h) = O.idCell _ := by
  obtain ⟨P, hP⟩ := hO.structural
  refine hO.eq_of_structural hP (hP.vcomp (hP.assocHom f g h) (hP.assocInv f g h))
    (hP.idCell _) ?_
  simp [Operations.assocHom, Operations.assocInv, O.bordismClass_vcomp,
    Class.vcomp_ofDiffeo_symm]

/-- The inverse of the associator followed by the associator. -/
theorem assocInv_vcomp_hom (hO : OperationLaws O) (f : CSig.Hom A B) (g : CSig.Hom B C)
    (h : CSig.Hom C D) : O.vcomp (O.assocInv f g h) (O.assocHom f g h) = O.idCell _ := by
  obtain ⟨P, hP⟩ := hO.structural
  refine hO.eq_of_structural hP (hP.vcomp (hP.assocInv f g h) (hP.assocHom f g h))
    (hP.idCell _) ?_
  simp [Operations.assocHom, Operations.assocInv, O.bordismClass_vcomp,
    Class.vcomp_ofDiffeo_symm']

/-- The left unitor followed by its inverse. -/
theorem leftHom_vcomp_inv (hO : OperationLaws O) (f : CSig.Hom A B) :
    O.vcomp (O.leftHom f) (O.leftInv f) = O.idCell _ := by
  obtain ⟨P, hP⟩ := hO.structural
  refine hO.eq_of_structural hP (hP.vcomp (hP.leftHom f) (hP.leftInv f)) (hP.idCell _) ?_
  simp [Operations.leftHom, Operations.leftInv, O.bordismClass_vcomp, Class.vcomp_ofDiffeo_symm]

/-- The inverse of the left unitor followed by the left unitor. -/
theorem leftInv_vcomp_hom (hO : OperationLaws O) (f : CSig.Hom A B) :
    O.vcomp (O.leftInv f) (O.leftHom f) = O.idCell _ := by
  obtain ⟨P, hP⟩ := hO.structural
  refine hO.eq_of_structural hP (hP.vcomp (hP.leftInv f) (hP.leftHom f)) (hP.idCell _) ?_
  simp [Operations.leftHom, Operations.leftInv, O.bordismClass_vcomp,
    Class.vcomp_ofDiffeo_symm']

/-- The right unitor followed by its inverse. -/
theorem rightHom_vcomp_inv (hO : OperationLaws O) (f : CSig.Hom A B) :
    O.vcomp (O.rightHom f) (O.rightInv f) = O.idCell _ := by
  obtain ⟨P, hP⟩ := hO.structural
  refine hO.eq_of_structural hP (hP.vcomp (hP.rightHom f) (hP.rightInv f)) (hP.idCell _) ?_
  simp [Operations.rightHom, Operations.rightInv, O.bordismClass_vcomp,
    Class.vcomp_ofDiffeo_symm]

/-- The inverse of the right unitor followed by the right unitor. -/
theorem rightInv_vcomp_hom (hO : OperationLaws O) (f : CSig.Hom A B) :
    O.vcomp (O.rightInv f) (O.rightHom f) = O.idCell _ := by
  obtain ⟨P, hP⟩ := hO.structural
  refine hO.eq_of_structural hP (hP.vcomp (hP.rightInv f) (hP.rightHom f)) (hP.idCell _) ?_
  simp [Operations.rightHom, Operations.rightInv, O.bordismClass_vcomp,
    Class.vcomp_ofDiffeo_symm']

/-- The horizontal composite of two identities is the identity. -/
theorem hcomp_idCell_idCell (hO : OperationLaws O) (f : CSig.Hom A B) (g : CSig.Hom B C) :
    O.hcomp (O.idCell f) (O.idCell g) = O.idCell (O.compData f g).toHom := by
  obtain ⟨P, hP⟩ := hO.structural
  refine hO.eq_of_structural hP (hP.hcomp (hP.idCell f) (hP.idCell g)) (hP.idCell _) ?_
  simp [O.bordismClass_hcomp, Class.hglue_id_id]

/-- A 2-morphism may be moved past an invertible one. -/
theorem eq_vcomp_of_vcomp_eq (hO : OperationLaws O) {f f' g g' : CSig.Hom A B}
    {x : TwoClass f g} {p : TwoClass g g'} {q : TwoClass g' g} {u : TwoClass f f'}
    {y : TwoClass f' g'} (hpq : O.vcomp p q = O.idCell g) (h : O.vcomp x p = O.vcomp u y) :
    x = O.vcomp u (O.vcomp y q) := by
  rw [← hO.vcomp_assoc, ← h, hO.vcomp_assoc, hpq, hO.vcomp_id]

end OperationLaws

/-- The objects of the bicategory of the cells with bounding manifolds: a copy of the closed
oriented 1-manifolds with their bounding surfaces. -/
def SigBicat : Type 1 :=
  Obj

namespace SigBicat

/-- The object with its bounding surface. -/
@[reducible]
def as (X : SigBicat) : Obj :=
  X

end SigBicat

variable (O) in
/-- The 1-morphisms, their composition and identities. -/
@[reducible]
def categoryStruct : CategoryStruct.{1} SigBicat where
  Hom X Y := CSig.Hom X.as Y.as
  id X := (O.idData X.as).toHom
  comp f g := (O.compData f g).toHom

/-- The 2-morphisms between two 1-morphisms, composed vertically. -/
@[reducible]
def homCategory (hO : OperationLaws O) (X Y : SigBicat) :
    Category.{1} (CSig.Hom X.as Y.as) where
  Hom f g := TwoClass f g
  id f := O.idCell f
  comp a b := O.vcomp a b
  id_comp := hO.id_vcomp
  comp_id := hO.vcomp_id
  assoc := hO.vcomp_assoc

/-- **The bicategory of the cells with bounding manifolds**: compositions and structure cells
are those of the operations, whiskering is the horizontal composition with an identity. -/
@[reducible]
def bicategory (hO : OperationLaws O) : Bicategory.{1, 1} SigBicat where
  toCategoryStruct := categoryStruct O
  homCategory X Y := homCategory hO X Y
  whiskerLeft f _ _ η := O.hcomp (O.idCell f) η
  whiskerRight η h := O.hcomp η (O.idCell h)
  associator f g h :=
    @Iso.mk _ (homCategory hO _ _) _ _ (O.assocHom f g h) (O.assocInv f g h)
      (hO.assocHom_vcomp_inv f g h) (hO.assocInv_vcomp_hom f g h)
  leftUnitor f :=
    @Iso.mk _ (homCategory hO _ _) _ _ (O.leftHom f) (O.leftInv f)
      (hO.leftHom_vcomp_inv f) (hO.leftInv_vcomp_hom f)
  rightUnitor f :=
    @Iso.mk _ (homCategory hO _ _) _ _ (O.rightHom f) (O.rightInv f)
      (hO.rightHom_vcomp_inv f) (hO.rightInv_vcomp_hom f)
  whiskerLeft_id f g := hO.hcomp_idCell_idCell f g
  whiskerLeft_comp f g h i η θ := by
    change O.hcomp (O.idCell f) (O.vcomp η θ) =
      O.vcomp (O.hcomp (O.idCell f) η) (O.hcomp (O.idCell f) θ)
    rw [← hO.hcomp_vcomp, hO.vcomp_id]
  id_whiskerLeft η :=
    hO.eq_vcomp_of_vcomp_eq (hO.leftHom_vcomp_inv _) (hO.hcomp_leftUnit η)
  comp_whiskerLeft f g h h' η := by
    have e := hO.hcomp_assoc (O.idCell f) (O.idCell g) η
    rw [hO.hcomp_idCell_idCell] at e
    exact hO.eq_vcomp_of_vcomp_eq (hO.assocHom_vcomp_inv _ _ _) e
  id_whiskerRight f g := hO.hcomp_idCell_idCell f g
  comp_whiskerRight η θ i := by
    change O.hcomp (O.vcomp η θ) (O.idCell i) =
      O.vcomp (O.hcomp η (O.idCell i)) (O.hcomp θ (O.idCell i))
    rw [← hO.hcomp_vcomp, hO.vcomp_id]
  whiskerRight_id η :=
    hO.eq_vcomp_of_vcomp_eq (hO.rightHom_vcomp_inv _) (hO.hcomp_rightUnit η)
  whiskerRight_comp {W X Y Z} f f' η g h := by
    have e := hO.hcomp_assoc η (O.idCell g) (O.idCell h)
    rw [hO.hcomp_idCell_idCell] at e
    change O.hcomp η (O.idCell (O.compData g h).toHom) = O.vcomp (O.assocInv f g h)
      (O.vcomp (O.hcomp (O.hcomp η (O.idCell g)) (O.idCell h)) (O.assocHom f' g h))
    rw [e, ← hO.vcomp_assoc, hO.assocInv_vcomp_hom, hO.id_vcomp]
  whisker_assoc f g g' η h :=
    hO.eq_vcomp_of_vcomp_eq (hO.assocHom_vcomp_inv _ _ _)
      (hO.hcomp_assoc (O.idCell f) η (O.idCell h))
  whisker_exchange {X Y Z} {f g h i} η θ := by
    change O.vcomp (O.hcomp (O.idCell f) θ) (O.hcomp η (O.idCell i)) =
      O.vcomp (O.hcomp η (O.idCell h)) (O.hcomp (O.idCell g) θ)
    rw [← hO.hcomp_vcomp, ← hO.hcomp_vcomp]
    simp only [hO.id_vcomp, hO.vcomp_id]
  pentagon {V W X Y Z} f g h i := by
    obtain ⟨P, hP⟩ := hO.structural
    change O.vcomp (O.hcomp (O.assocHom f g h) (O.idCell i))
        (O.vcomp (O.assocHom f (O.compData g h).toHom i)
          (O.hcomp (O.idCell f) (O.assocHom g h i))) =
      O.vcomp (O.assocHom (O.compData f g).toHom h i) (O.assocHom f g (O.compData h i).toHom)
    refine hO.eq_of_structural hP
      (hP.vcomp (hP.hcomp (hP.assocHom f g h) (hP.idCell i))
        (hP.vcomp (hP.assocHom f (O.compData g h).toHom i)
          (hP.hcomp (hP.idCell f) (hP.assocHom g h i))))
      (hP.vcomp (hP.assocHom (O.compData f g).toHom h i)
        (hP.assocHom f g (O.compData h i).toHom)) ?_
    simp only [Operations.assocHom, O.bordismClass_vcomp, O.bordismClass_hcomp,
      O.bordismClass_cyl, O.bordismClass_idCell]
    rw [← Class.ofDiffeo_refl, ← Class.ofDiffeo_refl, Class.hglue_ofDiffeo, Class.hglue_ofDiffeo,
      Class.vcomp_ofDiffeo, Class.vcomp_ofDiffeo, Class.vcomp_ofDiffeo, pentagon_assocDiffeo]
  triangle {X Y Z} f g := by
    obtain ⟨P, hP⟩ := hO.structural
    change O.vcomp (O.assocHom f (O.idData Y.as).toHom g)
        (O.hcomp (O.idCell f) (O.leftHom g)) = O.hcomp (O.rightHom f) (O.idCell g)
    refine hO.eq_of_structural hP
      (hP.vcomp (hP.assocHom f (O.idData Y.as).toHom g)
        (hP.hcomp (hP.idCell f) (hP.leftHom g)))
      (hP.hcomp (hP.rightHom f) (hP.idCell g)) ?_
    simp only [Operations.assocHom, Operations.leftHom, Operations.rightHom,
      O.bordismClass_vcomp, O.bordismClass_hcomp, O.bordismClass_cyl, O.bordismClass_idCell]
    exact Class.triangle f.bordism g.bordism

end BordismPresentation.Signature

end
