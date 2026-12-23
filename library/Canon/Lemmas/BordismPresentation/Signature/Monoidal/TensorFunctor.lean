/-
The disjoint union as a homomorphism of the signature bordism bicategory.
-/
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.Tensor
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.Union

/-!
# The disjoint union of the signature bordism bicategory

Disjoint unions of objects, 1-morphisms and classes form a homomorphism of bicategories.  Its
coherence laws compare structural 2-morphisms, so they follow from those of the disjoint union
of oriented bordisms.

## Main definitions

* `BordismPresentation.Signature.tensor hO hP hS`: the homomorphism.
-/

open CategoryTheory Bicategory BordismB BordismB.CSig BordismB.TwoBordism
open scoped CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Signature

variable {O : Operations} {P : ∀ ⦃A B : Obj⦄ ⦃f g : CSig.Hom A B⦄, TwoClass f g → Prop}
  {A B C A' B' C' : Obj}

/-- A disjoint union of identity 2-morphisms is the identity. -/
theorem classSum_idCell (hO : OperationLaws O) (hP : IsClosedMonoidal O P) (f : CSig.Hom A B)
    (f' : CSig.Hom A' B') : classSum (O.idCell f) (O.idCell f') = O.idCell (f.sum f') := by
  refine hO.eq_of_structural hP.toIsClosedStructural (hP.classSum (hP.idCell _) (hP.idCell _))
    (hP.idCell _) ?_
  simp only [bordismClass_classSum, O.bordismClass_idCell]
  exact Class.sum_id_id _ _

/-- The comparison of composites followed by its inverse. -/
theorem tensorCompHom_vcomp_inv (hO : OperationLaws O) (hP : IsClosedMonoidal O P)
    (f : CSig.Hom A B) (g : CSig.Hom B C) (f' : CSig.Hom A' B') (g' : CSig.Hom B' C') :
    O.vcomp (O.tensorCompHom f g f' g') (O.tensorCompInv f g f' g') = O.idCell _ := by
  refine hO.eq_of_structural hP.toIsClosedStructural
    (hP.vcomp (hP.tensorCompHom f g f' g') (hP.tensorCompInv f g f' g')) (hP.idCell _) ?_
  simp only [O.bordismClass_tensorCompHom, O.bordismClass_tensorCompInv, O.bordismClass_vcomp,
    O.bordismClass_idCell]
  exact (Oriented.CobBicat.tensorMapComp f.bordism g.bordism f'.bordism g'.bordism).hom_inv_id

/-- The inverse comparison of composites followed by the comparison. -/
theorem tensorCompInv_vcomp_hom (hO : OperationLaws O) (hP : IsClosedMonoidal O P)
    (f : CSig.Hom A B) (g : CSig.Hom B C) (f' : CSig.Hom A' B') (g' : CSig.Hom B' C') :
    O.vcomp (O.tensorCompInv f g f' g') (O.tensorCompHom f g f' g') = O.idCell _ := by
  refine hO.eq_of_structural hP.toIsClosedStructural
    (hP.vcomp (hP.tensorCompInv f g f' g') (hP.tensorCompHom f g f' g')) (hP.idCell _) ?_
  simp only [O.bordismClass_tensorCompHom, O.bordismClass_tensorCompInv, O.bordismClass_vcomp,
    O.bordismClass_idCell]
  exact (Oriented.CobBicat.tensorMapComp f.bordism g.bordism f'.bordism g'.bordism).inv_hom_id

/-- A disjoint union of horizontal composites, through the comparisons. -/
theorem classSum_hcomp (hO : OperationLaws O) (hP : IsClosedMonoidal O P) (hS : SumLaws O)
    {f g : CSig.Hom A B} {h k : CSig.Hom B C} {f' g' : CSig.Hom A' B'} {h' k' : CSig.Hom B' C'}
    (a : TwoClass f g) (b : TwoClass h k) (a' : TwoClass f' g') (b' : TwoClass h' k') :
    classSum (O.hcomp a b) (O.hcomp a' b') = O.vcomp (O.tensorCompHom f h f' h')
      (O.vcomp (O.hcomp (classSum a a') (classSum b b')) (O.tensorCompInv g k g' k')) :=
  hO.eq_vcomp_of_vcomp_eq (tensorCompHom_vcomp_inv hO hP g k g' k') (hS.sum_hcomp a b a' b')

/-- The disjoint union, as a homomorphism of bicategories. -/
def tensor (hO : OperationLaws O) (hP : IsClosedMonoidal O P) (hS : SumLaws O) :
    letI := bicategory hO
    SigBicat × SigBicat ⥤ᵖ SigBicat :=
  letI := bicategory hO
  { obj := fun p => p.1.as.sum p.2.as
    map := fun f => CSig.Hom.sum f.1 f.2
    map₂ := fun η => classSum η.1 η.2
    map₂_id := fun f => classSum_idCell hO hP f.1 f.2
    map₂_comp := fun η θ => hS.sum_vcomp η.1 θ.1 η.2 θ.2
    mapId := fun p =>
      @Iso.mk _ (homCategory hO _ _) _ _ (O.tensorIdHom p.1.as p.2.as) (O.tensorIdInv p.1.as p.2.as)
        (by
          refine hO.eq_of_structural hP.toIsClosedStructural
            (hP.vcomp (hP.tensorIdHom _ _) (hP.tensorIdInv _ _)) (hP.idCell _) ?_
          change (O.vcomp (O.tensorIdHom _ _) (O.tensorIdInv _ _)).bordismClass =
            (O.idCell _).bordismClass
          simp only [O.bordismClass_tensorIdHom, O.bordismClass_tensorIdInv, O.bordismClass_vcomp,
            O.bordismClass_idCell]
          exact (Oriented.CobBicat.tensorMapId p.1.as.manifold p.2.as.manifold).hom_inv_id)
        (by
          refine hO.eq_of_structural hP.toIsClosedStructural
            (hP.vcomp (hP.tensorIdInv _ _) (hP.tensorIdHom _ _)) (hP.idCell _) ?_
          change (O.vcomp (O.tensorIdInv _ _) (O.tensorIdHom _ _)).bordismClass =
            (O.idCell _).bordismClass
          simp only [O.bordismClass_tensorIdHom, O.bordismClass_tensorIdInv, O.bordismClass_vcomp,
            O.bordismClass_idCell]
          exact (Oriented.CobBicat.tensorMapId p.1.as.manifold p.2.as.manifold).inv_hom_id)
    mapComp := fun f g =>
      @Iso.mk _ (homCategory hO _ _) _ _ (O.tensorCompHom f.1 g.1 f.2 g.2)
        (O.tensorCompInv f.1 g.1 f.2 g.2) (tensorCompHom_vcomp_inv hO hP _ _ _ _)
        (tensorCompInv_vcomp_hom hO hP _ _ _ _)
    map₂_whisker_left := fun {_ _ _} f {g h} η => by
      refine (classSum_hcomp hO hP hS (O.idCell f.1) η.1 (O.idCell f.2) η.2).trans ?_
      rw [classSum_idCell hO hP]
      rfl
    map₂_whisker_right := fun {_ _ _ f g} η h => by
      refine (classSum_hcomp hO hP hS η.1 (O.idCell h.1) η.2 (O.idCell h.2)).trans ?_
      rw [classSum_idCell hO hP]
      rfl
    map₂_associator := fun f g h => by
      change classSum (O.assocHom f.1 g.1 h.1) (O.assocHom f.2 g.2 h.2) =
        O.vcomp (O.tensorCompHom _ h.1 _ h.2)
          (O.vcomp (O.hcomp (O.tensorCompHom f.1 g.1 f.2 g.2) (O.idCell _))
            (O.vcomp (O.assocHom (f.1.sum f.2) (g.1.sum g.2) (h.1.sum h.2))
              (O.vcomp (O.hcomp (O.idCell _) (O.tensorCompInv g.1 h.1 g.2 h.2))
                (O.tensorCompInv f.1 _ f.2 _))))
      refine hO.eq_of_structural hP.toIsClosedStructural
        (hP.classSum (hP.assocHom _ _ _) (hP.assocHom _ _ _))
        (hP.vcomp (hP.tensorCompHom _ _ _ _) (hP.vcomp (hP.hcomp (hP.tensorCompHom _ _ _ _)
          (hP.idCell _)) (hP.vcomp (hP.assocHom _ _ _) (hP.vcomp (hP.hcomp (hP.idCell _)
            (hP.tensorCompInv _ _ _ _)) (hP.tensorCompInv _ _ _ _))))) ?_
      simp only [O.bordismClass_tensorCompHom, O.bordismClass_tensorCompInv, Operations.assocHom,
        bordismClass_classSum, O.bordismClass_vcomp, O.bordismClass_hcomp, O.bordismClass_cyl,
        O.bordismClass_idCell]
      exact BordismB.sum_assocDiffeo _ _ _ _ _ _
    map₂_left_unitor := fun {p q} f => by
      change classSum (O.leftHom f.1) (O.leftHom f.2) =
        O.vcomp (O.tensorCompHom (O.idData p.1.as).toHom f.1 (O.idData p.2.as).toHom f.2)
          (O.vcomp (O.hcomp (O.tensorIdHom p.1.as p.2.as) (O.idCell _))
            (O.leftHom (f.1.sum f.2)))
      refine hO.eq_of_structural hP.toIsClosedStructural
        (hP.classSum (hP.leftHom _) (hP.leftHom _))
        (hP.vcomp (hP.tensorCompHom _ _ _ _) (hP.vcomp (hP.hcomp (hP.tensorIdHom _ _)
          (hP.idCell _)) (hP.leftHom _))) ?_
      simp only [O.bordismClass_tensorCompHom, O.bordismClass_tensorIdHom, Operations.leftHom,
        bordismClass_classSum, O.bordismClass_vcomp, O.bordismClass_hcomp, O.bordismClass_cyl,
        O.bordismClass_idCell]
      exact (BordismB.sum_leftUnitDiffeo _ _).trans
        (congrArg (fun c => Class.vcomp _ (Class.vcomp (Class.hglue c _) _))
          (Oriented.CobBicat.tensorMapId_hom p.1.as.manifold p.2.as.manifold).symm)
    map₂_right_unitor := fun {p q} f => by
      change classSum (O.rightHom f.1) (O.rightHom f.2) =
        O.vcomp (O.tensorCompHom f.1 (O.idData q.1.as).toHom f.2 (O.idData q.2.as).toHom)
          (O.vcomp (O.hcomp (O.idCell _) (O.tensorIdHom q.1.as q.2.as))
            (O.rightHom (f.1.sum f.2)))
      refine hO.eq_of_structural hP.toIsClosedStructural
        (hP.classSum (hP.rightHom _) (hP.rightHom _))
        (hP.vcomp (hP.tensorCompHom _ _ _ _) (hP.vcomp (hP.hcomp (hP.idCell _)
          (hP.tensorIdHom _ _)) (hP.rightHom _))) ?_
      simp only [O.bordismClass_tensorCompHom, O.bordismClass_tensorIdHom, Operations.rightHom,
        bordismClass_classSum, O.bordismClass_vcomp, O.bordismClass_hcomp, O.bordismClass_cyl,
        O.bordismClass_idCell]
      exact (BordismB.sum_rightUnitDiffeo _ _).trans
        (congrArg (fun c => Class.vcomp _ (Class.vcomp (Class.hglue _ c) _))
          (Oriented.CobBicat.tensorMapId_hom q.1.as.manifold q.2.as.manifold).symm) }

end BordismPresentation.Signature

end
