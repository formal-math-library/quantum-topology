/-
The comparison 2-morphisms of disjoint unions in the signature bordism bicategory.
-/
import Canon.Bordism.TensorFunctor
import Canon.Lemmas.BordismPresentation.Signature.Bicat.Bicategory
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.ClassSum

/-!
# Disjoint unions and the operations

The comparisons of a disjoint union of identities and of composites are the 2-morphisms of
weight zero over those of the oriented bordism bicategory.  Two structural 2-morphisms over one
class are equal, so their coherence follows from that below; the two laws of general
2-morphisms say that disjoint union commutes with the compositions.

## Main definitions

* `BordismPresentation.Signature.Operations.tensorIdHom`, `tensorCompHom` and their inverses.
* `BordismPresentation.Signature.IsClosedMonoidal O P`: closed also under disjoint unions.
* `BordismPresentation.Signature.SumLaws O`: the two laws.
-/

open CategoryTheory Bicategory BordismB BordismB.CSig BordismB.TwoBordism

noncomputable section

namespace BordismPresentation.Signature

variable {O : Operations} {A B C A' B' C' : Obj}

namespace Operations

variable (O)

/-- The comparison of a disjoint union of identities with an identity. -/
def tensorIdHom (A B : Obj) :
    TwoClass ((O.idData A).toHom.sum (O.idData B).toHom) (O.idData (A.sum B)).toHom :=
  O.lift _ _ (Oriented.CobBicat.tensorMapId A.manifold B.manifold).hom

/-- The inverse comparison of a disjoint union of identities with an identity. -/
def tensorIdInv (A B : Obj) :
    TwoClass (O.idData (A.sum B)).toHom ((O.idData A).toHom.sum (O.idData B).toHom) :=
  O.lift _ _ (Oriented.CobBicat.tensorMapId A.manifold B.manifold).inv

/-- The comparison of a disjoint union of composites with a composite of disjoint unions. -/
def tensorCompHom (f : CSig.Hom A B) (g : CSig.Hom B C) (f' : CSig.Hom A' B')
    (g' : CSig.Hom B' C') :
    TwoClass ((O.compData f g).toHom.sum (O.compData f' g').toHom)
      (O.compData (f.sum f') (g.sum g')).toHom :=
  O.lift _ _ (Oriented.CobBicat.tensorMapComp f.bordism g.bordism f'.bordism g'.bordism).hom

/-- The inverse comparison of a disjoint union of composites with a composite of disjoint
unions. -/
def tensorCompInv (f : CSig.Hom A B) (g : CSig.Hom B C) (f' : CSig.Hom A' B')
    (g' : CSig.Hom B' C') :
    TwoClass (O.compData (f.sum f') (g.sum g')).toHom
      ((O.compData f g).toHom.sum (O.compData f' g').toHom) :=
  O.lift _ _ (Oriented.CobBicat.tensorMapComp f.bordism g.bordism f'.bordism g'.bordism).inv

/-- The class of the comparison of identities. -/
@[simp]
theorem bordismClass_tensorIdHom (A B : Obj) :
    (O.tensorIdHom A B).bordismClass =
      (Oriented.CobBicat.tensorMapId A.manifold B.manifold).hom :=
  O.bordismClass_lift _ _ _

/-- The class of the inverse comparison of identities. -/
@[simp]
theorem bordismClass_tensorIdInv (A B : Obj) :
    (O.tensorIdInv A B).bordismClass =
      (Oriented.CobBicat.tensorMapId A.manifold B.manifold).inv :=
  O.bordismClass_lift _ _ _

/-- The class of the comparison of composites. -/
@[simp]
theorem bordismClass_tensorCompHom (f : CSig.Hom A B) (g : CSig.Hom B C) (f' : CSig.Hom A' B')
    (g' : CSig.Hom B' C') : (O.tensorCompHom f g f' g').bordismClass =
      (Oriented.CobBicat.tensorMapComp f.bordism g.bordism f'.bordism g'.bordism).hom :=
  O.bordismClass_lift _ _ _

/-- The class of the inverse comparison of composites. -/
@[simp]
theorem bordismClass_tensorCompInv (f : CSig.Hom A B) (g : CSig.Hom B C) (f' : CSig.Hom A' B')
    (g' : CSig.Hom B' C') : (O.tensorCompInv f g f' g').bordismClass =
      (Oriented.CobBicat.tensorMapComp f.bordism g.bordism f'.bordism g'.bordism).inv :=
  O.bordismClass_lift _ _ _

end Operations

/-- A class of structural 2-morphisms closed also under disjoint unions, with the comparisons of
disjoint unions. -/
structure IsClosedMonoidal (O : Operations)
    (P : ∀ ⦃A B : Obj⦄ ⦃f g : CSig.Hom A B⦄, TwoClass f g → Prop) : Prop
    extends IsClosedStructural O P where
  classSum {A B A' B' : Obj} {f g : CSig.Hom A B} {f' g' : CSig.Hom A' B'} {a : TwoClass f g}
    {b : TwoClass f' g'} : P a → P b → P (classSum a b)
  tensorIdHom (A B : Obj) : P (O.tensorIdHom A B)
  tensorIdInv (A B : Obj) : P (O.tensorIdInv A B)
  tensorCompHom {A B C A' B' C' : Obj} (f : CSig.Hom A B) (g : CSig.Hom B C)
    (f' : CSig.Hom A' B') (g' : CSig.Hom B' C') : P (O.tensorCompHom f g f' g')
  tensorCompInv {A B C A' B' C' : Obj} (f : CSig.Hom A B) (g : CSig.Hom B C)
    (f' : CSig.Hom A' B') (g' : CSig.Hom B' C') : P (O.tensorCompInv f g f' g')

/-- Disjoint union commutes with both compositions of 2-morphisms. -/
structure SumLaws (O : Operations) : Prop where
  sum_vcomp {A B A' B' : Obj} {f g h : CSig.Hom A B} {f' g' h' : CSig.Hom A' B'}
    (a : TwoClass f g) (b : TwoClass g h) (a' : TwoClass f' g') (b' : TwoClass g' h') :
    classSum (O.vcomp a b) (O.vcomp a' b') = O.vcomp (classSum a a') (classSum b b')
  sum_hcomp {A B C A' B' C' : Obj} {f g : CSig.Hom A B} {h k : CSig.Hom B C}
    {f' g' : CSig.Hom A' B'} {h' k' : CSig.Hom B' C'} (a : TwoClass f g) (b : TwoClass h k)
    (a' : TwoClass f' g') (b' : TwoClass h' k') :
    O.vcomp (classSum (O.hcomp a b) (O.hcomp a' b')) (O.tensorCompHom g k g' k') =
      O.vcomp (O.tensorCompHom f h f' h') (O.hcomp (classSum a a') (classSum b b'))

end BordismPresentation.Signature

end
