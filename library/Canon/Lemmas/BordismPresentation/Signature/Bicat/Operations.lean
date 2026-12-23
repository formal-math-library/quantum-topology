/-
Compositions of the cells of the signature bordism bicategory and their laws.
-/
import Canon.Bordism.CobBicat
import Canon.Lemmas.BordismPresentation.Signature.Determined

/-!
# Operations on the cells

The data from which the bicategory of the cells with bounding manifolds is assembled: bounding
data over the glued surfaces and over the cylinders, a 2-morphism of signature weight zero over
every class of bordisms, and compositions of 2-morphisms over those of the classes of bordisms.

## Main definitions

* `BordismPresentation.Signature.HomOver A B S`: the bounding data over the surface `S`.
* `BordismPresentation.Signature.Operations`: the operations.
* `BordismPresentation.Signature.Operations.cyl`: the 2-morphism of weight zero over a mapping
  cylinder.
* `BordismPresentation.Signature.IsClosedStructural O P`: a predicate which contains the
  structure 2-morphisms, is closed under the compositions and has weight zero.
* `BordismPresentation.Signature.OperationLaws O`: the laws.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig BordismB.TwoBordism

/-- The data which make a surface between the 1-manifolds of two objects a 1-morphism. -/
structure HomOver (A B : Obj) (S : BordismB A.manifold B.manifold) where
  /-- The closed-up surface. -/
  closed : BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1)
  /-- The inclusion of the bounding surface of `A`. -/
  inclIn : A.bounding.carrier → closed.carrier
  /-- The inclusion of the surface. -/
  inclBordism : S.carrier → closed.carrier
  /-- The inclusion of the bounding surface of `B`. -/
  inclOut : B.bounding.reverse.carrier → closed.carrier
  /-- The closed surface is made of these three pieces. -/
  isClosedUp : IsClosedUpSurface A.bounding S B.bounding closed inclIn inclBordism inclOut
  /-- The bounding 3-manifold. -/
  bounding : TwoBordism (emptyBordism (ClosedOrientedManifold.empty 1)
    (ClosedOrientedManifold.empty 1)) closed
  /-- The bounding 3-manifold is componentwise. -/
  componentwise : IsComponentwise fun p : closed.carrier =>
    bounding.targetCollar (Manifold.halfLineMk 0, p)

/-- The 1-morphism of a surface with bounding data; its surface is that surface by definition. -/
@[reducible]
def HomOver.toHom {A B : Obj} {S : BordismB A.manifold B.manifold} (h : HomOver A B S) :
    CSig.Hom A B :=
  ⟨S, h.closed, h.inclIn, h.inclBordism, h.inclOut, h.isClosedUp, h.bounding, h.componentwise⟩

/-- Bounding data for the identities and the composites, the 2-morphisms of weight zero and the
compositions of 2-morphisms, each over the operation of the oriented bordism bicategory and
gluing the bounding manifolds. -/
structure Operations where
  /-- The bounding data of an identity. -/
  idData (A : Obj) : HomOver A A (BordismB.cylinder A.manifold)
  isProductOver_idData (A : Obj) : (idData A).toHom.IsProductOver id
  /-- The bounding data of a composite. -/
  compData {A B C : Obj} (f : CSig.Hom A B) (g : CSig.Hom B C) :
    HomOver A C (glue f.bordism g.bordism)
  /-- The inclusion of the bounding 3-manifold of the first factor of a composite. -/
  boundInl {A B C : Obj} (f : CSig.Hom A B) (g : CSig.Hom B C) :
    f.bounding.carrier → (compData f g).bounding.carrier
  /-- The inclusion of the bounding 3-manifold of the second factor of a composite. -/
  boundInr {A B C : Obj} (f : CSig.Hom A B) (g : CSig.Hom B C) :
    g.bounding.carrier → (compData f g).bounding.carrier
  isGluing_compData {A B C : Obj} (f : CSig.Hom A B) (g : CSig.Hom B C) :
    f.IsGluing g (compData f g).toHom (glueL f.bordism g.bordism) (glueR f.bordism g.bordism)
      (boundInl f g) (boundInr f g)
  /-- The 2-morphism of weight zero over a class of bordisms. -/
  lift {A B : Obj} (f g : CSig.Hom A B) (K : TwoBordism.Class f.bordism g.bordism) :
    TwoClass f g
  bordismClass_lift {A B : Obj} (f g : CSig.Hom A B)
    (K : TwoBordism.Class f.bordism g.bordism) : (lift f g K).bordismClass = K
  hasZeroSignature_lift {A B : Obj} (f g : CSig.Hom A B)
    (K : TwoBordism.Class f.bordism g.bordism) : (lift f g K).HasZeroSignature
  /-- The vertical composition. -/
  vcomp {A B : Obj} {f g h : CSig.Hom A B} : TwoClass f g → TwoClass g h → TwoClass f h
  /-- The horizontal composition. -/
  hcomp {A B C : Obj} {f f' : CSig.Hom A B} {g g' : CSig.Hom B C} :
    TwoClass f f' → TwoClass g g' →
      TwoClass (compData f g).toHom (compData f' g').toHom
  bordismClass_vcomp {A B : Obj} {f g h : CSig.Hom A B} (a : TwoClass f g) (b : TwoClass g h) :
    (vcomp a b).bordismClass = Class.vcomp a.bordismClass b.bordismClass
  bordismClass_hcomp {A B C : Obj} {f f' : CSig.Hom A B} {g g' : CSig.Hom B C}
    (a : TwoClass f f') (b : TwoClass g g') :
    (hcomp a b).bordismClass = Class.hglue a.bordismClass b.bordismClass
  isVComp {A B : Obj} {f g h : CSig.Hom A B} (a : TwoClass f g) (b : TwoClass g h) :
    a.IsVComp b (vcomp a b)
  isHComp {A B C : Obj} {f f' : CSig.Hom A B} {g g' : CSig.Hom B C} (a : TwoClass f f')
    (b : TwoClass g g') :
    TwoClass.IsHComp (h := (compData f g).toHom) (h' := (compData f' g').toHom)
      (glueL f.bordism g.bordism) (glueR f.bordism g.bordism) (glueL f'.bordism g'.bordism)
      (glueR f'.bordism g'.bordism) (boundInl f g) (boundInr f g) (boundInl f' g')
      (boundInr f' g') a b (hcomp a b)

namespace Operations

variable (O : Operations) {A B C D : Obj}

/-- The 2-morphism of weight zero over the mapping cylinder of a diffeomorphism of surfaces. -/
def cyl (f g : CSig.Hom A B) (p : CollarDiffeo f.bordism g.bordism) : TwoClass f g :=
  O.lift f g (Class.ofDiffeo p)

/-- The identity 2-morphism. -/
def idCell (f : CSig.Hom A B) : TwoClass f f :=
  O.cyl f f (CollarDiffeo.refl f.bordism)

/-- The associator. -/
def assocHom (f : CSig.Hom A B) (g : CSig.Hom B C) (h : CSig.Hom C D) :
    TwoClass (O.compData (O.compData f g).toHom h).toHom
      (O.compData f (O.compData g h).toHom).toHom :=
  O.cyl _ _ (assocDiffeo f.bordism g.bordism h.bordism)

/-- The inverse of the associator. -/
def assocInv (f : CSig.Hom A B) (g : CSig.Hom B C) (h : CSig.Hom C D) :
    TwoClass (O.compData f (O.compData g h).toHom).toHom
      (O.compData (O.compData f g).toHom h).toHom :=
  O.cyl _ _ (assocDiffeo f.bordism g.bordism h.bordism).symm

/-- The left unitor. -/
def leftHom (f : CSig.Hom A B) : TwoClass (O.compData (O.idData A).toHom f).toHom f :=
  O.cyl _ _ (leftUnitDiffeo f.bordism 1 one_pos)

/-- The inverse of the left unitor. -/
def leftInv (f : CSig.Hom A B) : TwoClass f (O.compData (O.idData A).toHom f).toHom :=
  O.cyl _ _ (leftUnitDiffeo f.bordism 1 one_pos).symm

/-- The right unitor. -/
def rightHom (f : CSig.Hom A B) : TwoClass (O.compData f (O.idData B).toHom).toHom f :=
  O.cyl _ _ (rightUnitDiffeo f.bordism 1 one_pos)

/-- The inverse of the right unitor. -/
def rightInv (f : CSig.Hom A B) : TwoClass f (O.compData f (O.idData B).toHom).toHom :=
  O.cyl _ _ (rightUnitDiffeo f.bordism 1 one_pos).symm

end Operations

/-- The predicate `P` contains the identities, the associators and the unitors with their
inverses, is closed under both compositions, and implies signature weight zero. -/
structure IsClosedStructural (O : Operations)
    (P : ∀ ⦃A B : Obj⦄ ⦃f g : CSig.Hom A B⦄, TwoClass f g → Prop) : Prop where
  idCell {A B : Obj} (f : CSig.Hom A B) : P (O.idCell f)
  assocHom {A B C D : Obj} (f : CSig.Hom A B) (g : CSig.Hom B C) (h : CSig.Hom C D) :
    P (O.assocHom f g h)
  assocInv {A B C D : Obj} (f : CSig.Hom A B) (g : CSig.Hom B C) (h : CSig.Hom C D) :
    P (O.assocInv f g h)
  leftHom {A B : Obj} (f : CSig.Hom A B) : P (O.leftHom f)
  leftInv {A B : Obj} (f : CSig.Hom A B) : P (O.leftInv f)
  rightHom {A B : Obj} (f : CSig.Hom A B) : P (O.rightHom f)
  rightInv {A B : Obj} (f : CSig.Hom A B) : P (O.rightInv f)
  vcomp {A B : Obj} {f g h : CSig.Hom A B} {a : TwoClass f g} {b : TwoClass g h} :
    P a → P b → P (O.vcomp a b)
  hcomp {A B C : Obj} {f f' : CSig.Hom A B} {g g' : CSig.Hom B C} {a : TwoClass f f'}
    {b : TwoClass g g'} : P a → P b → P (O.hcomp a b)
  hasZeroSignature {A B : Obj} {f g : CSig.Hom A B} {a : TwoClass f g} :
    P a → a.HasZeroSignature

/-- The laws from which the bicategory follows: signatures determine the classes, the structure
2-morphisms lie in a closed class of weight zero, and the laws of general 2-morphisms. -/
structure OperationLaws (O : Operations) : Prop where
  determine (A B : Obj) : WeightsDetermine A B
  structural : ∃ P : ∀ ⦃A B : Obj⦄ ⦃f g : CSig.Hom A B⦄, TwoClass f g → Prop,
    IsClosedStructural O P
  id_vcomp {A B : Obj} {f g : CSig.Hom A B} (a : TwoClass f g) : O.vcomp (O.idCell f) a = a
  vcomp_id {A B : Obj} {f g : CSig.Hom A B} (a : TwoClass f g) : O.vcomp a (O.idCell g) = a
  vcomp_assoc {A B : Obj} {f g h k : CSig.Hom A B} (a : TwoClass f g) (b : TwoClass g h)
    (c : TwoClass h k) : O.vcomp (O.vcomp a b) c = O.vcomp a (O.vcomp b c)
  hcomp_vcomp {A B C : Obj} {f f' f'' : CSig.Hom A B} {g g' g'' : CSig.Hom B C}
    (a : TwoClass f f') (a' : TwoClass f' f'') (b : TwoClass g g') (b' : TwoClass g' g'') :
    O.hcomp (O.vcomp a a') (O.vcomp b b') = O.vcomp (O.hcomp a b) (O.hcomp a' b')
  hcomp_assoc {A B C D : Obj} {f f' : CSig.Hom A B} {g g' : CSig.Hom B C}
    {h h' : CSig.Hom C D} (a : TwoClass f f') (b : TwoClass g g') (c : TwoClass h h') :
    O.vcomp (O.hcomp (O.hcomp a b) c) (O.assocHom f' g' h') =
      O.vcomp (O.assocHom f g h) (O.hcomp a (O.hcomp b c))
  hcomp_leftUnit {A B : Obj} {f g : CSig.Hom A B} (a : TwoClass f g) :
    O.vcomp (O.hcomp (O.idCell (O.idData A).toHom) a) (O.leftHom g) = O.vcomp (O.leftHom f) a
  hcomp_rightUnit {A B : Obj} {f g : CSig.Hom A B} (a : TwoClass f g) :
    O.vcomp (O.hcomp a (O.idCell (O.idData B).toHom)) (O.rightHom g) = O.vcomp (O.rightHom f) a

end BordismPresentation.Signature

end
