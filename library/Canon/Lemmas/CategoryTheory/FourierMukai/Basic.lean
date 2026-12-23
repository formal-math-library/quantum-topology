import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.CategoryTheory.MorphismProperty.Basic
import Mathlib.CategoryTheory.Products.Associator
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Pullback, pushforward and tensor products, without coherence

The calculus of Fourier–Mukai kernels only uses natural isomorphisms between composites of derived
pullbacks, pushforwards and tensor products, and none of their coherence laws.  We bundle exactly
these isomorphisms and derive from them the forms used on families of objects indexed by an
auxiliary category, so that every later isomorphism is natural in all its arguments at once.

## Main definitions

* `FourierMukai.KernelTheory W D`: pullback, pushforward and tensor product on the categories
  `D X`, with projection formula and base change along morphisms in `W`.
* `FourierMukai.KernelTheory.ten`: the tensor product of two families.
-/

universe w v₁ v₂ u₁ u₂ u₃

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace FourierMukai

variable {S : Type u₁} [Category.{v₁} S]

/-- Pullback, pushforward and tensor product on a family of categories, with the natural
isomorphisms that composition of kernels uses.  No coherence between the isomorphisms is asked. -/
structure KernelTheory (W : MorphismProperty S) (D : S → Type u₂) [∀ X, Category.{v₂} (D X)] where
  /-- The pullback along a morphism. -/
  pull {X Y : S} (f : X ⟶ Y) : D Y ⥤ D X
  /-- The pushforward along a morphism. -/
  push {X Y : S} (f : X ⟶ Y) : D X ⥤ D Y
  /-- The tensor product. -/
  tensor (X : S) : D X × D X ⥤ D X
  /-- The unit of the tensor product. -/
  unit (X : S) : D X
  /-- Pullback along an identity. -/
  pullId (X : S) : pull (𝟙 X) ≅ 𝟭 (D X)
  /-- Pullback along a composite. -/
  pullComp {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z) : pull g ⋙ pull f ≅ pull (f ≫ g)
  /-- Pushforward along an identity. -/
  pushId (X : S) : push (𝟙 X) ≅ 𝟭 (D X)
  /-- Pushforward along a composite. -/
  pushComp {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z) : push f ⋙ push g ≅ push (f ≫ g)
  /-- Associativity of the tensor product. -/
  assoc (X : S) : (tensor X).prod (𝟭 (D X)) ⋙ tensor X ≅
    prod.associator (D X) (D X) (D X) ⋙ (𝟭 (D X)).prod (tensor X) ⋙ tensor X
  /-- Commutativity of the tensor product. -/
  comm (X : S) : tensor X ≅ CategoryTheory.Prod.swap (D X) (D X) ⋙ tensor X
  /-- The unit is neutral on the left. -/
  leftUnit (X : S) : ((Functor.const (D X)).obj (unit X)).prod' (𝟭 (D X)) ⋙ tensor X ≅ 𝟭 (D X)
  /-- Pullback commutes with tensor products. -/
  pullTensor {X Y : S} (f : X ⟶ Y) :
    tensor Y ⋙ pull f ≅ (pull f).prod (pull f) ⋙ tensor X
  /-- Pullback preserves the unit. -/
  pullUnit {X Y : S} (f : X ⟶ Y) : (pull f).obj (unit Y) ≅ unit X
  /-- The projection formula. -/
  projection {X Y : S} (f : X ⟶ Y) :
    (pull f).prod (𝟭 (D X)) ⋙ tensor X ⋙ push f ≅ (𝟭 (D Y)).prod (push f) ⋙ tensor Y
  /-- Base change along a morphism in `W`. -/
  baseChange {P X Z Z' : S} {a : P ⟶ X} {b : P ⟶ Z'} {f : X ⟶ Z} {g : Z' ⟶ Z}
    (h : IsPullback a b f g) (hg : W g) : push f ⋙ pull g ≅ pull a ⋙ push b

namespace KernelTheory

variable {W : MorphismProperty S} {D : S → Type u₂} [∀ X, Category.{v₂} (D X)]
  (T : KernelTheory W D) {A : Type u₃} [Category.{w} A]

/-- The tensor product of two families. -/
abbrev ten {X : S} (F G : A ⥤ D X) : A ⥤ D X :=
  F.prod' G ⋙ T.tensor X

/-- The constant family at the unit. -/
abbrev unitFamily (X : S) : A ⥤ D X :=
  (Functor.const A).obj (T.unit X)

/-- The tensor product respects isomorphisms of families. -/
def tenCongr {X : S} {F F' G G' : A ⥤ D X} (e : F ≅ F') (e' : G ≅ G') :
    T.ten F G ≅ T.ten F' G' :=
  NatIso.ofComponents (fun x => (T.tensor X).mapIso (Iso.prod (e.app x) (e'.app x)))
    (fun f => by
      dsimp
      simp only [← Functor.map_comp]
      congr 1
      ext <;> simp)

/-- Associativity for families. -/
def tenAssoc {X : S} (F G H : A ⥤ D X) : T.ten (T.ten F G) H ≅ T.ten F (T.ten G H) :=
  Functor.isoWhiskerLeft ((F.prod' G).prod' H) (T.assoc X)

/-- Commutativity for families. -/
def tenComm {X : S} (F G : A ⥤ D X) : T.ten F G ≅ T.ten G F :=
  Functor.isoWhiskerLeft (F.prod' G) (T.comm X)

/-- The unit is neutral on the left, for families. -/
def unitTen {X : S} (F : A ⥤ D X) : T.ten (T.unitFamily X) F ≅ F :=
  Functor.isoWhiskerLeft F (T.leftUnit X)

/-- The unit is neutral on the right, for families. -/
def tenUnit {X : S} (F : A ⥤ D X) : T.ten F (T.unitFamily X) ≅ F :=
  T.tenComm _ _ ≪≫ T.unitTen F

/-- Pullback of a constant unit. -/
def unitPull {X Y : S} (f : X ⟶ Y) : (T.unitFamily (A := A) Y) ⋙ T.pull f ≅ T.unitFamily X :=
  Functor.constComp _ _ _ ≪≫ (Functor.const A).mapIso (T.pullUnit f)

/-- Pullback commutes with the tensor product of families. -/
def tenPull {X Y : S} (f : X ⟶ Y) (F G : A ⥤ D Y) :
    T.ten F G ⋙ T.pull f ≅ T.ten (F ⋙ T.pull f) (G ⋙ T.pull f) :=
  Functor.isoWhiskerLeft (F.prod' G) (T.pullTensor f)

/-- The projection formula for families, the pulled back factor on the left. -/
def pushTen {X Y : S} (f : X ⟶ Y) (F : A ⥤ D Y) (G : A ⥤ D X) :
    T.ten (F ⋙ T.pull f) G ⋙ T.push f ≅ T.ten F (G ⋙ T.push f) :=
  Functor.isoWhiskerLeft (F.prod' G) (T.projection f)

/-- The projection formula for families, the pulled back factor on the right. -/
def tenPush {X Y : S} (f : X ⟶ Y) (F : A ⥤ D X) (G : A ⥤ D Y) :
    T.ten F (G ⋙ T.pull f) ⋙ T.push f ≅ T.ten (F ⋙ T.push f) G :=
  Functor.isoWhiskerRight (T.tenComm _ _) _ ≪≫ T.pushTen f G F ≪≫ T.tenComm _ _

/-- Two pullbacks compose along any factorisation. -/
def pullPull {X Y Z : S} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (w : f ≫ g = h) (F : A ⥤ D Z) :
    (F ⋙ T.pull g) ⋙ T.pull f ≅ F ⋙ T.pull h :=
  Functor.isoWhiskerLeft F (T.pullComp f g ≪≫ eqToIso (congrArg T.pull w))

/-- Two pushforwards compose along any factorisation. -/
def pushPush {X Y Z : S} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (w : f ≫ g = h) (F : A ⥤ D X) :
    (F ⋙ T.push f) ⋙ T.push g ≅ F ⋙ T.push h :=
  Functor.isoWhiskerLeft F (T.pushComp f g ≪≫ eqToIso (congrArg T.push w))

/-- Pullback along a morphism equal to an identity. -/
def pullSelf {X : S} {f : X ⟶ X} (w : f = 𝟙 X) (F : A ⥤ D X) : F ⋙ T.pull f ≅ F :=
  Functor.isoWhiskerLeft F (eqToIso (congrArg T.pull w) ≪≫ T.pullId X) ≪≫ F.rightUnitor

/-- Pushforward along a morphism equal to an identity. -/
def pushSelf {X : S} {f : X ⟶ X} (w : f = 𝟙 X) (F : A ⥤ D X) : F ⋙ T.push f ≅ F :=
  Functor.isoWhiskerLeft F (eqToIso (congrArg T.push w) ≪≫ T.pushId X) ≪≫ F.rightUnitor

/-- Base change for families. -/
def pushPull {P X Z Z' : S} {a : P ⟶ X} {b : P ⟶ Z'} {f : X ⟶ Z} {g : Z' ⟶ Z}
    (h : IsPullback a b f g) (hg : W g) (F : A ⥤ D X) :
    (F ⋙ T.push f) ⋙ T.pull g ≅ (F ⋙ T.pull a) ⋙ T.push b :=
  Functor.isoWhiskerLeft F (T.baseChange h hg)

end KernelTheory

end FourierMukai
