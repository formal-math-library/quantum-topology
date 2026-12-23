import Canon.CategoryTheory.Bicategory.Free.Quiver
import Canon.CategoryTheory.Bicategory.Monoidal.GrayMonoid

/-!
# Tricategories and Gray categories

The file gives the data of a tricategory, with the isomorphisms that relate the composites of its
associators and unitors and the equations between these, and Gray categories, whose composition is
strictly associative and unital.  For Gray categories it defines duals, linearity, and strict
functors with the conditions that such a functor is linear, an equivalence, or preserves duals.
-/

universe w v u u₀ w' v' u' u₀'

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory

set_option linter.checkUnivs false in
/-- The data of a tricategory up to the associator and the unitors: objects, a bicategory of
morphisms between any two of them, compositions and identities, and equivalences that say that
composition is associative and unital. -/
structure TricategoryData where
  /-- The objects. -/
  Obj : Type u₀
  /-- The 1-morphisms between two objects. -/
  Hom : Obj → Obj → Type u
  [bicategory : ∀ a b, Bicategory.{w, v} (Hom a b)]
  /-- The composition of 1-morphisms, in diagrammatic order, with its action on 2-morphisms and
  3-morphisms. -/
  comp (a b c : Obj) : Hom a b × Hom b c ⥤ᵖ Hom a c
  /-- The identity 1-morphism of an object. -/
  id (a : Obj) : Hom a a
  /-- The equivalence between the two ways to compose three 1-morphisms. -/
  associator (a b c d : Obj) : Bicategory.Equivalence
    (((comp a b c).prod (Pseudofunctor.id (Hom c d))).comp (comp a c d))
    ((Bicategory.Prod.reassoc (Hom a b) (Hom b c) (Hom c d)).toPseudofunctor.comp
      (((Pseudofunctor.id (Hom a b)).prod (comp b c d)).comp (comp a b d)))
  /-- The equivalence between composition with an identity on the left and doing nothing. -/
  leftUnitor (a b : Obj) : Bicategory.Equivalence
    ((Bicategory.Prod.sectR (id a) (Hom a b)).toPseudofunctor.comp (comp a a b))
    (Pseudofunctor.id (Hom a b))
  /-- The equivalence between composition with an identity on the right and doing nothing. -/
  rightUnitor (a b : Obj) : Bicategory.Equivalence
    ((Bicategory.Prod.sectL (Hom a b) (id b)).toPseudofunctor.comp (comp a b b))
    (Pseudofunctor.id (Hom a b))

attribute [instance] TricategoryData.bicategory

namespace TricategoryData

variable (T : TricategoryData.{w, v, u, u₀}) {a b c d e : T.Obj}
  {f f' f'' : T.Hom a b} {g g' g'' : T.Hom b c} {h h' : T.Hom c d} {k k' : T.Hom d e}

/-- The composite of two 1-morphisms, `f` first. -/
abbrev compObj (f : T.Hom a b) (g : T.Hom b c) : T.Hom a c := (T.comp a b c).obj (f, g)

/-- The composite of two 2-morphisms along an object. -/
abbrev compHom (x : f ⟶ f') (y : g ⟶ g') : T.compObj f g ⟶ T.compObj f' g' :=
  (T.comp a b c).map (x ×ₘ y)

/-- The composites of isomorphic 2-morphisms along an object are isomorphic. -/
def compHomIso {x x' : f ⟶ f'} {y y' : g ⟶ g'} (e₁ : x ≅ x') (e₂ : y ≅ y') :
    T.compHom x y ≅ T.compHom x' y' :=
  (T.comp a b c).map₂Iso (Iso.prod e₁ e₂)

/-- The composite of two identity 2-morphisms along an object is isomorphic to an identity. -/
def compIdIso (f : T.Hom a b) (g : T.Hom b c) : T.compHom (𝟙 f) (𝟙 g) ≅ 𝟙 (T.compObj f g) :=
  (T.comp a b c).mapId (f, g)

/-- The interchange of the composition of 2-morphisms along an object with their composition along
1-morphisms. -/
def compTensorator (x : f ⟶ f') (x' : f' ⟶ f'') (y : g ⟶ g') (y' : g' ⟶ g'') :
    T.compHom x y ≫ T.compHom x' y' ≅ T.compHom (x ≫ x') (y ≫ y') :=
  ((T.comp a b c).mapComp (x ×ₘ y) (x' ×ₘ y')).symm

/-- The composite along an object of two squares of 2-morphisms that commute up to isomorphism. -/
def compNat {p q p' q' : T.Hom a b} {r s r' s' : T.Hom b c} {u : p ⟶ p'} {u' : q ⟶ q'}
    {x : p ⟶ q} {x' : p' ⟶ q'} {v : r ⟶ r'} {v' : s ⟶ s'} {y : r ⟶ s} {y' : r' ⟶ s'}
    (σ : u ≫ x' ≅ x ≫ u') (τ : v ≫ y' ≅ y ≫ v') :
    T.compHom u v ≫ T.compHom x' y' ≅ T.compHom x y ≫ T.compHom u' v' :=
  T.compTensorator u x' v y' ≪≫ T.compHomIso σ τ ≪≫ (T.compTensorator x u' y v').symm

/-- The composite along an object of two isomorphisms, each from a composite of three 2-morphisms to
a composite of two. -/
def compIso3 {p₀ p₁ p₂ p₃ p₁' : T.Hom a b} {q₀ q₁ q₂ q₃ q₁' : T.Hom b c} {x₁ : p₀ ⟶ p₁}
    {x₂ : p₁ ⟶ p₂} {x₃ : p₂ ⟶ p₃} {y₁ : p₀ ⟶ p₁'} {y₂ : p₁' ⟶ p₃} {z₁ : q₀ ⟶ q₁} {z₂ : q₁ ⟶ q₂}
    {z₃ : q₂ ⟶ q₃} {w₁ : q₀ ⟶ q₁'} {w₂ : q₁' ⟶ q₃} (π₁ : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂)
    (π₂ : z₁ ≫ z₂ ≫ z₃ ≅ w₁ ≫ w₂) :
    T.compHom x₁ z₁ ≫ T.compHom x₂ z₂ ≫ T.compHom x₃ z₃ ≅ T.compHom y₁ w₁ ≫ T.compHom y₂ w₂ :=
  whiskerLeftIso _ (T.compTensorator x₂ x₃ z₂ z₃) ≪≫ T.compTensorator x₁ _ z₁ _ ≪≫
    T.compHomIso π₁ π₂ ≪≫ (T.compTensorator y₁ y₂ w₁ w₂).symm

/-- The associator at three 1-morphisms. -/
def assocApp (f : T.Hom a b) (g : T.Hom b c) (h : T.Hom c d) :
    T.compObj (T.compObj f g) h ⟶ T.compObj f (T.compObj g h) :=
  (T.associator a b c d).hom.app ((f, g), h)

/-- The isomorphism that makes the associator natural in three 2-morphisms. -/
def assocNat (x : f ⟶ f') (y : g ⟶ g') (z : h ⟶ h') :
    T.compHom (T.compHom x y) z ≫ T.assocApp f' g' h' ≅
      T.assocApp f g h ≫ T.compHom x (T.compHom y z) :=
  (T.associator a b c d).hom.naturality ((x ×ₘ y) ×ₘ z)

/-- The naturality isomorphism of the side of the pentagon that consists of three associators. -/
def pentagonSourceNat (x : f ⟶ f') (y : g ⟶ g') (z : h ⟶ h') (w : k ⟶ k') :=
  pasteNat (T.compNat (T.assocNat x y z) (idNat w))
    (pasteNat (T.assocNat x (T.compHom y z) w) (T.compNat (idNat x) (T.assocNat y z w)))

/-- The naturality isomorphism of the side of the pentagon that consists of two associators. -/
def pentagonTargetNat (x : f ⟶ f') (y : g ⟶ g') (z : h ⟶ h') (w : k ⟶ k') :=
  pasteNat (T.assocNat (T.compHom x y) z w) (T.assocNat x y (T.compHom z w))

/-- The left unitor at a 1-morphism. -/
def lApp (f : T.Hom a b) : T.compObj (T.id a) f ⟶ f := (T.leftUnitor a b).hom.app f

/-- The right unitor at a 1-morphism. -/
def rApp (f : T.Hom a b) : T.compObj f (T.id b) ⟶ f := (T.rightUnitor a b).hom.app f

/-- The isomorphism that makes the left unitor natural in a 2-morphism. -/
def lNat (x : f ⟶ f') : T.compHom (𝟙 (T.id a)) x ≫ T.lApp f' ≅ T.lApp f ≫ x :=
  (T.leftUnitor a b).hom.naturality x

/-- The isomorphism that makes the right unitor natural in a 2-morphism. -/
def rNat (x : f ⟶ f') : T.compHom x (𝟙 (T.id b)) ≫ T.rApp f' ≅ T.rApp f ≫ x :=
  (T.rightUnitor a b).hom.naturality x

end TricategoryData

open TricategoryData in
/-- A pentagonator: an isomorphism between the two sides of the pentagon of associators at four
1-morphisms, natural in all four. -/
structure TricategoryData.Pentagonator (T : TricategoryData.{w, v, u, u₀}) where
  /-- The isomorphism at four 1-morphisms, from the side with three associators to the side with
  two. -/
  app {a b c d e : T.Obj} (A : T.Hom a b) (B : T.Hom b c) (C : T.Hom c d) (D : T.Hom d e) :
      T.compHom (T.assocApp A B C) (𝟙 D) ≫ T.assocApp A (T.compObj B C) D ≫
      T.compHom (𝟙 A) (T.assocApp B C D) ≅
    T.assocApp (T.compObj A B) C D ≫ T.assocApp A B (T.compObj C D)
  naturality {a b c d e : T.Obj} {A A' : T.Hom a b} {B B' : T.Hom b c} {C C' : T.Hom c d}
      {D D' : T.Hom d e} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') (k : D ⟶ D') :
    T.compHom (T.compHom (T.compHom f g) h) k ◁ (app A' B' C' D').hom ≫
        (T.pentagonTargetNat f g h k).hom =
      (T.pentagonSourceNat f g h k).hom ≫
        (app A B C D).hom ▷ T.compHom f (T.compHom g (T.compHom h k))

open TricategoryData in
/-- The equation on five 1-morphisms: the two ways to go round the associahedron with the
pentagonator agree. -/
def TricategoryData.Pentagonator.Associahedron {T : TricategoryData.{w, v, u, u₀}}
    (π : T.Pentagonator) : Prop :=
  ∀ {a b c d e o : T.Obj} (A : T.Hom a b) (B : T.Hom b c) (C : T.Hom c d) (D : T.Hom d e)
    (E : T.Hom e o),
    (T.compIso3 (π.app A B C D) (whiskerLeftIso (𝟙 E) (λ_ (𝟙 E)))).hom ▷
        (T.assocApp A (T.compObj B (T.compObj C D)) E ≫
          T.compHom (𝟙 A) (T.assocApp B (T.compObj C D) E) ≫
          T.compHom (𝟙 A) (T.compHom (𝟙 B) (T.assocApp C D E))) ⊗≫
      T.compHom (T.assocApp (T.compObj A B) C D) (𝟙 E) ◁
        (π.app A B (T.compObj C D) E).hom ▷
        T.compHom (𝟙 A) (T.compHom (𝟙 B) (T.assocApp C D E)) ⊗≫
      T.compHom (T.assocApp (T.compObj A B) C D) (𝟙 E) ◁
        T.assocApp (T.compObj A B) (T.compObj C D) E ◁
        ((T.assocNat (𝟙 A) (𝟙 B) (T.assocApp C D E)).inv ≫
          (T.compHomIso (T.compIdIso A B) (Iso.refl (T.assocApp C D E))).hom ▷
            T.assocApp A B (T.compObj C (T.compObj D E))) ⊗≫
      (π.app (T.compObj A B) C D E).hom ▷ T.assocApp A B (T.compObj C (T.compObj D E)) =
    𝟙 _ ⊗≫
      (T.compHom (T.compHom (T.assocApp A B C) (𝟙 D)) (𝟙 E) ≫
          T.compHom (T.assocApp A (T.compObj B C) D) (𝟙 E)) ◁
        (T.assocNat (𝟙 A) (T.assocApp B C D) (𝟙 E)).hom ▷
        (T.compHom (𝟙 A) (T.assocApp B (T.compObj C D) E) ≫
          T.compHom (𝟙 A) (T.compHom (𝟙 B) (T.assocApp C D E))) ⊗≫
      (T.compHom (T.compHom (T.assocApp A B C) (𝟙 D)) (𝟙 E) ≫
          T.compHom (T.assocApp A (T.compObj B C) D) (𝟙 E) ≫
          T.assocApp A (T.compObj (T.compObj B C) D) E) ◁
        (T.compIso3 (whiskerLeftIso (𝟙 A) (λ_ (𝟙 A))) (π.app B C D E)).hom ⊗≫
      T.compHom (T.compHom (T.assocApp A B C) (𝟙 D)) (𝟙 E) ◁
        (π.app A (T.compObj B C) D E).hom ▷
        T.compHom (𝟙 A) (T.assocApp B C (T.compObj D E)) ⊗≫
      ((T.assocNat (T.assocApp A B C) (𝟙 D) (𝟙 E)).hom ≫
          T.assocApp (T.compObj (T.compObj A B) C) D E ◁
            (T.compHomIso (Iso.refl (T.assocApp A B C)) (T.compIdIso D E)).hom) ▷
        (T.assocApp A (T.compObj B C) (T.compObj D E) ≫
          T.compHom (𝟙 A) (T.assocApp B C (T.compObj D E))) ⊗≫
      T.assocApp (T.compObj (T.compObj A B) C) D E ◁ (π.app A B C (T.compObj D E)).hom ⊗≫
    𝟙 _

open TricategoryData in
/-- The isomorphisms that relate the associator at an identity and two further 1-morphisms to the
unitors, for each place of the identity, natural in these two. -/
structure TricategoryData.TwoUnitors (T : TricategoryData.{w, v, u, u₀}) where
  /-- The isomorphism for the identity in the first place. -/
  leftApp {a b c : T.Obj} (A : T.Hom a b) (B : T.Hom b c) :
    T.assocApp (T.id _) A B ≫ T.lApp (T.compObj A B) ≅ T.compHom (T.lApp A) (𝟙 B)
  left_naturality {a b c : T.Obj} {A A' : T.Hom a b} {B B' : T.Hom b c}
      (f : A ⟶ A') (g : B ⟶ B') :
    T.compHom (T.compHom (𝟙 (T.id _)) f) g ◁ (leftApp A' B').hom ≫
        (T.compNat (T.lNat f) (idNat g)).hom =
      (pasteNat (T.assocNat (𝟙 (T.id _)) f g) (T.lNat (T.compHom f g))).hom ≫
        (leftApp A B).hom ▷ T.compHom f g
  /-- The isomorphism for the identity in the second place. -/
  middleApp {a b c : T.Obj} (A : T.Hom a b) (B : T.Hom b c) :
    T.assocApp A (T.id _) B ≫ T.compHom (𝟙 A) (T.lApp B) ≅ T.compHom (T.rApp A) (𝟙 B)
  middle_naturality {a b c : T.Obj} {A A' : T.Hom a b} {B B' : T.Hom b c}
      (f : A ⟶ A') (g : B ⟶ B') :
    T.compHom (T.compHom f (𝟙 (T.id _))) g ◁ (middleApp A' B').hom ≫
        (T.compNat (T.rNat f) (idNat g)).hom =
      (pasteNat (T.assocNat f (𝟙 (T.id _)) g) (T.compNat (idNat f) (T.lNat g))).hom ≫
        (middleApp A B).hom ▷ T.compHom f g
  /-- The isomorphism for the identity in the third place. -/
  rightApp {a b c : T.Obj} (A : T.Hom a b) (B : T.Hom b c) :
    T.assocApp A B (T.id _) ≫ T.compHom (𝟙 A) (T.rApp B) ≅ T.rApp (T.compObj A B)
  right_naturality {a b c : T.Obj} {A A' : T.Hom a b} {B B' : T.Hom b c}
      (f : A ⟶ A') (g : B ⟶ B') :
    T.compHom (T.compHom f g) (𝟙 (T.id _)) ◁ (rightApp A' B').hom ≫
        (T.rNat (T.compHom f g)).hom =
      (pasteNat (T.assocNat f g (𝟙 (T.id _))) (T.compNat (idNat f) (T.rNat g))).hom ≫
        (rightApp A B).hom ▷ T.compHom f g

open TricategoryData in
/-- The equation between the pentagonator and the unit isomorphisms for four 1-morphisms of which
the second is an identity. -/
def TricategoryData.TwoUnitors.UnitPrism₂ {T : TricategoryData.{w, v, u, u₀}}
    (ν : T.TwoUnitors) (π : T.Pentagonator) : Prop :=
  ∀ {a b c d : T.Obj} (A : T.Hom a b) (C : T.Hom b c) (D : T.Hom c d),
    (T.compHom (T.assocApp A (T.id _) C) (𝟙 D) ≫ T.assocApp A (T.compObj (T.id _) C) D) ◁
        (T.compTensorator (𝟙 A) (𝟙 A) (T.assocApp (T.id _) C D) (T.lApp (T.compObj C D)) ≪≫
          T.compHomIso (λ_ (𝟙 A)) (ν.leftApp C D)).inv ⊗≫
      (π.app A (T.id _) C D).hom ▷ T.compHom (𝟙 A) (T.lApp (T.compObj C D)) ⊗≫
      T.assocApp (T.compObj A (T.id _)) C D ◁ (ν.middleApp A (T.compObj C D)).hom =
    𝟙 _ ⊗≫ T.compHom (T.assocApp A (T.id _) C) (𝟙 D) ◁ (T.assocNat (𝟙 A) (T.lApp C) (𝟙 D)).inv ⊗≫
      (T.compTensorator (T.assocApp A (T.id _) C) (T.compHom (𝟙 A) (T.lApp C)) (𝟙 D) (𝟙 D) ≪≫
          T.compHomIso (ν.middleApp A C) (λ_ (𝟙 D))).hom ▷ T.assocApp A C D ⊗≫
      (T.assocNat (T.rApp A) (𝟙 C) (𝟙 D)).hom ⊗≫
      T.assocApp (T.compObj A (T.id _)) C D ◁
        (T.compHomIso (Iso.refl (T.rApp A)) (T.compIdIso C D)).hom ⊗≫ 𝟙 _

open TricategoryData in
/-- The equation between the pentagonator and the unit isomorphisms for four 1-morphisms of which
the third is an identity. -/
def TricategoryData.TwoUnitors.UnitPrism₃ {T : TricategoryData.{w, v, u, u₀}}
    (ν : T.TwoUnitors) (π : T.Pentagonator) : Prop :=
  ∀ {a b c d : T.Obj} (A : T.Hom a b) (A' : T.Hom b c) (D : T.Hom c d),
    (T.compHom (T.assocApp A A' (T.id _)) (𝟙 D) ≫ T.assocApp A (T.compObj A' (T.id _)) D) ◁
        (T.compTensorator (𝟙 A) (𝟙 A) (T.assocApp A' (T.id _) D)
            (T.compHom (𝟙 A') (T.lApp D)) ≪≫
          T.compHomIso (λ_ (𝟙 A)) (ν.middleApp A' D)).inv ⊗≫
      (π.app A A' (T.id _) D).hom ▷ T.compHom (𝟙 A) (T.compHom (𝟙 A') (T.lApp D)) =
    𝟙 _ ⊗≫ T.compHom (T.assocApp A A' (T.id _)) (𝟙 D) ◁ (T.assocNat (𝟙 A) (T.rApp A') (𝟙 D)).inv ⊗≫
      (T.compTensorator (T.assocApp A A' (T.id _)) (T.compHom (𝟙 A) (T.rApp A')) (𝟙 D) (𝟙 D) ≪≫
          T.compHomIso (ν.rightApp A A') (λ_ (𝟙 D))).hom ▷ T.assocApp A A' D ⊗≫
      (ν.middleApp (T.compObj A A') D).inv ▷ T.assocApp A A' D ⊗≫
      T.assocApp (T.compObj A A') (T.id _) D ◁
        ((T.compHomIso (T.compIdIso A A').symm (Iso.refl (T.lApp D))).hom ▷ T.assocApp A A' D ≫
          (T.assocNat (𝟙 A) (𝟙 A') (T.lApp D)).hom) ⊗≫ 𝟙 _

set_option linter.checkUnivs false in
/-- A *Gray category*: objects, a strict 2-category of 1-, 2- and 3-morphisms between any two of
them, an identity 1-morphism at each object, and compositions `comp a b c`, cubical homomorphisms
`(f, g) ↦` "`f`, then `g`" on pairs, which are strictly associative and unital.  A cubical
homomorphism amounts to strict 2-functors in each variable together with the invertible cells
comparing the two orders, the tensorators of `GrayCategory.tensorator`: their laws are consequences
of those of a homomorphism.  The source gives these 2-functors and the tensorators, with their laws,
in place of the compositions (`DefectTQFT.GrayData`); the two definitions agree:
`CategoryTheory.GrayCategory.bijective_grayCategory`.

See more: standard textbooks
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.20
Convention: composition is written in diagrammatic order, so the source's product of a pair is `comp` of the reversed pair; whiskering functors and tensorator are packed in one cubical homomorphism. -/
structure GrayCategory where
  /-- The objects. -/
  Obj : Type u₀
  /-- The 1-morphisms between two objects. -/
  Hom : Obj → Obj → Type u
  [bicategory : ∀ a b, Bicategory.{w, v} (Hom a b)]
  [strict : ∀ a b, Bicategory.Strict (Hom a b)]
  /-- The identity 1-morphism of an object. -/
  id (a : Obj) : Hom a a
  /-- The composition of 1-morphisms, in diagrammatic order, with its action on 2-morphisms and
  3-morphisms. -/
  comp (a b c : Obj) : Hom a b × Hom b c ⥤ᵖ Hom a c
  comp_isCubical (a b c : Obj) : (comp a b c).IsCubical
  id_comp (a b : Obj) : (Bicategory.Prod.sectR (id a) (Hom a b)).toPseudofunctor.comp
    (comp a a b) = Pseudofunctor.id (Hom a b)
  comp_id (a b : Obj) : (Bicategory.Prod.sectL (Hom a b) (id b)).toPseudofunctor.comp
    (comp a b b) = Pseudofunctor.id (Hom a b)
  assoc (a b c d : Obj) : ((comp a b c).prod (Pseudofunctor.id (Hom c d))).comp (comp a c d) =
    (Bicategory.Prod.reassoc (Hom a b) (Hom b c) (Hom c d)).toPseudofunctor.comp
      (((Pseudofunctor.id (Hom a b)).prod (comp b c d)).comp (comp a b d))

attribute [instance] GrayCategory.bicategory GrayCategory.strict

namespace GrayCategory

variable (G : GrayCategory.{w, v, u, u₀}) {a b c : G.Obj} {f f' : G.Hom a b} {g g' : G.Hom b c}

/-- The composite of two 2-morphisms along an object: first `Y` beside the source of `X`, then `X`
beside the target of `Y`. -/
def grayProduct (Y : f ⟶ f') (X : g ⟶ g') :
    (G.comp a b c).obj (f, g) ⟶ (G.comp a b c).obj (f', g') :=
  (G.comp a b c).map (Y ×ₘ 𝟙 g) ≫ (G.comp a b c).map (𝟙 f' ×ₘ X)

/-- The composite of two 3-morphisms along an object, in the same order as `grayProduct`. -/
def grayProduct₂ {Y Y' : f ⟶ f'} {X X' : g ⟶ g'} (ψ : Y ⟶ Y') (φ : X ⟶ X') :
    (G.comp a b c).map (Y ×ₘ 𝟙 g) ≫ (G.comp a b c).map (𝟙 f' ×ₘ X) ⟶
      (G.comp a b c).map (Y' ×ₘ 𝟙 g) ≫ (G.comp a b c).map (𝟙 f' ×ₘ X') :=
  (G.comp a b c).map₂ (ψ ×ₘ 𝟙 (𝟙 g)) ▷ (G.comp a b c).map (𝟙 f' ×ₘ X) ≫
    (G.comp a b c).map (Y' ×ₘ 𝟙 g) ◁ (G.comp a b c).map₂ (𝟙 (𝟙 f') ×ₘ φ)

/-- The tensorator: the isomorphism between the two orders in which two 2-morphisms can be composed
along an object, from `Y` first to `X` first. -/
def tensorator (Y : f ⟶ f') (X : g ⟶ g') :
    (G.comp a b c).map (Y ×ₘ 𝟙 g) ≫ (G.comp a b c).map (𝟙 f' ×ₘ X) ≅
      (G.comp a b c).map (𝟙 f ×ₘ X) ≫ (G.comp a b c).map (Y ×ₘ 𝟙 g') :=
  ((G.comp a b c).mapComp (Y ×ₘ 𝟙 g) (𝟙 f' ×ₘ X)).symm ≪≫
    eqToIso (congrArg (fun p => (G.comp a b c).map p)
      (show (Y ≫ 𝟙 f') ×ₘ (𝟙 g ≫ X) = (𝟙 f ≫ Y) ×ₘ (X ≫ 𝟙 g') by
        simp only [Strict.comp_id, Strict.id_comp])) ≪≫
    (G.comp a b c).mapComp (𝟙 f ×ₘ X) (Y ×ₘ 𝟙 g')

/-- The 1-morphism `f` has an inverse up to equivalence: its composites with some `g` back are
equivalent to the identities. -/
def IsBiequivalence (f : G.Hom a b) : Prop :=
  ∃ g : G.Hom b a, Bicategory.Equivalent (G.Hom a a) ((G.comp a b a).obj (f, g)) (G.id a) ∧
    Bicategory.Equivalent (G.Hom b b) ((G.comp b a b).obj (g, f)) (G.id b)

/-- Some 1-morphism from `a` to `b` has an inverse up to equivalence. -/
def Biequivalent (a b : G.Obj) : Prop := ∃ f : G.Hom a b, G.IsBiequivalence f

/-- A Gray category whose 3-morphisms form modules over `k` is linear: composing a 3-morphism with a
2-morphism or with a 1-morphism, on either side, is linear. -/
structure IsLinear (k : Type*) [Field k] [∀ a b (f g : G.Hom a b), Preadditive (f ⟶ g)]
    [∀ a b (f g : G.Hom a b), Linear k (f ⟶ g)] : Prop where
  whiskerLeft {a b : G.Obj} {f g h : G.Hom a b} (X : f ⟶ g) (Y Y' : g ⟶ h) :
    IsLinearMap k (fun φ : Y ⟶ Y' => X ◁ φ)
  whiskerRight {a b : G.Obj} {f g h : G.Hom a b} (X X' : f ⟶ g) (Y : g ⟶ h) :
    IsLinearMap k (fun φ : X ⟶ X' => φ ▷ Y)
  compLeft {a b : G.Obj} (c : G.Obj) (f : G.Hom a b) :
    ((Bicategory.Prod.sectR f (G.Hom b c)).toPseudofunctor.comp (G.comp a b c)).LocallyLinear k
  compRight (a : G.Obj) {b c : G.Obj} (g : G.Hom b c) :
    ((Bicategory.Prod.sectL (G.Hom a b) g).toPseudofunctor.comp (G.comp a b c)).LocallyLinear k

end GrayCategory

namespace GrayCategory

variable (G : GrayCategory.{w, v, u, u₀})

local macro "gray_obj_eq " G:term : tactic => `(tactic| (
  have hA : ∀ {a b c d : ($G).Obj} (x : ($G).Hom a b) (y : ($G).Hom b c) (z : ($G).Hom c d),
      (($G).comp a c d).obj ((($G).comp a b c).obj (x, y), z) =
        (($G).comp a b d).obj (x, (($G).comp b c d).obj (y, z)) := fun x y z =>
    congrArg (fun F : _ ⥤ᵖ _ => F.obj ((x, y), z)) (($G).assoc _ _ _ _)
  have hL : ∀ {a b : ($G).Obj} (x : ($G).Hom a b), (($G).comp a a b).obj (($G).id a, x) = x :=
    fun x => congrArg (fun F : _ ⥤ᵖ _ => F.obj x) (($G).id_comp _ _)
  have hR : ∀ {a b : ($G).Obj} (x : ($G).Hom a b), (($G).comp a b b).obj (x, ($G).id b) = x :=
    fun x => congrArg (fun F : _ ⥤ᵖ _ => F.obj x) (($G).comp_id _ _)
  simp only [hA, hL, hR]))

/-- The evaluation of `f`, from `f` followed by `sharp f` to the identity: the dual of the fold of
`sharp f`. -/
def ev (P : ∀ a b, StrictPivotal (G.Hom a b)) (sharp : ∀ {a b : G.Obj}, G.Hom a b → G.Hom b a)
    (fold : ∀ {a b : G.Obj} (f : G.Hom a b), G.id b ⟶ (G.comp b a b).obj (sharp f, f))
    (sharp_sharp : ∀ {a b : G.Obj} (f : G.Hom a b), sharp (sharp f) = f) {a b : G.Obj}
    (f : G.Hom a b) : (G.comp a b a).obj (f, sharp f) ⟶ G.id a :=
  eqToHom (by rw [sharp_sharp f]) ≫ (P a a).dual (fold (sharp f))

/-- The Zorro composite of `f`: the fold of `f` after `f`, then the evaluation of `f` before `f`. -/
def zorro (P : ∀ a b, StrictPivotal (G.Hom a b)) (sharp : ∀ {a b : G.Obj}, G.Hom a b → G.Hom b a)
    (fold : ∀ {a b : G.Obj} (f : G.Hom a b), G.id b ⟶ (G.comp b a b).obj (sharp f, f))
    (sharp_sharp : ∀ {a b : G.Obj} (f : G.Hom a b), sharp (sharp f) = f) {a b : G.Obj}
    (f : G.Hom a b) : (G.comp a b b).obj (f, G.id b) ⟶ (G.comp a a b).obj (G.id a, f) :=
  (G.comp a b b).map (𝟙 f ×ₘ fold f) ≫
    eqToHom (congrArg (fun F : (G.Hom a b × G.Hom b a) × G.Hom a b ⥤ᵖ G.Hom a b =>
      F.obj ((f, sharp f), f)) (G.assoc a b a b)).symm ≫
    (G.comp a a b).map (G.ev P sharp fold sharp_sharp f ×ₘ 𝟙 f)

/-- *Duals* on a Gray category: each hom-2-category is strictly pivotal and composition with a
1-morphism on either side is a strictly pivotal 2-functor; each 1-morphism `f : a ⟶ b` has a
`#`-dual `sharp f : b ⟶ a`, a fold from `id b` to `sharp f` followed by `f`, and a triangulator,
an invertible 3-morphism from its Zorro composite to the identity, with the conditions that `#` is
an involution, is compatible with identities and composition together with folds and triangulators,
and that a fold is not changed by twisting it with itself. A three-dimensional defect theory gives a
Gray category with duals: `FurtherNotions.TheoryGray.exists_duals`.

See more: standard textbooks
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.26
Convention: a 2-functor is strictly pivotal when `F(X†) = F(X)†` on 1-morphisms, all that Def. 3.6 (ii) asks; composition is in diagrammatic order; equations between cells whose ends agree only by the strict laws of the Gray category are taken up to these equalities. -/
structure Duals where
  /-- The duals of the 2-morphisms. -/
  pivotal (a b : G.Obj) : StrictPivotal (G.Hom a b)
  compLeft_pivotal {a b : G.Obj} (c : G.Obj) (f : G.Hom a b) :
    ((Bicategory.Prod.sectR f (G.Hom b c)).toPseudofunctor.comp (G.comp a b c)).IsStrictPivotal
      (pivotal b c) (pivotal a c)
  compRight_pivotal (a : G.Obj) {b c : G.Obj} (g : G.Hom b c) :
    ((Bicategory.Prod.sectL (G.Hom a b) g).toPseudofunctor.comp (G.comp a b c)).IsStrictPivotal
      (pivotal a b) (pivotal a c)
  /-- The dual of a 1-morphism. -/
  sharp {a b : G.Obj} : G.Hom a b → G.Hom b a
  /-- The fold of a 1-morphism. -/
  fold {a b : G.Obj} (f : G.Hom a b) : G.id b ⟶ (G.comp b a b).obj (sharp f, f)
  sharp_sharp {a b : G.Obj} (f : G.Hom a b) : sharp (sharp f) = f
  /-- The triangulator of a 1-morphism. -/
  triangulator {a b : G.Obj} (f : G.Hom a b) : G.zorro pivotal sharp fold sharp_sharp f ≅
    eqToHom ((congrArg (fun F : G.Hom a b ⥤ᵖ G.Hom a b => F.obj f) (G.comp_id a b)).trans
      (congrArg (fun F : G.Hom a b ⥤ᵖ G.Hom a b => F.obj f) (G.id_comp a b)).symm)
  sharp_id (a : G.Obj) : sharp (G.id a) = G.id a
  fold_id (a : G.Obj) : HEq (fold (G.id a)) (𝟙 (G.id a))
  triangulator_id (a : G.Obj) : HEq (triangulator (G.id a)).hom (𝟙 (𝟙 (G.id a)))
  sharp_comp {a b c : G.Obj} (f : G.Hom a b) (g : G.Hom b c) :
    sharp ((G.comp a b c).obj (f, g)) = (G.comp c b a).obj (sharp g, sharp f)
  fold_comp {a b c : G.Obj} (f : G.Hom a b) (g : G.Hom b c) : HEq (fold ((G.comp a b c).obj (f, g)))
    (fold g ≫ eqToHom (congrArg (fun x => (G.comp c b c).obj (sharp g, x))
        (congrArg (fun F : G.Hom b c ⥤ᵖ G.Hom b c => F.obj g) (G.id_comp b c)).symm) ≫
      (G.comp c b c).map (𝟙 (sharp g) ×ₘ (G.comp b b c).map (fold f ×ₘ 𝟙 g)))
  triangulator_comp {a b c : G.Obj} (f : G.Hom a b) (g : G.Hom b c) : ∃ h : _ = _,
    HEq (triangulator ((G.comp a b c).obj (f, g))).hom
      ((((eqToHom (by gray_obj_eq G) : (G.comp a c c).obj ((G.comp a b c).obj (f, g), G.id c) ⟶
            (G.comp a b c).obj (f, (G.comp b c c).obj (g, G.id c))) ≫
          (G.comp a b c).map (𝟙 f ×ₘ (G.comp b c c).map (𝟙 g ×ₘ fold g)) ≫
          (eqToHom (by gray_obj_eq G) :
            (G.comp a b c).obj (f, (G.comp b c c).obj (g, (G.comp c b c).obj (sharp g, g))) ⟶
              (G.comp a b c).obj ((G.comp a b b).obj (f, (G.comp b c b).obj (g, sharp g)),
                (G.comp b b c).obj (G.id b, g)))) ◁
        (G.tensorator ((G.comp a b b).map (𝟙 f ×ₘ G.ev pivotal sharp fold sharp_sharp g))
          ((G.comp b b c).map (fold f ×ₘ 𝟙 g))).inv) ▷
        ((eqToHom (by gray_obj_eq G) :
            (G.comp a b c).obj ((G.comp a b b).obj (f, G.id b),
              (G.comp b b c).obj ((G.comp b a b).obj (sharp f, f), g)) ⟶
            (G.comp a a c).obj ((G.comp a b a).obj (f, sharp f), (G.comp a b c).obj (f, g))) ≫
          (G.comp a a c).map
            (G.ev pivotal sharp fold sharp_sharp f ×ₘ 𝟙 ((G.comp a b c).obj (f, g)))) ≫
      eqToHom h ≫
      (eqToHom (by gray_obj_eq G) : (G.comp a c c).obj ((G.comp a b c).obj (f, g), G.id c) ⟶
          (G.comp a b c).obj (f, (G.comp b c c).obj (g, G.id c))) ◁
        ((G.comp a b c).map₂ (𝟙 (𝟙 f) ×ₘ (triangulator g).hom) ▷
          ((eqToHom (by gray_obj_eq G) : (G.comp a b c).obj (f, (G.comp b b c).obj (G.id b, g)) ⟶
              (G.comp a b c).obj ((G.comp a b b).obj (f, G.id b), g)) ≫
            (G.comp a b c).map (G.zorro pivotal sharp fold sharp_sharp f ×ₘ 𝟙 g) ≫
            (eqToHom (by gray_obj_eq G) : (G.comp a b c).obj ((G.comp a a b).obj (G.id a, f), g) ⟶
              (G.comp a a c).obj (G.id a, (G.comp a b c).obj (f, g))))) ≫
      _ ◁ _ ◁ _ ◁ ((G.comp a b c).map₂ ((triangulator f).hom ×ₘ 𝟙 (𝟙 g)) ▷ _))
  untwist {a b : G.Obj} (f : G.Hom a b) : ∃ (h₁ : _ = _) (h₂ : _ = _),
    HEq (𝟙 (fold f))
      (fold f ◁
          (eqToHom (by gray_obj_eq G) : (G.comp b a b).obj (sharp f, f) ⟶
            (G.comp b a b).obj (sharp f, (G.comp a b b).obj (f, G.id b))) ◁
          ((G.comp b a b).map₂ (𝟙 (𝟙 (sharp f)) ×ₘ (triangulator f).inv) ▷
            (eqToHom (by gray_obj_eq G) :
              (G.comp b a b).obj (sharp f, (G.comp a a b).obj (G.id a, f)) ⟶
                (G.comp b a b).obj (sharp f, f))) ≫
        eqToHom h₁ ≫
        (eqToHom (by gray_obj_eq G) : G.id b ⟶ (G.comp b b b).obj (G.id b, G.id b)) ◁
          ((G.tensorator (fold f) (fold f)).hom ▷
            ((eqToHom (by gray_obj_eq G) :
                (G.comp b b b).obj ((G.comp b a b).obj (sharp f, f),
                    (G.comp b a b).obj (sharp f, f)) ⟶
                  (G.comp b a b).obj (sharp f,
                    (G.comp a a b).obj ((G.comp a b a).obj (f, sharp f), f))) ≫
              (G.comp b a b).map
                (𝟙 (sharp f) ×ₘ (G.comp a a b).map (G.ev pivotal sharp fold sharp_sharp f ×ₘ 𝟙 f)) ≫
              (eqToHom (by gray_obj_eq G) :
                (G.comp b a b).obj (sharp f, (G.comp a a b).obj (G.id a, f)) ⟶
                  (G.comp b a b).obj (sharp f, f)))) ≫
        eqToHom h₂ ≫
        fold f ◁
          (eqToHom (by gray_obj_eq G) : (G.comp b a b).obj (sharp f, f) ⟶
            (G.comp b a b).obj ((G.comp b b a).obj (G.id b, sharp f), f)) ◁
          ((G.comp b a b).map₂ ((pivotal b a).mate (triangulator (sharp f)).inv ×ₘ 𝟙 (𝟙 f)) ▷
            (eqToHom (by gray_obj_eq G) :
              (G.comp b a b).obj ((G.comp b a a).obj (sharp f, G.id a), f) ⟶
                (G.comp b a b).obj (sharp f, f))))

end GrayCategory

/-- A strict functor of Gray categories: a map of objects and strict 2-functors between the
2-categories of morphisms that carry identities to identities and compositions to compositions. -/
structure GrayCategory.StrictFunctor (G : GrayCategory.{w, v, u, u₀})
    (G' : GrayCategory.{w', v', u', u₀'}) where
  /-- The map of objects. -/
  obj : G.Obj → G'.Obj
  /-- The strict 2-functor between the 2-categories of morphisms. -/
  mapHom (a b : G.Obj) : StrictPseudofunctor (G.Hom a b) (G'.Hom (obj a) (obj b))
  map_id (a : G.Obj) : (mapHom a a).obj (G.id a) = G'.id (obj a)
  map_comp (a b c : G.Obj) : (G.comp a b c).comp (mapHom a c).toPseudofunctor =
    ((mapHom a b).toPseudofunctor.prod (mapHom b c).toPseudofunctor).comp
      (G'.comp (obj a) (obj b) (obj c))

namespace GrayCategory.StrictFunctor

variable {G : GrayCategory.{w, v, u, u₀}} {G' : GrayCategory.{w', v', u', u₀'}}
  (F : StrictFunctor G G')

/-- The functor is linear on 3-morphisms. -/
def IsLinear (k : Type*) [Field k] [∀ a b (f g : G.Hom a b), Preadditive (f ⟶ g)]
    [∀ a b (f g : G.Hom a b), Linear k (f ⟶ g)] [∀ a b (f g : G'.Hom a b), Preadditive (f ⟶ g)]
    [∀ a b (f g : G'.Hom a b), Linear k (f ⟶ g)] : Prop :=
  ∀ a b, (F.mapHom a b).toPseudofunctor.LocallyLinear k

/-- The functor is an equivalence: it is an equivalence on the categories of 2-morphisms and
3-morphisms, every 1-morphism between images is equivalent to an image, and every object of the
target is biequivalent to an image. -/
structure IsEquivalence : Prop where
  biessSurj (a b : G.Obj) (x : G'.Hom (F.obj a) (F.obj b)) :
    ∃ y, Bicategory.Equivalent _ ((F.mapHom a b).obj y) x
  mapFunctor_isEquivalence (a b : G.Obj) (x y : G.Hom a b) :
    ((F.mapHom a b).toPseudofunctor.mapFunctor x y).IsEquivalence
  triessSurj (a' : G'.Obj) : ∃ a, G'.Biequivalent (F.obj a) a'

/-- The strict functor `F` *preserves duals*: it carries the dual of a 2-morphism to the dual of its
image together with the evaluation and the coevaluation that make it a dual, and the `#`-dual, the
fold and the triangulator of a 1-morphism to those of its image. -/
structure PreservesDuals (D : G.Duals) (D' : G'.Duals) : Prop where
  pivotal (a b : G.Obj) :
    (F.mapHom a b).toPseudofunctor.IsStrictPivotal (D.pivotal a b) (D'.pivotal _ _)
  map_ev {a b : G.Obj} {f g : G.Hom a b} (X : f ⟶ g) :
    HEq ((F.mapHom a b).map₂ ((D.pivotal a b).adj X).counit)
      ((D'.pivotal _ _).adj ((F.mapHom a b).map X)).counit := by intros; exact HEq.rfl
  map_coev {a b : G.Obj} {f g : G.Hom a b} (X : f ⟶ g) :
    HEq ((F.mapHom a b).map₂ ((D.pivotal a b).adj X).unit)
      ((D'.pivotal _ _).adj ((F.mapHom a b).map X)).unit := by intros; exact HEq.rfl
  map_sharp {a b : G.Obj} (f : G.Hom a b) :
    (F.mapHom b a).obj (D.sharp f) = D'.sharp ((F.mapHom a b).obj f)
  map_fold {a b : G.Obj} (f : G.Hom a b) :
    HEq ((F.mapHom b b).map (D.fold f)) (D'.fold ((F.mapHom a b).obj f))
  map_triangulator {a b : G.Obj} (f : G.Hom a b) :
    HEq ((F.mapHom a b).map₂ (D.triangulator f).hom) (D'.triangulator ((F.mapHom a b).obj f)).hom

/-- The functor is an equivalence and preserves duals. -/
def IsDualEquivalence (D : G.Duals) (D' : G'.Duals) : Prop :=
  F.PreservesDuals D D' ∧ F.IsEquivalence

end GrayCategory.StrictFunctor

end CategoryTheory
