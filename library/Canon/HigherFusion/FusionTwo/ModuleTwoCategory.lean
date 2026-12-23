import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory

/-!
# Module 2-categories over monoidal 2-categories

A left module 2-category over a monoidal 2-category `C` is a 2-category `M` with an action
`C × M ⥤ᵖ M`, adjoint equivalences for associativity and for the unit, and three families of
invertible modifications subject to three coherence axioms. The axioms have the shape of those
of a monoidal 2-category with the last variable taken in `M`, so that every monoidal 2-category
acts on itself by its tensor product.

## Main definitions

* `HigherFusion.ModuleTwoCategory MC M`: left module structures on the bicategory `M` over the
  monoidal bicategory `MC`.
* `HigherFusion.ModuleTwoCategory.regular`: the action of a monoidal bicategory on itself.
-/

universe w₁ v₁ u₁ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion

variable {C : Type u₁} [Bicategory.{w₁, v₁} C]

/-- An action `C × M ⥤ᵖ M` of a monoidal bicategory with its associativity and unit adjoint
equivalences `(c ⊗ d) ▷ m → c ▷ (d ▷ m)` and `I ▷ m → m`: the data of a left module 2-category
in dimensions up to one. -/
structure ActionData (MC : MonoidalBicategory C) (M : Type u) [Bicategory.{w, v} M] where
  /-- The action `(c, m) ↦ c ▷ m`. -/
  act : C × M ⥤ᵖ M
  /-- The associativity equivalence `(c ⊗ d) ▷ m → c ▷ (d ▷ m)`. -/
  assoc : Bicategory.Equivalence ((MC.tensor.prod (Pseudofunctor.id M)).comp act)
    ((Prod.reassoc C C M).toPseudofunctor.comp (((Pseudofunctor.id C).prod act).comp act))
  /-- The unit equivalence `I ▷ m → m`. -/
  unit : Bicategory.Equivalence
    ((Prod.sectR MC.tensorUnit.unit M).toPseudofunctor.comp act) (Pseudofunctor.id M)

namespace ActionData

variable {MC : MonoidalBicategory C} {M : Type u} [Bicategory.{w, v} M] (A : ActionData MC M)

/-- The object `c ▷ m`. -/
abbrev actObj (c : C) (m : M) : M := A.act.obj (c, m)

/-- The 1-morphism `f ▷ g`. -/
abbrev actHom {c c' : C} {m m' : M} (f : c ⟶ c') (g : m ⟶ m') :
    A.actObj c m ⟶ A.actObj c' m' := A.act.map (f ×ₘ g)

/-- The action at a pair of invertible 2-morphisms. -/
def actHomIso {c c' : C} {m m' : M} {f f' : c ⟶ c'} {g g' : m ⟶ m'} (e₁ : f ≅ f')
    (e₂ : g ≅ g') : A.actHom f g ≅ A.actHom f' g' :=
  A.act.map₂Iso (Iso.prod e₁ e₂)

/-- The comparison `𝟙 c ▷ 𝟙 m ≅ 𝟙 (c ▷ m)`. -/
def actIdIso (c : C) (m : M) : A.actHom (𝟙 c) (𝟙 m) ≅ 𝟙 (A.actObj c m) := A.act.mapId (c, m)

/-- The composition comparison of the action, read as
`(f ▷ g) ≫ (f' ▷ g') ≅ (f ≫ f') ▷ (g ≫ g')`. -/
def actComp {c c' c'' : C} {m m' m'' : M} (f : c ⟶ c') (f' : c' ⟶ c'') (g : m ⟶ m')
    (g' : m' ⟶ m'') : A.actHom f g ≫ A.actHom f' g' ≅ A.actHom (f ≫ f') (g ≫ g') :=
  (A.act.mapComp (f ×ₘ g) (f' ×ₘ g')).symm

/-- The action at a pair of squares. -/
def actNat {a b a' b' : C} {x y x' y' : M} {p : a ⟶ a'} {p' : b ⟶ b'} {f : a ⟶ b}
    {f' : a' ⟶ b'} {q : x ⟶ x'} {q' : y ⟶ y'} {g : x ⟶ y} {g' : x' ⟶ y'}
    (σ : p ≫ f' ≅ f ≫ p') (τ : q ≫ g' ≅ g ≫ q') :
    A.actHom p q ≫ A.actHom f' g' ≅ A.actHom f g ≫ A.actHom p' q' :=
  A.actComp p f' q g' ≪≫ A.actHomIso σ τ ≪≫ (A.actComp f p' g q').symm

/-- The action at a pair of 2-isomorphisms between composites of three and of two 1-morphisms. -/
def actIso3 {a b c d b' : C} {x y z t y' : M} {f₁ : a ⟶ b} {f₂ : b ⟶ c} {f₃ : c ⟶ d}
    {f₁' : a ⟶ b'} {f₂' : b' ⟶ d} {g₁ : x ⟶ y} {g₂ : y ⟶ z} {g₃ : z ⟶ t} {g₁' : x ⟶ y'}
    {g₂' : y' ⟶ t} (e₁ : f₁ ≫ f₂ ≫ f₃ ≅ f₁' ≫ f₂') (e₂ : g₁ ≫ g₂ ≫ g₃ ≅ g₁' ≫ g₂') :
    A.actHom f₁ g₁ ≫ A.actHom f₂ g₂ ≫ A.actHom f₃ g₃ ≅
      A.actHom f₁' g₁' ≫ A.actHom f₂' g₂' :=
  whiskerLeftIso _ (A.actComp f₂ f₃ g₂ g₃) ≪≫ A.actComp f₁ _ g₁ _ ≪≫ A.actHomIso e₁ e₂ ≪≫
    (A.actComp f₁' f₂' g₁' g₂').symm

/-- The component `(c ⊗ d) ▷ m ⟶ c ▷ (d ▷ m)`. -/
def assocApp (c d : C) (m : M) : A.actObj (MC.tensorObj c d) m ⟶ A.actObj c (A.actObj d m) :=
  A.assoc.hom.app ((c, d), m)

/-- The pseudonaturality 2-morphism of the associativity equivalence. -/
def assocNat {c d c' d' : C} {m m' : M} (f : c ⟶ c') (g : d ⟶ d') (h : m ⟶ m') :
    A.actHom (MC.tensorHom f g) h ≫ A.assocApp c' d' m' ≅
      A.assocApp c d m ≫ A.actHom f (A.actHom g h) :=
  A.assoc.hom.naturality ((f ×ₘ g) ×ₘ h)

/-- The component `I ▷ m ⟶ m`. -/
def unitApp (m : M) : A.actObj MC.tensorUnit.unit m ⟶ m := A.unit.hom.app m

/-- The pseudonaturality 2-morphism of the unit equivalence. -/
def unitNat {m m' : M} (h : m ⟶ m') :
    A.actHom (𝟙 MC.tensorUnit.unit) h ≫ A.unitApp m' ≅ A.unitApp m ≫ h :=
  A.unit.hom.naturality h

/-- The pseudonaturality 2-morphism of the composite of three associativity 1-morphisms. -/
def pentagonSourceNat {a b c a' b' c' : C} {m m' : M} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c')
    (x : m ⟶ m') :=
  pasteNat (A.actNat (MC.assocNat f g h) (idNat x))
    (pasteNat (A.assocNat f (MC.tensorHom g h) x) (A.actNat (idNat f) (A.assocNat g h x)))

/-- The pseudonaturality 2-morphism of the composite of two associativity 1-morphisms. -/
def pentagonTargetNat {a b c a' b' c' : C} {m m' : M} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c')
    (x : m ⟶ m') :=
  pasteNat (A.assocNat (MC.tensorHom f g) h x) (A.assocNat f g (A.actHom h x))

/-- The type of the components of a pentagon modification `π_{a,b,c,m}` of an action. -/
abbrev PentagonCell (a b c : C) (m : M) :=
  A.actHom (MC.assocApp a b c) (𝟙 m) ≫ A.assocApp a (MC.tensorObj b c) m ≫
      A.actHom (𝟙 a) (A.assocApp b c m) ≅
    A.assocApp (MC.tensorObj a b) c m ≫ A.assocApp a b (A.actObj c m)

/-- The type of the components of a left triangle modification at `(I ⊗ c) ▷ m`. -/
abbrev LambdaCell (c : C) (m : M) :=
  A.actHom (MC.tensorUnit.lApp c) (𝟙 m) ≅
    A.assocApp MC.tensorUnit.unit c m ≫ A.unitApp (A.actObj c m)

/-- The type of the components of a middle triangle modification at `(c ⊗ I) ▷ m`. -/
abbrev MuCell (c : C) (m : M) :=
  A.actHom (MC.tensorUnit.rApp c) (𝟙 m) ≅
    A.assocApp c MC.tensorUnit.unit m ≫ A.actHom (𝟙 c) (A.unitApp m)

open TensorAssociator in
/-- The *associahedron equation* of an action with pentagon cells `π`: at all `a b c d m` the
pasting through the pentagonator of `MC` and two cells `π` equals the pasting through three
cells `π`; it is the associahedron axiom of a monoidal 2-category with last vertex in `M`. Composites are in diagrammatic order. -/
def Associahedron (π : ∀ a b c m, A.PentagonCell a b c m) : Prop :=
  ∀ (a b c d : C) (m : M),
    (A.actIso3 (MC.pentagonator.app a b c d) (whiskerLeftIso (𝟙 m) (λ_ (𝟙 m)))).hom ▷
        (A.assocApp a (MC.tensorObj b (MC.tensorObj c d)) m ≫
          A.actHom (𝟙 a) (A.assocApp b (MC.tensorObj c d) m) ≫
          A.actHom (𝟙 a)
            (A.actHom (𝟙 b) (A.assocApp c d m))) ⊗≫
      A.actHom (MC.assocApp (MC.tensorObj a b) c d) (𝟙 m) ◁
        (π a b (MC.tensorObj c d) m).hom ▷
        A.actHom (𝟙 a) (A.actHom (𝟙 b) (A.assocApp c d m)) ⊗≫
      A.actHom (MC.assocApp (MC.tensorObj a b) c d) (𝟙 m) ◁
        A.assocApp (MC.tensorObj a b) (MC.tensorObj c d) m ◁
        ((A.assocNat (𝟙 a) (𝟙 b) (A.assocApp c d m)).inv ≫
          (A.actHomIso (MC.tensorIdIso a b)
              (Iso.refl (A.assocApp c d m))).hom ▷
            A.assocApp a b (A.actObj c (A.actObj d m))) ⊗≫
      (π (MC.tensorObj a b) c d m).hom ▷
        A.assocApp a b (A.actObj c (A.actObj d m)) =
    𝟙 _ ⊗≫
      (A.actHom (MC.tensorHom (MC.assocApp a b c) (𝟙 d)) (𝟙 m) ≫
          A.actHom (MC.assocApp a (MC.tensorObj b c) d) (𝟙 m)) ◁
        (A.assocNat (𝟙 a) (MC.assocApp b c d) (𝟙 m)).hom ▷
        (A.actHom (𝟙 a) (A.assocApp b (MC.tensorObj c d) m) ≫
          A.actHom (𝟙 a)
            (A.actHom (𝟙 b) (A.assocApp c d m))) ⊗≫
      (A.actHom (MC.tensorHom (MC.assocApp a b c) (𝟙 d)) (𝟙 m) ≫
          A.actHom (MC.assocApp a (MC.tensorObj b c) d) (𝟙 m) ≫
          A.assocApp a (MC.tensorObj (MC.tensorObj b c) d) m) ◁
        (A.actIso3 (whiskerLeftIso (𝟙 a) (λ_ (𝟙 a))) (π b c d m)).hom ⊗≫
      A.actHom (MC.tensorHom (MC.assocApp a b c) (𝟙 d)) (𝟙 m) ◁
        (π a (MC.tensorObj b c) d m).hom ▷
        A.actHom (𝟙 a) (A.assocApp b c (A.actObj d m)) ⊗≫
      ((A.assocNat (MC.assocApp a b c) (𝟙 d) (𝟙 m)).hom ≫
          A.assocApp (MC.tensorObj (MC.tensorObj a b) c) d m ◁
            (A.actHomIso (Iso.refl (MC.assocApp a b c))
              (A.actIdIso d m)).hom) ▷
        (A.assocApp a (MC.tensorObj b c) (A.actObj d m) ≫
          A.actHom (𝟙 a) (A.assocApp b c (A.actObj d m))) ⊗≫
      A.assocApp (MC.tensorObj (MC.tensorObj a b) c) d m ◁
        (π a b c (A.actObj d m)).hom ⊗≫
    𝟙 _

open TensorAssociator TensorUnit TwoUnitors in
/-- The first *unit equation* of an action, at `(a, I, c, m)`: the pentagon cell and middle cell
against the middle 2-unitor of `MC`, the left cell and naturality. Composites are in diagrammatic order. -/
def UnitPrism₂ (π : ∀ a b c m, A.PentagonCell a b c m) (lam : ∀ c m, A.LambdaCell c m)
    (μ : ∀ c m, A.MuCell c m) : Prop :=
  ∀ (a c : C) (m : M),
    (A.actHom (MC.assocApp a MC.tensorUnit.unit c) (𝟙 m) ≫
        A.assocApp a (MC.tensorObj MC.tensorUnit.unit c) m) ◁
        (A.actComp (𝟙 a) (𝟙 a) (A.assocApp MC.tensorUnit.unit c m)
            (A.unitApp (A.actObj c m)) ≪≫
          A.actHomIso (λ_ (𝟙 a)) (lam c m).symm).inv ⊗≫
      (π a MC.tensorUnit.unit c m).hom ▷
        A.actHom (𝟙 a) (A.unitApp (A.actObj c m)) ⊗≫
      A.assocApp (MC.tensorObj a MC.tensorUnit.unit) c m ◁
        (μ a (A.actObj c m)).inv =
    𝟙 _ ⊗≫ A.actHom (MC.assocApp a MC.tensorUnit.unit c) (𝟙 m) ◁
        (A.assocNat (𝟙 a) (MC.tensorUnit.lApp c) (𝟙 m)).inv ⊗≫
      (A.actComp (MC.assocApp a MC.tensorUnit.unit c)
            (MC.tensorHom (𝟙 a) (MC.tensorUnit.lApp c)) (𝟙 m) (𝟙 m) ≪≫
          A.actHomIso (MC.twoUnitors.middleApp a c) (λ_ (𝟙 m))).hom ▷
        A.assocApp a c m ⊗≫
      (A.assocNat (MC.tensorUnit.rApp a) (𝟙 c) (𝟙 m)).hom ⊗≫
      A.assocApp (MC.tensorObj a MC.tensorUnit.unit) c m ◁
        (A.actHomIso (Iso.refl (MC.tensorUnit.rApp a))
          (A.actIdIso c m)).hom ⊗≫ 𝟙 _

open TensorAssociator TensorUnit TwoUnitors in
/-- The second *unit equation* of an action, at `(a, b, I, m)`: the pentagon cell and middle cell
against the right 2-unitor of `MC`, the middle cell and naturality. Composites are in diagrammatic order. -/
def UnitPrism₃ (π : ∀ a b c m, A.PentagonCell a b c m) (μ : ∀ c m, A.MuCell c m) : Prop :=
  ∀ (a b : C) (m : M),
    (A.actHom (MC.assocApp a b MC.tensorUnit.unit) (𝟙 m) ≫
        A.assocApp a (MC.tensorObj b MC.tensorUnit.unit) m) ◁
        (A.actComp (𝟙 a) (𝟙 a) (A.assocApp b MC.tensorUnit.unit m)
            (A.actHom (𝟙 b) (A.unitApp m)) ≪≫
          A.actHomIso (λ_ (𝟙 a)) (μ b m).symm).inv ⊗≫
      (π a b MC.tensorUnit.unit m).hom ▷
        A.actHom (𝟙 a) (A.actHom (𝟙 b) (A.unitApp m)) =
    𝟙 _ ⊗≫ A.actHom (MC.assocApp a b MC.tensorUnit.unit) (𝟙 m) ◁
        (A.assocNat (𝟙 a) (MC.tensorUnit.rApp b) (𝟙 m)).inv ⊗≫
      (A.actComp (MC.assocApp a b MC.tensorUnit.unit)
            (MC.tensorHom (𝟙 a) (MC.tensorUnit.rApp b)) (𝟙 m) (𝟙 m) ≪≫
          A.actHomIso (MC.twoUnitors.rightApp a b) (λ_ (𝟙 m))).hom ▷
        A.assocApp a b m ⊗≫
      (μ (MC.tensorObj a b) m).hom ▷ A.assocApp a b m ⊗≫
      A.assocApp (MC.tensorObj a b) MC.tensorUnit.unit m ◁
        ((A.actHomIso (MC.tensorIdIso a b).symm
              (Iso.refl (A.unitApp m))).hom ▷ A.assocApp a b m ≫
          (A.assocNat (𝟙 a) (𝟙 b) (A.unitApp m)).hom) ⊗≫ 𝟙 _

end ActionData

open TensorAssociator TensorUnit TwoUnitors ActionData in
/-- A *left module 2-category* structure over the monoidal 2-category `MC` on the 2-category `M`:
an action `▷ : C × M ⥤ᵖ M`, adjoint equivalences `(c ⊗ d) ▷ m → c ▷ (d ▷ m)` and `I ▷ m → m`,
invertible modifications `π` (pentagon), `lambda` and `mu` (the two triangles with the unit), and
three equations: the associahedron with last vertex in `M`, and the two unit equations at
`(c, I, d, m)` and `(c, d, I, m)`.

See more: Décoppet, Finite semisimple module 2-categories, §2.1
Convention: 2-categories are bicategories; composites are in diagrammatic order; `lambda` and `mu` are oriented as the 2-unitors of a monoidal bicategory and the unit equations are those of a monoidal bicategory with last variable in `M`, so that the regular action is the tensor product. -/
structure ModuleTwoCategory (MC : MonoidalBicategory C) (M : Type u) [Bicategory.{w, v} M]
    extends ActionData MC M where
  /-- The component `π_{a,b,c,m}`. -/
  pentagonator (a b c : C) (m : M) : toActionData.PentagonCell a b c m
  /-- `π` is a modification. -/
  pentagonator_naturality {a b c a' b' c' : C} {m m' : M} (f : a ⟶ a') (g : b ⟶ b')
      (h : c ⟶ c') (x : m ⟶ m') :
    toActionData.actHom (MC.tensorHom (MC.tensorHom f g) h) x ◁
          (pentagonator a' b' c' m').hom ≫
        (toActionData.pentagonTargetNat f g h x).hom =
      (toActionData.pentagonSourceNat f g h x).hom ≫
        (pentagonator a b c m).hom ▷ toActionData.actHom f (toActionData.actHom g
          (toActionData.actHom h x))
  /-- The component `lambda_{c,m}`, at `(I ⊗ c) ▷ m`. -/
  lambda (c : C) (m : M) : toActionData.LambdaCell c m
  /-- `lambda` is a modification. -/
  lambda_naturality {c c' : C} {m m' : M} (f : c ⟶ c') (x : m ⟶ m') :
    toActionData.actHom (MC.tensorHom (𝟙 MC.tensorUnit.unit) f) x ◁ (lambda c' m').hom ≫
        (pasteNat (toActionData.assocNat (𝟙 MC.tensorUnit.unit) f x)
          (toActionData.unitNat (toActionData.actHom f x))).hom =
      (toActionData.actNat (MC.tensorUnit.lNat f) (idNat x)).hom ≫
        (lambda c m).hom ▷ toActionData.actHom f x
  /-- The component `mu_{c,m}`, at `(c ⊗ I) ▷ m`. -/
  mu (c : C) (m : M) : toActionData.MuCell c m
  /-- `mu` is a modification. -/
  mu_naturality {c c' : C} {m m' : M} (f : c ⟶ c') (x : m ⟶ m') :
    toActionData.actHom (MC.tensorHom f (𝟙 MC.tensorUnit.unit)) x ◁ (mu c' m').hom ≫
        (pasteNat (toActionData.assocNat f (𝟙 MC.tensorUnit.unit) x)
          (toActionData.actNat (idNat f) (toActionData.unitNat x))).hom =
      (toActionData.actNat (MC.tensorUnit.rNat f) (idNat x)).hom ≫
        (mu c m).hom ▷ toActionData.actHom f x
  /-- The associahedron equation. -/
  associahedron : toActionData.Associahedron pentagonator
  /-- The unit equation at `(a, I, c, m)`. -/
  unitPrism₂ : toActionData.UnitPrism₂ pentagonator lambda mu
  /-- The unit equation at `(a, b, I, m)`. -/
  unitPrism₃ : toActionData.UnitPrism₃ pentagonator mu

namespace ModuleTwoCategory

/-- The *regular* left module 2-category: a monoidal 2-category acting on itself by its tensor
product.

See more: Décoppet, Finite semisimple module 2-categories, §2.1 -/
def regular (MC : MonoidalBicategory C) : ModuleTwoCategory MC C where
  act := MC.tensor
  assoc := MC.associator
  unit := MC.tensorUnit.leftUnitor
  pentagonator := MC.pentagonator.app
  pentagonator_naturality := MC.pentagonator.naturality
  lambda := MC.twoUnitors.lambda
  lambda_naturality := MC.twoUnitors.lambda_naturality
  mu := MC.twoUnitors.mu
  mu_naturality := MC.twoUnitors.mu_naturality
  associahedron := MC.associahedron
  unitPrism₂ := MC.unitPrism₂
  unitPrism₃ := MC.unitPrism₃

end ModuleTwoCategory

end HigherFusion
