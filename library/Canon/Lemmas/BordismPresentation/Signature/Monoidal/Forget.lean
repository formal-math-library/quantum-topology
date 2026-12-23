/-
Forgetting the bounding manifolds, on the bicategory of the cells with bounding manifolds.
-/
import Canon.Lemmas.BordismPresentation.Signature.Bicat.Bicategory

/-!
# Forgetting the bounding manifolds

The bicategory of the cells with bounding manifolds is an instance on a type indexed by the laws.
The classes of bordisms of its compositions and structure cells are those of the oriented bordism
bicategory.  An isomorphism of the latter is liftable when the two lifts of weight zero are
structural; equations between structural cells follow from those below them.

## Main definitions

* `BordismPresentation.Signature.SigCat hO`: the bicategory.
* `BordismPresentation.Signature.IsStructuralIso P e`: both directions of `e` are structural.
* `BordismPresentation.Signature.IsLiftable O P e`: both lifts of `e` are structural.
* `BordismPresentation.Signature.liftIso`: the isomorphism over a liftable one.

## Main results

* `BordismPresentation.Signature.isLiftable_of_iso`: an isomorphism is liftable when a structural
  one lies over it.
* `BordismPresentation.Signature.IsStructuralIso.hom_ext`: structural cells over one class.
-/

open CategoryTheory Bicategory BordismB BordismB.CSig
open BordismB.TwoBordism (Class)

noncomputable section

namespace BordismPresentation.Signature

variable {O : Operations}

/-- The objects, indexed by the laws which make them a bicategory. -/
@[reducible]
def SigCat (_hO : OperationLaws O) : Type 1 :=
  SigBicat

/-- The bicategory of the cells with bounding manifolds. -/
instance (hO : OperationLaws O) : Bicategory.{1, 1} (SigCat hO) :=
  bicategory hO

variable {hO : OperationLaws O}

/-- The object under an object. -/
abbrev base (a : SigCat hO) : Oriented.CobBicat 1 :=
  Oriented.CobBicat.of a.as.manifold

/-- The bordism under a 1-morphism. -/
abbrev baseHom {a b : SigCat hO} (f : a ⟶ b) : base a ⟶ base b :=
  CSig.Hom.bordism (A := a.as) (B := b.as) f

/-- The class of bordisms under a 2-morphism. -/
def baseCell {a b : SigCat hO} {f g : a ⟶ b} (η : f ⟶ g) : baseHom f ⟶ baseHom g :=
  CSig.TwoClass.bordismClass (A := a.as) (B := b.as) η

variable {a b c d : SigCat hO}

@[simp]
theorem baseCell_id (f : a ⟶ b) : baseCell (𝟙 f) = 𝟙 (baseHom f) :=
  O.bordismClass_idCell f

@[simp]
theorem baseCell_comp {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    baseCell (η ≫ θ) = baseCell η ≫ baseCell θ :=
  O.bordismClass_vcomp η θ

@[simp]
theorem baseCell_whiskerLeft (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    baseCell (f ◁ η) = baseHom f ◁ baseCell η := by
  refine (O.bordismClass_hcomp (O.idCell f) η).trans ?_
  rw [O.bordismClass_idCell]
  rfl

@[simp]
theorem baseCell_whiskerRight {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    baseCell (η ▷ h) = baseCell η ▷ baseHom h := by
  refine (O.bordismClass_hcomp η (O.idCell h)).trans ?_
  rw [O.bordismClass_idCell]
  rfl

@[simp]
theorem baseCell_associator_hom (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    baseCell (α_ f g h).hom = (α_ (baseHom f) (baseHom g) (baseHom h)).hom :=
  O.bordismClass_cyl _ _ _

@[simp]
theorem baseCell_associator_inv (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    baseCell (α_ f g h).inv = (α_ (baseHom f) (baseHom g) (baseHom h)).inv :=
  O.bordismClass_cyl _ _ _

@[simp]
theorem baseCell_leftUnitor_hom (f : a ⟶ b) :
    baseCell (λ_ f).hom = (λ_ (baseHom f)).hom :=
  O.bordismClass_cyl _ _ _

@[simp]
theorem baseCell_leftUnitor_inv (f : a ⟶ b) :
    baseCell (λ_ f).inv = (λ_ (baseHom f)).inv :=
  O.bordismClass_cyl _ _ _

@[simp]
theorem baseCell_rightUnitor_hom (f : a ⟶ b) :
    baseCell (ρ_ f).hom = (ρ_ (baseHom f)).hom :=
  O.bordismClass_cyl _ _ _

@[simp]
theorem baseCell_rightUnitor_inv (f : a ⟶ b) :
    baseCell (ρ_ f).inv = (ρ_ (baseHom f)).inv :=
  O.bordismClass_cyl _ _ _

@[simp]
theorem baseCell_eqToHom {f g : a ⟶ b} (h : f = g) :
    baseCell (eqToHom h) = eqToHom (congrArg baseHom h) := by
  subst h
  exact baseCell_id f

variable {P : ∀ ⦃A B : Obj⦄ ⦃f g : CSig.Hom A B⦄, TwoClass f g → Prop}

/-- Both directions of an isomorphism are structural. -/
def IsStructuralIso (P : ∀ ⦃A B : Obj⦄ ⦃f g : CSig.Hom A B⦄, TwoClass f g → Prop)
    {a b : SigCat hO} {f g : a ⟶ b} (e : f ≅ g) : Prop :=
  @P a.as b.as f g e.hom ∧ @P a.as b.as g f e.inv

/-- Both weight zero lifts of an isomorphism of the oriented bicategory are structural. -/
def IsLiftable (P : ∀ ⦃A B : Obj⦄ ⦃f g : CSig.Hom A B⦄, TwoClass f g → Prop)
    {a b : SigCat hO} {f g : a ⟶ b} (e : baseHom f ≅ baseHom g) : Prop :=
  @P a.as b.as f g (O.lift f g e.hom) ∧ @P a.as b.as g f (O.lift g f e.inv)

namespace IsStructuralIso

variable (hP : IsClosedStructural O P)

include hP

theorem refl (f : a ⟶ b) : IsStructuralIso P (Iso.refl f) :=
  ⟨hP.idCell f, hP.idCell f⟩

theorem symm {f g : a ⟶ b} {e : f ≅ g} (he : IsStructuralIso P e) : IsStructuralIso P e.symm :=
  ⟨he.2, he.1⟩

theorem trans {f g h : a ⟶ b} {e : f ≅ g} {e' : g ≅ h} (he : IsStructuralIso P e)
    (he' : IsStructuralIso P e') : IsStructuralIso P (e ≪≫ e') :=
  ⟨hP.vcomp he.1 he'.1, hP.vcomp he'.2 he.2⟩

theorem whiskerLeft (f : a ⟶ b) {g h : b ⟶ c} {e : g ≅ h} (he : IsStructuralIso P e) :
    IsStructuralIso P (whiskerLeftIso f e) :=
  ⟨hP.hcomp (hP.idCell f) he.1, hP.hcomp (hP.idCell f) he.2⟩

theorem whiskerRight {f g : a ⟶ b} {e : f ≅ g} (he : IsStructuralIso P e) (h : b ⟶ c) :
    IsStructuralIso P (whiskerRightIso e h) :=
  ⟨hP.hcomp he.1 (hP.idCell h), hP.hcomp he.2 (hP.idCell h)⟩

theorem associator (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) : IsStructuralIso P (α_ f g h) :=
  ⟨hP.assocHom f g h, hP.assocInv f g h⟩

theorem leftUnitor (f : a ⟶ b) : IsStructuralIso P (λ_ f) :=
  ⟨hP.leftHom f, hP.leftInv f⟩

theorem rightUnitor (f : a ⟶ b) : IsStructuralIso P (ρ_ f) :=
  ⟨hP.rightHom f, hP.rightInv f⟩

theorem eqToIso {f g : a ⟶ b} (h : f = g) : IsStructuralIso P (eqToIso h) := by
  subst h
  exact ⟨hP.idCell f, hP.idCell f⟩

/-- Two structural 2-morphisms over one class are equal. -/
theorem hom_ext {f g : a ⟶ b} {η θ : f ⟶ g} (hη : @P a.as b.as f g η)
    (hθ : @P a.as b.as f g θ) (h : baseCell η = baseCell θ) : η = θ :=
  hO.eq_of_structural hP hη hθ h

end IsStructuralIso

/-- The isomorphism over a liftable one. -/
def liftIso (hP : IsClosedStructural O P) {f g : a ⟶ b} (e : baseHom f ≅ baseHom g)
    (he : IsLiftable P e) : f ≅ g where
  hom := O.lift f g e.hom
  inv := O.lift g f e.inv
  hom_inv_id := IsStructuralIso.hom_ext hP (hP.vcomp he.1 he.2) (hP.idCell f)
    ((baseCell_comp _ _).trans ((congrArg₂ (· ≫ ·) (O.bordismClass_lift f g e.hom)
      (O.bordismClass_lift g f e.inv)).trans (e.hom_inv_id.trans (baseCell_id f).symm)))
  inv_hom_id := IsStructuralIso.hom_ext hP (hP.vcomp he.2 he.1) (hP.idCell g)
    ((baseCell_comp _ _).trans ((congrArg₂ (· ≫ ·) (O.bordismClass_lift g f e.inv)
      (O.bordismClass_lift f g e.hom)).trans (e.inv_hom_id.trans (baseCell_id g).symm)))

/-- The isomorphism over a liftable one lies over it. -/
@[simp]
theorem baseCell_liftIso_hom (hP : IsClosedStructural O P) {f g : a ⟶ b}
    (e : baseHom f ≅ baseHom g) (he : IsLiftable P e) :
    baseCell (liftIso hP e he).hom = e.hom :=
  O.bordismClass_lift f g e.hom

/-- The inverse of the isomorphism over a liftable one lies over its inverse. -/
@[simp]
theorem baseCell_liftIso_inv (hP : IsClosedStructural O P) {f g : a ⟶ b}
    (e : baseHom f ≅ baseHom g) (he : IsLiftable P e) :
    baseCell (liftIso hP e he).inv = e.inv :=
  O.bordismClass_lift g f e.inv

/-- The isomorphism over a liftable one is structural. -/
theorem isStructuralIso_liftIso (hP : IsClosedStructural O P) {f g : a ⟶ b}
    (e : baseHom f ≅ baseHom g) (he : IsLiftable P e) : IsStructuralIso P (liftIso hP e he) :=
  he

/-- An isomorphism is liftable when a structural one lies over it. -/
theorem isLiftable_of_iso (hP : IsClosedStructural O P) {f g : a ⟶ b}
    {e : baseHom f ≅ baseHom g} (E : f ≅ g) (hE : IsStructuralIso P E)
    (h : baseCell E.hom = e.hom) : IsLiftable P e := by
  have h' : baseCell E.inv = e.inv := by
    rw [← cancel_epi e.hom, e.hom_inv_id, ← h, ← baseCell_comp, E.hom_inv_id, baseCell_id]
  have e₁ : (E.hom : TwoClass f g) = O.lift f g e.hom :=
    WeightsDetermine.eq_of_hasZeroSignature (hO.determine _ _) (hP.hasZeroSignature hE.1)
      (O.hasZeroSignature_lift _ _ _) (h.trans (O.bordismClass_lift f g e.hom).symm)
  have e₂ : (E.inv : TwoClass g f) = O.lift g f e.inv :=
    WeightsDetermine.eq_of_hasZeroSignature (hO.determine _ _) (hP.hasZeroSignature hE.2)
      (O.hasZeroSignature_lift _ _ _) (h'.trans (O.bordismClass_lift g f e.inv).symm)
  exact ⟨e₁ ▸ hE.1, e₂ ▸ hE.2⟩

end BordismPresentation.Signature

end
