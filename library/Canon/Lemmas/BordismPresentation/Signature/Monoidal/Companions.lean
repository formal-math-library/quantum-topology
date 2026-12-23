/-
The companion system of the signature bordism bicategory.
-/
import Canon.Lemmas.Bordism.Oriented.TensorCompanions
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.Forget
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.TensorFunctor
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.TightMap

/-!
# Companions with bounding manifolds

The companion of a diffeomorphism of objects is the cylinder read through it, with bounding data
of a product.  A map of surfaces lies over two diffeomorphisms of objects when it does so below
and the 2-morphisms of weight zero over its square are structural.  Every law is an equation of
structural 2-morphisms, so it follows from the law of the companion system below.

## Main definitions

* `BordismPresentation.Signature.CompanionData O`: bounding data on the cylinders.
* `BordismPresentation.Signature.IsClosedCompanion O T P`: the comparisons are structural.
* `BordismPresentation.Signature.companions hO T hP`: the companion system.
-/

open CategoryTheory Bicategory BordismB BordismB.CSig
open BordismB.TwoBordism (Class)
open scoped CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Signature

/-- Bounding data on the cylinders read through diffeomorphisms, which make them products. -/
structure CompanionData (O : Operations) where
  /-- The bounding data of the cylinder read through a diffeomorphism of objects. -/
  data {A B : Obj} (φ : TightMap A B) :
    HomOver A B (BordismB.ofDiffeo φ.under.1 φ.under.2)
  isProductOver_data {A B : Obj} (φ : TightMap A B) :
    (data φ).toHom.IsProductOver φ.bound

variable {O : Operations}

/-- The weight zero lifts of both directions of an isomorphism of bordisms are structural. -/
def HasStructuralLifts (O : Operations)
    (P : ∀ ⦃A B : Obj⦄ ⦃f g : CSig.Hom A B⦄, TwoClass f g → Prop) {A B : Obj}
    (f g : CSig.Hom A B)
    (e : Iso (C := Oriented.CobBicat.of A.manifold ⟶ Oriented.CobBicat.of B.manifold)
      f.bordism g.bordism) : Prop :=
  P (O.lift f g e.hom) ∧ P (O.lift g f e.inv)

/-- A class of structural 2-morphisms which contains the comparisons of companions with
identities, composites and disjoint unions. -/
structure IsClosedCompanion (O : Operations) (T : CompanionData O)
    (P : ∀ ⦃A B : Obj⦄ ⦃f g : CSig.Hom A B⦄, TwoClass f g → Prop) : Prop
    extends IsClosedMonoidal O P where
  unit (A : Obj) : HasStructuralLifts O P (O.idData A).toHom (T.data (TightMap.refl A)).toHom
    (Iso.refl (𝟙 (Oriented.CobBicat.of A.manifold)))
  comp {A B C : Obj} (φ : TightMap A B) (ψ : TightMap B C) :
    HasStructuralLifts O P (O.compData (T.data φ).toHom (T.data ψ).toHom).toHom
      (T.data (φ.trans ψ)).toHom
      (Oriented.CobBicat.companionComp (X := Oriented.CobBicat.of A.manifold)
        (Y := Oriented.CobBicat.of B.manifold) (Z := Oriented.CobBicat.of C.manifold)
        φ.under ψ.under)
  sum {A A' B B' : Obj} (φ : TightMap A A') (ψ : TightMap B B') :
    HasStructuralLifts O P ((T.data φ).toHom.sum (T.data ψ).toHom) (T.data (φ.sum ψ)).toHom
      (Oriented.CobBicat.companionSum (X := Oriented.CobBicat.of A.manifold)
        (X' := Oriented.CobBicat.of A'.manifold) (Y := Oriented.CobBicat.of B.manifold)
        (Y' := Oriented.CobBicat.of B'.manifold) φ.under ψ.under)

variable {hO : OperationLaws O} (T : CompanionData O)
  {P : ∀ ⦃A B : Obj⦄ ⦃f g : CSig.Hom A B⦄, TwoClass f g → Prop} {a b a' b' : SigCat hO}

/-- The companion of a diffeomorphism of objects. -/
abbrev companionHom (φ : TightMap a.as b.as) : a ⟶ b :=
  (T.data φ).toHom

/-- The diffeomorphism of 1-manifolds of a diffeomorphism of objects. -/
abbrev baseTight (φ : TightMap a.as b.as) :
    (Oriented.CobBicat.companions 1).Tight (base a) (base b) :=
  φ.under

/-- The map `p` of surfaces lies over two diffeomorphisms of objects: below, it is a map over
them, and the lifts of its square are structural. -/
def IsOverMap (P : ∀ ⦃A B : Obj⦄ ⦃f g : CSig.Hom A B⦄, TwoClass f g → Prop) {f : a ⟶ b}
    {g : a' ⟶ b'} (φ : TightMap a.as a'.as) (ψ : TightMap b.as b'.as)
    (p : (baseHom f).carrier → (baseHom g).carrier) : Prop :=
  ∃ h : Oriented.CobBicat.IsCellMap (baseTight φ) (baseTight ψ) p,
    IsLiftable P (f := f ≫ companionHom T ψ) (g := companionHom T φ ≫ g)
      ((Oriented.CobBicat.companions 1).cell (baseTight φ) (baseTight ψ) p h)

variable {T}

/-- The comparison of an identity with a companion. -/
abbrev unitCell (hP : IsClosedCompanion O T P) (a : SigCat hO) :
    𝟙 a ≅ companionHom T (TightMap.refl a.as) :=
  liftIso hP.toIsClosedStructural ((Oriented.CobBicat.companions 1).unitIso (base a))
    (hP.unit a.as)

/-- The comparison of a composite of companions with a companion. -/
abbrev compCell (hP : IsClosedCompanion O T P) {c : SigCat hO} (φ : TightMap a.as b.as)
    (ψ : TightMap b.as c.as) :
    companionHom T φ ≫ companionHom T ψ ≅ companionHom T (φ.trans ψ) :=
  liftIso hP.toIsClosedStructural (Oriented.CobBicat.companionComp (baseTight φ) (baseTight ψ))
    (hP.comp φ ψ)

@[simp]
theorem baseCell_unitCell_hom (hP : IsClosedCompanion O T P) (a : SigCat hO) :
    baseCell (unitCell hP a).hom = ((Oriented.CobBicat.companions 1).unitIso (base a)).hom :=
  baseCell_liftIso_hom hP.toIsClosedStructural _ _

@[simp]
theorem baseCell_unitCell_inv (hP : IsClosedCompanion O T P) (a : SigCat hO) :
    baseCell (unitCell hP a).inv = ((Oriented.CobBicat.companions 1).unitIso (base a)).inv :=
  baseCell_liftIso_inv hP.toIsClosedStructural _ _

@[simp]
theorem baseCell_compCell_hom (hP : IsClosedCompanion O T P) {c : SigCat hO}
    (φ : TightMap a.as b.as) (ψ : TightMap b.as c.as) :
    baseCell (compCell hP φ ψ).hom =
      (Oriented.CobBicat.companionComp (baseTight φ) (baseTight ψ)).hom :=
  baseCell_liftIso_hom hP.toIsClosedStructural _ _

@[simp]
theorem baseCell_compCell_inv (hP : IsClosedCompanion O T P) {c : SigCat hO}
    (φ : TightMap a.as b.as) (ψ : TightMap b.as c.as) :
    baseCell (compCell hP φ ψ).inv =
      (Oriented.CobBicat.companionComp (baseTight φ) (baseTight ψ)).inv :=
  baseCell_liftIso_inv hP.toIsClosedStructural _ _

/-- The 2-morphism of a square. -/
def overCell (hP : IsClosedCompanion O T P) {f : a ⟶ b} {g : a' ⟶ b'} {φ : TightMap a.as a'.as}
    {ψ : TightMap b.as b'.as} {p : (baseHom f).carrier → (baseHom g).carrier}
    (h : IsOverMap T P φ ψ p) : f ≫ companionHom T ψ ≅ companionHom T φ ≫ g :=
  liftIso hP.toIsClosedStructural _ h.choose_spec

@[simp]
theorem baseCell_overCell (hP : IsClosedCompanion O T P) {f : a ⟶ b} {g : a' ⟶ b'}
    {φ : TightMap a.as a'.as} {ψ : TightMap b.as b'.as}
    {p : (baseHom f).carrier → (baseHom g).carrier} (h : IsOverMap T P φ ψ p) :
    baseCell (overCell hP h).hom =
      ((Oriented.CobBicat.companions 1).cell (baseTight φ) (baseTight ψ) p h.choose).hom :=
  baseCell_liftIso_hom hP.toIsClosedStructural _ h.choose_spec

/-- A map is over two diffeomorphisms when some structural isomorphism lies over its square. -/
theorem isOverMap_of_iso (hP : IsClosedCompanion O T P) {f : a ⟶ b} {g : a' ⟶ b'}
    {φ : TightMap a.as a'.as} {ψ : TightMap b.as b'.as}
    {p : (baseHom f).carrier → (baseHom g).carrier}
    (h : Oriented.CobBicat.IsCellMap (baseTight φ) (baseTight ψ) p)
    (E : f ≫ companionHom T ψ ≅ companionHom T φ ≫ g) (hE : IsStructuralIso P E)
    (hc : baseCell E.hom =
      ((Oriented.CobBicat.companions 1).cell (baseTight φ) (baseTight ψ) p h).hom) :
    IsOverMap T P φ ψ p :=
  ⟨h, isLiftable_of_iso hP.toIsClosedStructural E hE hc⟩

theorem isOverMap_id (hP : IsClosedCompanion O T P) (f : a ⟶ b) :
    IsOverMap T P (TightMap.refl a.as) (TightMap.refl b.as) (id : (baseHom f).carrier → _) := by
  have s := hP.toIsClosedStructural
  refine isOverMap_of_iso hP ((Oriented.CobBicat.companions 1).isOver_idCore (baseHom f))
    (whiskerLeftIso f (unitCell hP b).symm ≪≫ idNat f ≪≫ whiskerRightIso (unitCell hP a) f)
    (.trans s (.whiskerLeft s f (.symm s (isStructuralIso_liftIso s _ _)))
      (.trans s (.trans s (.rightUnitor s f) (.symm s (.leftUnitor s f)))
        (.whiskerRight s (isStructuralIso_liftIso s _ _) f))) ?_
  refine (cancel_epi (baseHom f ◁ ((Oriented.CobBicat.companions 1).unitIso (base b)).hom)).1 ?_
  refine Eq.trans ?_ ((Oriented.CobBicat.companions 1).cell_idCore (baseHom f)).symm
  simp [idNat]
  erw [Bicategory.whiskerLeft_hom_inv_assoc]
  rfl

theorem isStructuralIso_overCell (hP : IsClosedCompanion O T P) {f : a ⟶ b} {g : a' ⟶ b'}
    {φ : TightMap a.as a'.as} {ψ : TightMap b.as b'.as}
    {p : (baseHom f).carrier → (baseHom g).carrier} (h : IsOverMap T P φ ψ p) :
    IsStructuralIso P (overCell hP h) :=
  isStructuralIso_liftIso hP.toIsClosedStructural _ h.choose_spec

variable {a'' b'' c c' : SigCat hO}

/-- Maps over diffeomorphisms compose. -/
theorem isOverMap_comp (hP : IsClosedCompanion O T P) {f : a ⟶ b} {g : a' ⟶ b'} {h : a'' ⟶ b''}
    {φ : TightMap a.as a'.as} {ψ : TightMap b.as b'.as} {φ' : TightMap a'.as a''.as}
    {ψ' : TightMap b'.as b''.as} {p : (baseHom f).carrier → (baseHom g).carrier}
    {q : (baseHom g).carrier → (baseHom h).carrier} (hp : IsOverMap T P φ ψ p)
    (hq : IsOverMap T P φ' ψ' q) : IsOverMap T P (φ.trans φ') (ψ.trans ψ') (q ∘ p) := by
  have s := hP.toIsClosedStructural
  refine isOverMap_of_iso hP
    ((Oriented.CobBicat.companions 1).isOver_transCore hp.choose hq.choose)
    (whiskerLeftIso f (compCell hP ψ ψ').symm ≪≫ pasteNat (overCell hP hp) (overCell hP hq) ≪≫
      whiskerRightIso (compCell hP φ φ') h)
    (.trans s (.whiskerLeft s f (.symm s (isStructuralIso_liftIso s _ _)))
      (.trans s (.trans s (.symm s (.associator s _ _ _))
        (.trans s (.whiskerRight s (isStructuralIso_overCell hP hp) _)
          (.trans s (.associator s _ _ _)
            (.trans s (.whiskerLeft s _ (isStructuralIso_overCell hP hq))
              (.symm s (.associator s _ _ _))))))
        (.whiskerRight s (isStructuralIso_liftIso s _ _) h))) ?_
  refine (cancel_epi (baseHom f ◁
    ((Oriented.CobBicat.companions 1).compIso (baseTight ψ) (baseTight ψ')).hom)).1 ?_
  refine Eq.trans ?_
    ((Oriented.CobBicat.companions 1).cell_transCore hp.choose hq.choose).symm
  simp [pasteNat]
  erw [Bicategory.whiskerLeft_hom_inv_assoc]
  rfl

/-- Maps over diffeomorphisms glue. -/
theorem isOverMap_glue (hP : IsClosedCompanion O T P) {f : a ⟶ b} {g : b ⟶ c} {f' : a' ⟶ b'}
    {g' : b' ⟶ c'} {φ : TightMap a.as a'.as} {ψ : TightMap b.as b'.as}
    {χ : TightMap c.as c'.as} {p : (baseHom f).carrier → (baseHom f').carrier}
    {q : (baseHom g).carrier → (baseHom g').carrier} (hp : IsOverMap T P φ ψ p)
    (hq : IsOverMap T P ψ χ q) :
    IsOverMap T P (f := f ≫ g) (g := f' ≫ g') φ χ (mapGlue p q) := by
  have s := hP.toIsClosedStructural
  refine isOverMap_of_iso hP
    ((Oriented.CobBicat.companions 1).isOver_glueCore hp.choose hq.choose)
    (α_ f g _ ≪≫ whiskerLeftIso f (overCell hP hq) ≪≫ (α_ f _ g').symm ≪≫
      whiskerRightIso (overCell hP hp) g' ≪≫ α_ _ f' g')
    (.trans s (.associator s _ _ _)
      (.trans s (.whiskerLeft s _ (isStructuralIso_overCell hP hq))
        (.trans s (.symm s (.associator s _ _ _))
          (.trans s (.whiskerRight s (isStructuralIso_overCell hP hp) _)
            (.associator s _ _ _))))) ?_
  refine Eq.trans ?_ ((Oriented.CobBicat.companions 1).cell_glueCore hp.choose hq.choose).symm
  simp
  rfl

/-- The cylinder of a diffeomorphism lies over it. -/
theorem isOverMap_cylinder (hP : IsClosedCompanion O T P) (φ : TightMap a.as a'.as) :
    IsOverMap T P (f := 𝟙 a) (g := 𝟙 a') φ φ (cylinderCongrDiffeomorph φ.under.1) := by
  have s := hP.toIsClosedStructural
  refine isOverMap_of_iso hP ((Oriented.CobBicat.companions 1).isOver_unitCore (baseTight φ))
    (λ_ (companionHom T φ) ≪≫ (ρ_ (companionHom T φ)).symm)
    (.trans s (.leftUnitor s _) (.symm s (.rightUnitor s _))) ?_
  refine Eq.trans ?_ ((Oriented.CobBicat.companions 1).cell_unitCore (baseTight φ)).symm
  simp
  rfl

/-- The 2-morphism between equal 1-morphisms is structural. -/
theorem structural_eqToHom (s : IsClosedStructural O P) {f g : a ⟶ b} (h : f = g) :
    @P a.as b.as f g (eqToHom h) :=
  (IsStructuralIso.eqToIso s h).1

/-- The companion system of the cells with bounding manifolds. -/
def companions (hP : IsClosedCompanion O T P) : Companions.{0, 0} (SigCat hO) where
  Tight a b := TightMap a.as b.as
  refl a := TightMap.refl a.as
  trans φ ψ := φ.trans ψ
  refl_trans := TightMap.refl_trans
  trans_refl := TightMap.trans_refl
  trans_assoc := TightMap.trans_assoc
  companion φ := companionHom T φ
  unitIso := unitCell hP
  compIso := compCell hP
  compIso_assoc φ ψ χ := by
    have s := hP.toIsClosedStructural
    refine IsStructuralIso.hom_ext s
      (s.vcomp (s.assocHom _ _ _) (s.vcomp (s.hcomp (s.idCell _) (hP.comp ψ χ).1)
        (hP.comp φ _).1))
      (s.vcomp (s.hcomp (hP.comp φ ψ).1 (s.idCell _))
        (s.vcomp (hP.comp _ χ).1 (structural_eqToHom s _))) ?_
    simp
    exact (Oriented.CobBicat.companions 1).compIso_assoc (baseTight φ) (baseTight ψ) (baseTight χ)
  unitIso_left φ := by
    have s := hP.toIsClosedStructural
    refine IsStructuralIso.hom_ext s (s.leftHom _)
      (s.vcomp (s.hcomp (hP.unit _).1 (s.idCell _))
        (s.vcomp (hP.comp _ φ).1 (structural_eqToHom s _))) ?_
    simp
    exact (Oriented.CobBicat.companions 1).unitIso_left (baseTight φ)
  unitIso_right φ := by
    have s := hP.toIsClosedStructural
    refine IsStructuralIso.hom_ext s (s.rightHom _)
      (s.vcomp (s.hcomp (s.idCell _) (hP.unit _).1)
        (s.vcomp (hP.comp φ _).1 (structural_eqToHom s _))) ?_
    simp
    exact (Oriented.CobBicat.companions 1).unitIso_right (baseTight φ)
  Core f g := (baseHom f).carrier → (baseHom g).carrier
  IsOver φ ψ p := IsOverMap T P φ ψ p
  cell _ _ _ h := overCell hP h
  idCore _ := id
  isOver_idCore := isOverMap_id hP
  cell_idCore f := by
    have s := hP.toIsClosedStructural
    refine IsStructuralIso.hom_ext s
      (s.vcomp (s.hcomp (s.idCell _) (hP.unit _).1)
        (isStructuralIso_overCell hP (isOverMap_id hP f)).1)
      (s.vcomp (s.vcomp (s.rightHom f) (s.leftInv f)) (s.hcomp (hP.unit _).1 (s.idCell _))) ?_
    simp [idNat]
    exact ((Oriented.CobBicat.companions 1).cell_idCore (baseHom f)).trans
      (by simp [idNat]; rfl)
  transCore p q := q ∘ p
  isOver_transCore := isOverMap_comp hP
  cell_transCore {a b a' b' a'' b''} {f g h} {φ ψ φ' ψ' p q} hp hq := by
    have s := hP.toIsClosedStructural
    refine IsStructuralIso.hom_ext s
      (s.vcomp (s.hcomp (s.idCell _) (hP.comp ψ ψ').1)
        (isStructuralIso_overCell hP (isOverMap_comp hP hp hq)).1)
      (s.vcomp (IsStructuralIso.trans s (.symm s (.associator s _ _ _))
        (.trans s (.whiskerRight s (isStructuralIso_overCell hP hp) _)
          (.trans s (.associator s _ _ _)
            (.trans s (.whiskerLeft s _ (isStructuralIso_overCell hP hq))
              (.symm s (.associator s _ _ _)))))).1 (s.hcomp (hP.comp φ φ').1 (s.idCell _))) ?_
    simp [pasteNat]
    exact ((Oriented.CobBicat.companions 1).cell_transCore hp.choose hq.choose).trans
      (by simp [pasteNat]; rfl)
  glueCore p q := mapGlue p q
  isOver_glueCore := isOverMap_glue hP
  cell_glueCore {a b c a' b' c'} {f g f' g'} {φ ψ χ p q} hp hq := by
    have s := hP.toIsClosedStructural
    refine IsStructuralIso.hom_ext s
      (isStructuralIso_overCell hP (isOverMap_glue hP hp hq)).1
      (s.vcomp (s.assocHom _ _ _) (s.vcomp (s.hcomp (s.idCell _)
        (isStructuralIso_overCell hP hq).1) (s.vcomp (s.assocInv _ _ _)
          (s.vcomp (s.hcomp (isStructuralIso_overCell hP hp).1 (s.idCell _))
            (s.assocHom _ _ _))))) ?_
    simp
    exact (Oriented.CobBicat.companions 1).cell_glueCore hp.choose hq.choose
  unitCore _ _ φ := cylinderCongrDiffeomorph φ.under.1
  isOver_unitCore := isOverMap_cylinder hP
  cell_unitCore φ := by
    have s := hP.toIsClosedStructural
    refine IsStructuralIso.hom_ext s (isStructuralIso_overCell hP (isOverMap_cylinder hP φ)).1
      (s.vcomp (s.leftHom _) (s.rightInv _)) ?_
    simp
    exact (Oriented.CobBicat.companions 1).cell_unitCore (baseTight φ)

end BordismPresentation.Signature

end
