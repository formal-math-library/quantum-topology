/-
The 2-category of additive categories, and its direct sums.
-/
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.CategoryTheory.Products.Basic

/-!
# Additive categories form a locally additive 2-category with direct sums

The objects are the additive categories: the preadditive categories that have a zero object and
a direct sum of any two objects.  The 1-morphisms are the additive functors and the 2-morphisms
are the natural transformations, which can be added.  Each category of 1-morphisms is additive,
with direct sums of functors formed objectwise, and both whiskerings are additive.

The product `C × D` of two additive categories is their direct sum in the 2-categorical sense:
the inclusions are `X ↦ (X, 0)` and `Y ↦ (0, Y)`, the projections are the two projections, and
the identity functor of `C × D` is the direct sum of the two functors `(X, Y) ↦ (X, 0)` and
`(X, Y) ↦ (0, Y)`.

## Main definitions and results

* `Canon.AdditiveCategoryModel.AddCat`: the objects, with the bicategory structure.
* `Canon.AdditiveCategoryModel.AddCat.hasFiniteBiproducts_hom`, `AddCat.whiskerLeft_add`,
  `AddCat.add_whiskerRight`: the 2-category is locally additive.
* `Canon.AdditiveCategoryModel.AddCat.prod`, `AddCat.inl`, `AddCat.inr`, `AddCat.fst`,
  `AddCat.snd`: the product with its inclusions and projections.
* `Canon.AdditiveCategoryModel.AddCat.inlFstIso`, `AddCat.inrSndIso`, `AddCat.isZero_inl_snd`,
  `AddCat.isZero_inr_fst`, `AddCat.idBicone`, `AddCat.idBiconeIsBilimit`: the three requirements
  on a direct sum.
* `Canon.AdditiveCategoryModel.AddCat.vect`, `Canon.AdditiveCategoryModel.AddCat.trivial`: the
  category of finite-dimensional rational vector spaces, which is not a zero object, and the
  category of modules over the zero ring, which is one.
-/

open CategoryTheory Limits Bicategory

namespace Canon.AdditiveCategoryModel

/-- An additive category, in fixed universes: a preadditive category with a zero object and
binary direct sums. -/
structure AddCat : Type 2 where
  /-- The type of objects. -/
  carrier : Type 1
  /-- The category structure. -/
  [category : Category.{0} carrier]
  /-- The abelian groups of morphisms. -/
  [preadditive : Preadditive carrier]
  /-- There is a zero object. -/
  [hasZeroObject : HasZeroObject carrier]
  /-- Any two objects have a direct sum. -/
  [hasBinaryBiproducts : HasBinaryBiproducts carrier]

namespace AddCat

/-- The category structure of an additive category. -/
instance instCategory (C : AddCat) : Category.{0} C.carrier := C.category

/-- The abelian groups of morphisms of an additive category. -/
instance instPreadditive (C : AddCat) : Preadditive C.carrier := C.preadditive

/-- The zero object of an additive category. -/
instance instHasZeroObject (C : AddCat) : HasZeroObject C.carrier := C.hasZeroObject

/-- The binary direct sums of an additive category. -/
instance instHasBinaryBiproducts (C : AddCat) : HasBinaryBiproducts C.carrier :=
  C.hasBinaryBiproducts

/-- The 2-category of additive categories: the 1-morphisms are the additive functors, composed
in the usual way, and the 2-morphisms are the natural transformations. -/
instance instBicategory : Bicategory.{1, 1} AddCat where
  Hom C D := C.carrier ⥤+ D.carrier
  id C := AdditiveFunctor.of (𝟭 C.carrier)
  comp F G := AdditiveFunctor.of (F.obj ⋙ G.obj)
  homCategory _ _ := inferInstance
  whiskerLeft F _ _ η := ObjectProperty.homMk (Functor.whiskerLeft F.obj η.hom)
  whiskerRight η H := ObjectProperty.homMk (Functor.whiskerRight η.hom H.obj)
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id _ _ := by ext; rfl
  whiskerLeft_comp _ _ _ _ _ _ := by ext; rfl
  id_whiskerLeft _ := by ext; exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  comp_whiskerLeft _ _ _ _ _ := by ext; exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  id_whiskerRight _ g := by ext; exact g.obj.map_id _
  comp_whiskerRight _ _ i := by ext; exact i.obj.map_comp _ _
  whiskerRight_id _ := by ext; exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  whiskerRight_comp _ _ _ := by ext; exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  whisker_assoc _ _ _ _ _ := by ext; exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  whisker_exchange η θ := by ext x; exact (θ.hom.naturality (η.hom.app x)).symm
  pentagon _ _ _ i := by ext; exact (congrArg (· ≫ _) (i.obj.map_id _)).trans (Category.id_comp _)
  triangle _ g := by ext; exact (Category.id_comp _).trans (g.obj.map_id _).symm

/-- The natural transformations between two additive functors form an abelian group, and the
composition of natural transformations is additive. -/
instance instPreadditiveHom (C D : AddCat) : Preadditive (C ⟶ D) :=
  inferInstanceAs (Preadditive (C.carrier ⥤+ D.carrier))

/-- Two 2-morphisms with the same components are equal. -/
theorem hom₂_ext {C D : AddCat} {F G : C ⟶ D} {η θ : F ⟶ G}
    (h : ∀ X : C.carrier, η.hom.app X = θ.hom.app X) : η = θ :=
  ObjectProperty.hom_ext _ (NatTrans.ext (funext h))

/-- The components of a composite of 2-morphisms. -/
@[simp] theorem comp_app {C D : AddCat} {F G H : C ⟶ D} (η : F ⟶ G) (θ : G ⟶ H)
    (X : C.carrier) : (η ≫ θ).hom.app X = η.hom.app X ≫ θ.hom.app X := rfl

/-- The components of a sum of 2-morphisms. -/
@[simp] theorem add_app {C D : AddCat} {F G : C ⟶ D} (η θ : F ⟶ G) (X : C.carrier) :
    (η + θ).hom.app X = η.hom.app X + θ.hom.app X := rfl

/-- The components of an identity 2-morphism. -/
@[simp] theorem id_app {C D : AddCat} (F : C ⟶ D) (X : C.carrier) :
    (𝟙 F : F ⟶ F).hom.app X = 𝟙 (F.obj.obj X) := rfl

/-- The components of the zero 2-morphism. -/
@[simp] theorem zero_app {C D : AddCat} (F G : C ⟶ D) (X : C.carrier) :
    (0 : F ⟶ G).hom.app X = 0 := rfl

/-- Whiskering on the left with an additive functor is additive. -/
theorem whiskerLeft_add {C D E : AddCat} (F : C ⟶ D) {G H : D ⟶ E} (η θ : G ⟶ H) :
    F ◁ (η + θ) = F ◁ η + F ◁ θ :=
  hom₂_ext fun _ => rfl

/-- Whiskering on the right with an additive functor is additive. -/
theorem add_whiskerRight {C D E : AddCat} {F G : C ⟶ D} (η θ : F ⟶ G) (H : D ⟶ E) :
    (η + θ) ▷ H = η ▷ H + θ ▷ H :=
  hom₂_ext fun _ => H.obj.map_add

/-- An additive functor all of whose values are zero objects is a zero object of the category
of additive functors. -/
theorem isZero_of_forall_isZero {C D : AddCat} (F : C ⟶ D) (h : ∀ X, IsZero (F.obj.obj X)) :
    IsZero F :=
  (IsZero.iff_id_eq_zero F).2 (hom₂_ext fun X => (h X).eq_of_src _ _)

/-- The values of an additive functor that is a zero object of the category of additive
functors are zero objects. -/
theorem isZero_obj_of_isZero {C D : AddCat} {F : C ⟶ D} (h : IsZero F) (X : C.carrier) :
    IsZero (F.obj.obj X) :=
  (IsZero.iff_id_eq_zero _).2
    (congrArg (fun η : F ⟶ F => η.hom.app X) ((IsZero.iff_id_eq_zero F).1 h))

section Hom

open ZeroObject

variable (C D : AddCat)

/-- The functor with value the zero object, as a 1-morphism. -/
noncomputable def zeroHom : C ⟶ D :=
  haveI : ((Functor.const C.carrier).obj (0 : D.carrier)).Additive := ⟨fun {_ _} {_ _} =>
    (isZero_zero D.carrier).eq_of_src _ _⟩
  AdditiveFunctor.of ((Functor.const C.carrier).obj (0 : D.carrier))

/-- The functor with value the zero object is a zero object of the category of additive
functors. -/
theorem isZero_zeroHom : IsZero (zeroHom C D) :=
  isZero_of_forall_isZero _ fun _ => isZero_zero _

/-- The category of additive functors between two additive categories has a zero object. -/
theorem hasZeroObject_hom : HasZeroObject (C ⟶ D) :=
  ⟨⟨zeroHom C D, isZero_zeroHom C D⟩⟩

variable {C D}

/-- The objectwise direct sum of two additive functors. -/
noncomputable def sumHom (F G : C ⟶ D) : C ⟶ D :=
  letI S : C.carrier ⥤ D.carrier :=
    { obj := fun X => F.obj.obj X ⊞ G.obj.obj X
      map := fun f => biprod.map (F.obj.map f) (G.obj.map f) }
  haveI : S.Additive := ⟨fun {_ _} {f g} => by
    change biprod.map (F.obj.map (f + g)) (G.obj.map (f + g)) =
      biprod.map (F.obj.map f) (G.obj.map f) + biprod.map (F.obj.map g) (G.obj.map g)
    ext <;> simp [Functor.map_add]⟩
  AdditiveFunctor.of S

/-- The objectwise direct sum of two additive functors, with its projections and inclusions. -/
noncomputable def sumBicone (F G : C ⟶ D) : BinaryBicone F G where
  pt := sumHom F G
  fst := ObjectProperty.homMk
    { app := fun _ => biprod.fst
      naturality := fun _ _ _ => biprod.map_fst _ _ }
  snd := ObjectProperty.homMk
    { app := fun _ => biprod.snd
      naturality := fun _ _ _ => biprod.map_snd _ _ }
  inl := ObjectProperty.homMk
    { app := fun _ => biprod.inl
      naturality := fun _ _ _ => (biprod.inl_map _ _).symm }
  inr := ObjectProperty.homMk
    { app := fun _ => biprod.inr
      naturality := fun _ _ _ => (biprod.inr_map _ _).symm }
  inl_fst := hom₂_ext fun _ => biprod.inl_fst
  inl_snd := hom₂_ext fun _ => biprod.inl_snd
  inr_fst := hom₂_ext fun _ => biprod.inr_fst
  inr_snd := hom₂_ext fun _ => biprod.inr_snd

/-- The objectwise direct sum of two additive functors is their direct sum in the category of
additive functors. -/
noncomputable def sumBiconeIsBilimit (F G : C ⟶ D) : (sumBicone F G).IsBilimit :=
  isBinaryBilimitOfTotal _ (hom₂_ext fun _ => biprod.total)

variable (C D)

/-- The category of additive functors between two additive categories has a direct sum of any
two objects. -/
theorem hasBinaryBiproducts_hom : HasBinaryBiproducts (C ⟶ D) :=
  ⟨fun F G => HasBinaryBiproduct.mk ⟨sumBicone F G, sumBiconeIsBilimit F G⟩⟩

/-- The category of additive functors between two additive categories has finite direct
sums. -/
theorem hasFiniteBiproducts_hom : HasFiniteBiproducts (C ⟶ D) := by
  have := hasZeroObject_hom C D
  have := hasBinaryBiproducts_hom C D
  have : HasFiniteProducts (C ⟶ D) := hasFiniteProducts_of_has_binary_and_terminal
  exact HasFiniteBiproducts.of_hasFiniteProducts

end Hom

section Prod

variable (C D : AddCat)

/-- The product of two preadditive categories is preadditive: morphisms are added in each
coordinate. -/
abbrev prodPreadditive : Preadditive (C.carrier × D.carrier) where
  homGroup X Y := inferInstanceAs (AddCommGroup ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))
  add_comp _ _ _ f f' g := Prod.ext (Preadditive.add_comp _ _ _ f.1 f'.1 g.1)
    (Preadditive.add_comp _ _ _ f.2 f'.2 g.2)
  comp_add _ _ _ f g g' := Prod.ext (Preadditive.comp_add _ _ _ f.1 g.1 g'.1)
    (Preadditive.comp_add _ _ _ f.2 g.2 g'.2)

attribute [local instance] prodPreadditive

open ZeroObject

/-- The product of two categories with zero objects has a zero object. -/
theorem prodHasZeroObject : HasZeroObject (C.carrier × D.carrier) :=
  ⟨⟨((0 : C.carrier), (0 : D.carrier)), (IsZero.iff_id_eq_zero _).2
    (Prod.ext ((isZero_zero C.carrier).eq_of_src _ _) ((isZero_zero D.carrier).eq_of_src _ _))⟩⟩

/-- The product of two additive categories has a direct sum of any two objects, formed in each
coordinate. -/
theorem prodHasBinaryBiproducts : HasBinaryBiproducts (C.carrier × D.carrier) :=
  ⟨fun X Y => HasBinaryBiproduct.mk
    ⟨{  pt := (X.1 ⊞ Y.1, X.2 ⊞ Y.2)
        fst := (biprod.fst, biprod.fst)
        snd := (biprod.snd, biprod.snd)
        inl := (biprod.inl, biprod.inl)
        inr := (biprod.inr, biprod.inr)
        inl_fst := Prod.ext biprod.inl_fst biprod.inl_fst
        inl_snd := Prod.ext biprod.inl_snd biprod.inl_snd
        inr_fst := Prod.ext biprod.inr_fst biprod.inr_fst
        inr_snd := Prod.ext biprod.inr_snd biprod.inr_snd },
      isBinaryBilimitOfTotal _ (Prod.ext biprod.total biprod.total)⟩⟩

/-- The product of two additive categories. -/
abbrev prod : AddCat where
  carrier := C.carrier × D.carrier
  preadditive := prodPreadditive C D
  hasZeroObject := prodHasZeroObject C D
  hasBinaryBiproducts := prodHasBinaryBiproducts C D

/-- The inclusion `X ↦ (X, 0)` of the first factor into the product. -/
noncomputable def inl : C ⟶ prod C D :=
  letI F : C.carrier ⥤ C.carrier × D.carrier :=
    { obj := fun X => (X, 0)
      map := fun f => (f, 0)
      map_id := fun _ => Prod.ext rfl ((isZero_zero D.carrier).eq_of_src _ _)
      map_comp := fun _ _ => Prod.ext rfl ((isZero_zero D.carrier).eq_of_src _ _) }
  haveI : F.Additive := ⟨Prod.ext rfl ((isZero_zero D.carrier).eq_of_src _ _)⟩
  AdditiveFunctor.of F

/-- The inclusion `Y ↦ (0, Y)` of the second factor into the product. -/
noncomputable def inr : D ⟶ prod C D :=
  letI F : D.carrier ⥤ C.carrier × D.carrier :=
    { obj := fun Y => (0, Y)
      map := fun f => (0, f)
      map_id := fun _ => Prod.ext ((isZero_zero C.carrier).eq_of_src _ _) rfl
      map_comp := fun _ _ => Prod.ext ((isZero_zero C.carrier).eq_of_src _ _) rfl }
  haveI : F.Additive := ⟨Prod.ext ((isZero_zero C.carrier).eq_of_src _ _) rfl⟩
  AdditiveFunctor.of F

/-- The projection of the product onto its first factor. -/
def fst : prod C D ⟶ C :=
  haveI : (CategoryTheory.Prod.fst C.carrier D.carrier).Additive := ⟨rfl⟩
  AdditiveFunctor.of (CategoryTheory.Prod.fst C.carrier D.carrier)

/-- The projection of the product onto its second factor. -/
def snd : prod C D ⟶ D :=
  haveI : (CategoryTheory.Prod.snd C.carrier D.carrier).Additive := ⟨rfl⟩
  AdditiveFunctor.of (CategoryTheory.Prod.snd C.carrier D.carrier)

/-- The first inclusion followed by the first projection is the identity. -/
noncomputable def inlFstIso : inl C D ≫ fst C D ≅ 𝟙 C :=
  ObjectProperty.isoMk _ (Iso.refl _)

/-- The second inclusion followed by the second projection is the identity. -/
noncomputable def inrSndIso : inr C D ≫ snd C D ≅ 𝟙 D :=
  ObjectProperty.isoMk _ (Iso.refl _)

/-- The first inclusion followed by the second projection is a zero 1-morphism: all of its
values are zero objects. -/
theorem isZero_inl_snd : IsZero (inl C D ≫ snd C D) :=
  isZero_of_forall_isZero _ fun _ => isZero_zero _

/-- The second inclusion followed by the first projection is a zero 1-morphism. -/
theorem isZero_inr_fst : IsZero (inr C D ≫ fst C D) :=
  isZero_of_forall_isZero _ fun _ => isZero_zero _

/-- The identity functor of the product with its projections onto, and inclusions of, the
functors `(X, Y) ↦ (X, 0)` and `(X, Y) ↦ (0, Y)`. -/
noncomputable def idBicone : BinaryBicone (fst C D ≫ inl C D) (snd C D ≫ inr C D) where
  pt := 𝟙 (prod C D)
  fst := ObjectProperty.homMk
    { app := fun X => ((𝟙 X.1, 0) : X ⟶ (X.1, 0))
      naturality := fun _ _ _ => Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
        (comp_zero.trans zero_comp.symm) }
  snd := ObjectProperty.homMk
    { app := fun X => ((0, 𝟙 X.2) : X ⟶ (0, X.2))
      naturality := fun _ _ _ => Prod.ext (comp_zero.trans zero_comp.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm) }
  inl := ObjectProperty.homMk
    { app := fun X => ((𝟙 X.1, 0) : (X.1, 0) ⟶ X)
      naturality := fun _ _ _ => Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
        (zero_comp.trans zero_comp.symm) }
  inr := ObjectProperty.homMk
    { app := fun X => ((0, 𝟙 X.2) : (0, X.2) ⟶ X)
      naturality := fun _ _ _ => Prod.ext (zero_comp.trans zero_comp.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm) }
  inl_fst := hom₂_ext fun _ => Prod.ext (Category.comp_id _) ((isZero_zero _).eq_of_src _ _)
  inl_snd := hom₂_ext fun _ => Prod.ext comp_zero zero_comp
  inr_fst := hom₂_ext fun _ => Prod.ext zero_comp comp_zero
  inr_snd := hom₂_ext fun _ => Prod.ext ((isZero_zero _).eq_of_src _ _) (Category.comp_id _)

/-- The identity functor of the product is the direct sum of the functors `(X, Y) ↦ (X, 0)`
and `(X, Y) ↦ (0, Y)`. -/
noncomputable def idBiconeIsBilimit : (idBicone C D).IsBilimit :=
  isBinaryBilimitOfTotal _ (hom₂_ext fun X => by
    refine Prod.ext ?_ ?_
    · change 𝟙 X.1 ≫ 𝟙 X.1 + (0 : X.1 ⟶ 0) ≫ (0 : 0 ⟶ X.1) = 𝟙 X.1
      rw [Category.comp_id, comp_zero, add_zero]
    · change (0 : X.2 ⟶ 0) ≫ (0 : 0 ⟶ X.2) + 𝟙 X.2 ≫ 𝟙 X.2 = 𝟙 X.2
      rw [Category.comp_id, comp_zero, zero_add])

end Prod

section Examples

/-- The additive category of finite-dimensional rational vector spaces. -/
abbrev vect : AddCat := ⟨FGModuleCat.{0} ℚ⟩

/-- The additive category of modules over the zero ring, all of whose objects are zero. -/
abbrev trivial : AddCat := ⟨ModuleCat.{0} PUnit.{1}⟩

/-- Every object of the category of modules over the zero ring is a zero object. -/
theorem isZero_trivial (X : trivial.carrier) : IsZero X :=
  haveI : Subsingleton X := Module.subsingleton PUnit.{1} X
  ModuleCat.isZero_of_subsingleton X

/-- An additive functor into the category of modules over the zero ring is a zero
1-morphism. -/
theorem isZero_of_trivial_right {C : AddCat} (F : C ⟶ trivial) : IsZero F :=
  isZero_of_forall_isZero F fun _ => isZero_trivial _

/-- An additive functor out of the category of modules over the zero ring is a zero
1-morphism. -/
theorem isZero_of_trivial_left {D : AddCat} (F : trivial ⟶ D) : IsZero F :=
  isZero_of_forall_isZero F fun X => F.obj.map_isZero (isZero_trivial X)

/-- The identity functor of the category of finite-dimensional rational vector spaces is not a
zero 1-morphism: its value at the line is not zero. -/
theorem not_isZero_id_vect : ¬IsZero (𝟙 vect) := fun h => by
  have h1 : IsZero (FGModuleCat.of ℚ ℚ) := isZero_obj_of_isZero h (FGModuleCat.of ℚ ℚ)
  have h2 : (𝟙 (FGModuleCat.of ℚ ℚ)) = 0 := (IsZero.iff_id_eq_zero _).1 h1
  have h3 := congrArg (fun f : FGModuleCat.of ℚ ℚ ⟶ FGModuleCat.of ℚ ℚ => f.hom.hom (1 : ℚ)) h2
  exact one_ne_zero h3

end Examples

end AddCat

end Canon.AdditiveCategoryModel
