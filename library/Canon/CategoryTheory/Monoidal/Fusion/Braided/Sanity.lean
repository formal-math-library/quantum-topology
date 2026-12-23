import Canon.CategoryTheory.Monoidal.Fusion.Braided
import Canon.CategoryTheory.Monoidal.Fusion.Braided.Widening.FurtherChecks
import Canon.Lemmas.TensorCat.Centralizer
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.PointedMonodromy
import Canon.TensorCat.Centralizer.Sanity
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Group.Int.Units
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.EssentialImage
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Tests for transparent objects and the Müger centre

`BraidedCategory.IsTransparent X` says that the double braiding of `X` with every object is an
identity, and `BraidedCategory.MugerCenter C` is the full subcategory of the transparent objects
of `C`, with the tensor product and the braiding of `C`.

The tests are of three kinds.

* General properties: the transparent objects contain the unit and are closed under tensor
  products, isomorphisms, retracts, duals, finite direct sums and, in a rigid category,
  subobjects, so that the full subcategory on them is the subcategory that they generate; the
  Müger centre is symmetric, it is its own Müger centre, and it is all of `C` exactly when `C` is
  symmetric.
* Agreement with the centralizer of the class of all objects, `TensorCat.mugerCenter`, which has
  its own tests.
* Values: the pointed braided category of a bicharacter `b`, where an object of degree `g` is
  transparent exactly when `b g h * b h g = 1` for every `h`; the toric code, where only the
  unit is transparent although every charge has trivial double braiding with itself; super
  vector spaces, where every object is transparent and the fermion is not the unit; the product
  of the two, whose Müger centre consists of the unit and the fermion; the Drinfeld centre of
  the vector spaces graded by a group of order two, a braided fusion category with direct sums;
  and finite-dimensional vector spaces.
-/

namespace CategoryTheory

namespace FusionBraidedSanity

open MonoidalCategory Limits BraidedCategory

universe w v v₂ u u₂

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-! ### Transparent objects -/

/-- The unit object is transparent. -/
theorem isTransparent_tensorUnit : IsTransparent (𝟙_ C) := fun Y => by
  rw [braiding_tensorUnit_left, braiding_tensorUnit_right]
  simp

/-- The tensor product of two transparent objects is transparent. -/
theorem isTransparent_tensor {X X' : C} (hX : IsTransparent X) (hX' : IsTransparent X') :
    IsTransparent (X ⊗ X') := fun Y => by
  rw [braiding_tensor_left_hom, braiding_tensor_right_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, hX Y, id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc,
    ← whiskerLeft_comp_assoc, hX' Y, whiskerLeft_id, Category.id_comp, Iso.hom_inv_id]

/-- The class of transparent objects is closed under tensor products. -/
theorem mugerCenter_tensor {X X' : C} (hX : mugerCenter C X) (hX' : mugerCenter C X') :
    mugerCenter C (X ⊗ X') :=
  isTransparent_tensor hX hX'

/-- An object is transparent exactly when it and every object centralize each other. -/
theorem isTransparent_iff_centralize (X : C) :
    IsTransparent X ↔ ∀ Y : C, TensorCat.Centralize X Y :=
  Iff.rfl

/-- The transparent objects are the objects of the centralizer of the class of all objects. -/
theorem isTransparent_iff_centralizer_top (X : C) :
    IsTransparent X ↔ TensorCat.mugerCenter C X :=
  (isTransparent_iff_centralize X).trans (TensorCat.mugerCenter_iff C).symm

/-- The class of objects of the Müger centre is the centralizer of the class of all objects. -/
theorem mugerCenter_eq_centralizer_top :
    BraidedCategory.mugerCenter C = TensorCat.mugerCenter C := by
  ext X
  exact isTransparent_iff_centralizer_top X

/-- An object is transparent exactly when its braiding with every object is the inverse of the
braiding in the other order. -/
theorem isTransparent_iff_braiding_eq_inv (X : C) :
    IsTransparent X ↔ ∀ Y : C, (β_ Y X).hom = (β_ X Y).inv :=
  (isTransparent_iff_centralize X).trans
    (forall_congr' fun _ =>
      ⟨TensorCat.Centralize.braiding_hom_eq_inv, TensorCat.centralize_of_braiding_hom_eq_inv⟩)

/-- Transparency may be tested with the double braiding taken in the other order. -/
theorem isTransparent_iff_doubleBraiding_swap (X : C) :
    IsTransparent X ↔ ∀ Y : C, (β_ Y X).hom ≫ (β_ X Y).hom = 𝟙 (Y ⊗ X) :=
  isTransparent_iff_swap

/-- Transparency is invariant under isomorphisms. -/
theorem isTransparent_iso {X X' : C} (e : X ≅ X') : IsTransparent X ↔ IsTransparent X' :=
  isTransparent_iff_of_iso e

/-- A retract of a transparent object is transparent. -/
theorem isTransparent_retract {X X' : C} (r : Retract X' X) (hX : IsTransparent X) :
    IsTransparent X' :=
  isTransparent_of_retract r hX

/-- An object is transparent exactly when a dual of it is. -/
theorem isTransparent_dual (X X' : C) [ExactPairing X X'] :
    IsTransparent X ↔ IsTransparent X' :=
  ⟨isTransparent_of_exactPairing, isTransparent_of_exactPairing'⟩

/-- A finite direct sum is transparent exactly when every summand is. -/
theorem isTransparent_biproduct_iff [Preadditive C] [MonoidalPreadditive C] {J : Type}
    [Fintype J] {f : J → C} (b : Bicone f) (hb : b.IsBilimit) :
    IsTransparent b.pt ↔ ∀ j, IsTransparent (f j) :=
  ⟨fun h j Y => TensorCat.Centralize.of_bicone_pt (h Y) j,
    fun h Y => TensorCat.Centralize.of_isBilimit hb fun j => h j Y⟩

/-- A subobject of a transparent object is transparent, provided that tensoring with any
object preserves the monomorphism. -/
theorem isTransparent_of_mono {A X : C} (i : A ⟶ X) (hi : ∀ Y : C, Mono (i ▷ Y))
    (hX : IsTransparent X) : IsTransparent A := fun Y => by
  have := hi Y
  rw [← cancel_mono (i ▷ Y), Category.assoc, ← braiding_naturality_right,
    ← braiding_naturality_left_assoc, hX Y, Category.comp_id, Category.id_comp]

/-- In a rigid braided category, every subobject of a transparent object is transparent. -/
theorem isTransparent_of_mono_of_rigid [RigidCategory C] {A X : C} (i : A ⟶ X) [Mono i]
    (hX : IsTransparent X) : IsTransparent A := by
  refine isTransparent_of_mono i (fun Y => ?_) hX
  have : PreservesLimitsOfSize.{0, 0} (tensorRight Y) :=
    (tensorRightAdjunction (ᘁY) Y).rightAdjoint_preservesLimits
  exact (tensorRight Y).map_mono i

/-- In a symmetric monoidal category every object is transparent. -/
theorem isTransparent_of_symmetric {D : Type u} [Category.{v} D] [MonoidalCategory D]
    [SymmetricCategory D] (X : D) : IsTransparent X :=
  fun Y => SymmetricCategory.symmetry X Y

/-- Every object is transparent exactly when the braiding is symmetric. -/
theorem forall_isTransparent_iff_symmetric :
    (∀ X : C, IsTransparent X) ↔ ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) :=
  Iff.rfl

/-- An essentially surjective braided functor carries transparent objects to transparent
objects. -/
theorem isTransparent_map_of_essSurj {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
    [BraidedCategory D] (F : C ⥤ D) [F.Braided] [F.EssSurj] {X : C} (hX : IsTransparent X) :
    IsTransparent (F.obj X) :=
  (isTransparent_iff_centralizer_top _).2
    (TensorCat.mugerCenter_map_of_essSurj F ((isTransparent_iff_centralizer_top X).1 hX))

/-- A faithful braided functor reflects transparency. -/
theorem isTransparent_of_map {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
    [BraidedCategory D] (F : C ⥤ D) [F.Braided] [F.Faithful] {X : C}
    (hX : IsTransparent (F.obj X)) : IsTransparent X :=
  (isTransparent_iff_centralizer_top X).2
    (TensorCat.mugerCenter_of_map F ((isTransparent_iff_centralizer_top _).1 hX))

/-! ### The Müger centre -/

/-- The objects of the Müger centre are transparent objects of the ambient category. -/
theorem mugerCenter_obj_isTransparent (X : MugerCenter C) : IsTransparent X.obj :=
  X.property

/-- An object of the ambient category is isomorphic to an object of the Müger centre exactly
when it is transparent. -/
theorem mugerCenter_essImage_iff (X : C) :
    (mugerCenter C).ι.essImage X ↔ IsTransparent X :=
  ⟨fun ⟨Y, ⟨e⟩⟩ => (isTransparent_iso e).1 Y.property, fun h => ⟨⟨X, h⟩, ⟨Iso.refl _⟩⟩⟩

/-- The morphisms of the Müger centre are the morphisms of the ambient category. -/
theorem mugerCenter_hom_bijective (X Y : MugerCenter C) :
    Function.Bijective fun f : X ⟶ Y => f.hom :=
  ⟨fun _ _ h => ObjectProperty.hom_ext _ h, fun f => ⟨ObjectProperty.homMk f, rfl⟩⟩

/-- The unit object, the tensor product and the braiding of the Müger centre are those of the
ambient category. -/
theorem mugerCenter_unit_tensor_braiding (X Y : MugerCenter C) :
    (𝟙_ (MugerCenter C)).obj = 𝟙_ C ∧ (X ⊗ Y).obj = X.obj ⊗ Y.obj ∧
      (β_ X Y).hom.hom = (β_ X.obj Y.obj).hom :=
  ⟨rfl, rfl, rfl⟩

/-- The Müger centre is a symmetric category: the double braiding of any two of its objects
is an identity. -/
theorem mugerCenter_symmetry (X Y : MugerCenter C) :
    (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) :=
  SymmetricCategory.symmetry X Y

/-- The Müger centre is its own Müger centre: each of its objects is transparent in it. -/
theorem mugerCenter_isTransparent (X : MugerCenter C) : IsTransparent X :=
  fun Y => SymmetricCategory.symmetry X Y

/-- The Müger centre is all of the ambient category, up to isomorphism of objects, exactly when
the braiding of the ambient category is symmetric. -/
theorem mugerCenter_ι_essSurj_iff :
    (mugerCenter C).ι.EssSurj ↔ ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  constructor
  · intro h X Y
    exact (mugerCenter_essImage_iff X).1 (h.mem_essImage X) Y
  · intro h
    exact ⟨fun X => (mugerCenter_essImage_iff X).2 (h X)⟩

/-- The Müger centre of a rigid braided category is closed under duals. -/
theorem mugerCenter_dual [RigidCategory C] (X : MugerCenter C) :
    mugerCenter C (X.objᘁ) ∧ mugerCenter C (ᘁX.obj) :=
  ⟨isTransparent_rightDual X.property, isTransparent_leftDual X.property⟩

/-- The Müger centre is closed under direct sums. -/
theorem mugerCenter_biprod [Preadditive C] [MonoidalPreadditive C] (X Y : MugerCenter C)
    [HasBinaryBiproduct X.obj Y.obj] : mugerCenter C (X.obj ⊞ Y.obj) :=
  isTransparent_biprod X.property Y.property

/-- The Müger centre is closed under retracts, and in a rigid braided category under
subobjects. -/
theorem mugerCenter_retract_mono (X : MugerCenter C) {A : C} :
    (Retract A X.obj → mugerCenter C A) ∧
      ∀ [RigidCategory C] (i : A ⟶ X.obj) [Mono i], mugerCenter C A :=
  ⟨fun r => isTransparent_retract r X.property,
    fun i _ => isTransparent_of_mono_of_rigid i X.property⟩

/-- A class of objects closed under tensor products is contained in the Müger centre exactly
when the double braiding of each of its objects with every object is an identity; the Müger
centre is the largest such class. -/
theorem le_mugerCenter_iff (P : ObjectProperty C) :
    P ≤ mugerCenter C ↔ ∀ X Y : C, P X → (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) :=
  ⟨fun h X Y hX => h X hX Y, fun h X hX Y => h X Y hX⟩

end General

/-! ### The pointed braided category of a bicharacter -/

section Pointed

variable {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R] (b : TensorCat.Bicharacter G R)

/-- The transparent objects of the pointed category of a bicharacter `b` are those whose degree
`g` satisfies `b g h * b h g = 1` for every `h`. -/
theorem pointed_isTransparent_iff (X : TensorCat.Pointed b) :
    IsTransparent X ↔ ∀ g : G, b.toFun X.deg g * b.toFun g X.deg = 1 :=
  ⟨fun h g => (TensorCat.Pointed.doubleBraiding_eq_id_iff X ⟨g⟩).1 (h _),
    fun h Y => (TensorCat.Pointed.doubleBraiding_eq_id_iff X Y).2 (h Y.deg)⟩

end Pointed

/-! ### The toric code -/

section Toric

/-- The bicharacter `((a, a'), (c, c')) ↦ (-1)^(a c')` on pairs of integers modulo two. -/
def toricBicharacter : TensorCat.Bicharacter (ZMod 2 × ZMod 2) ℤ where
  toFun x y := (-1) ^ (x.1.val * y.2.val)
  map_add_left := by decide
  map_add_right := by decide

/-- The toric code on its simple objects: the pointed braided category of the bicharacter
`((a, a'), (c, c')) ↦ (-1)^(a c')`. -/
abbrev Toric : Type :=
  TensorCat.Pointed toricBicharacter

/-- The electric charge. -/
def e : Toric :=
  ⟨(1, 0)⟩

/-- The magnetic charge. -/
def m : Toric :=
  ⟨(0, 1)⟩

/-- The fermion, the product of the electric and the magnetic charge. -/
def em : Toric :=
  ⟨(1, 1)⟩

/-- The electric charge is not transparent. -/
theorem toric_not_isTransparent_e : ¬ IsTransparent e := by
  rw [pointed_isTransparent_iff]
  decide

/-- Neither the magnetic charge nor the fermion is transparent. -/
theorem toric_not_isTransparent_m_em : ¬ IsTransparent m ∧ ¬ IsTransparent em := by
  simp only [pointed_isTransparent_iff]
  decide

/-- The double braiding of each object of the toric code with itself is an identity, so that
the condition on one object alone does not give transparency. -/
theorem toric_doubleBraiding_self (X : Toric) :
    (β_ X X).hom ≫ (β_ X X).hom = 𝟙 (X ⊗ X) := by
  rw [TensorCat.Pointed.doubleBraiding_eq_id_iff]
  obtain ⟨g⟩ := X
  change toricBicharacter.toFun g g * toricBicharacter.toFun g g = 1
  revert g
  decide

/-- The only transparent object of the toric code is the unit object. -/
theorem toric_isTransparent_iff (X : Toric) : IsTransparent X ↔ X = 𝟙_ Toric := by
  rw [pointed_isTransparent_iff]
  obtain ⟨g⟩ := X
  change (∀ h : ZMod 2 × ZMod 2, toricBicharacter.toFun g h * toricBicharacter.toFun h g = 1) ↔
    (⟨g⟩ : Toric) = ⟨0⟩
  simp only [TensorCat.Pointed.mk.injEq]
  revert g
  decide

/-- The Müger centre of the toric code has the unit object as its only object. -/
theorem toric_mugerCenter_obj (X : MugerCenter Toric) : X.obj = 𝟙_ Toric :=
  (toric_isTransparent_iff X.obj).1 X.property

/-- Every object of the Müger centre of the toric code is isomorphic to its unit object. -/
theorem toric_mugerCenter_iso_unit (X : MugerCenter Toric) :
    Nonempty (X ≅ 𝟙_ (MugerCenter Toric)) :=
  ⟨ObjectProperty.isoMk _ (eqToIso (toric_mugerCenter_obj X))⟩

/-- The Müger centre of the toric code has exactly one object. -/
theorem toric_mugerCenter_card : Nat.card (MugerCenter Toric) = 1 := by
  have : Unique (MugerCenter Toric) :=
    { default := ⟨𝟙_ Toric, isTransparent_tensorUnit⟩
      uniq := fun X => ObjectProperty.FullSubcategory.ext (toric_mugerCenter_obj X) }
  exact Nat.card_unique

/-- The electric charge is not isomorphic to an object of the Müger centre. -/
theorem toric_not_essImage_e : ¬ (mugerCenter Toric).ι.essImage e :=
  fun h => toric_not_isTransparent_e ((mugerCenter_essImage_iff e).1 h)

end Toric

/-! ### Super vector spaces -/

section SuperVec

/-- The bicharacter `(a, c) ↦ (-1)^(a c)` on the integers modulo two. -/
def signBicharacter : TensorCat.Bicharacter (ZMod 2) ℤ where
  toFun a c := (-1) ^ (a.val * c.val)
  map_add_left := by decide
  map_add_right := by decide

/-- Super vector spaces on their simple objects: the pointed braided category of the
bicharacter `(a, c) ↦ (-1)^(a c)`. -/
abbrev SVec : Type :=
  TensorCat.Pointed signBicharacter

/-- The odd line, the fermion. -/
def fermion : SVec :=
  ⟨1⟩

/-- Every object of super vector spaces is transparent. -/
theorem sVec_isTransparent (X : SVec) : IsTransparent X := by
  rw [pointed_isTransparent_iff]
  obtain ⟨g⟩ := X
  change ∀ h : ZMod 2, signBicharacter.toFun g h * signBicharacter.toFun h g = 1
  revert g
  decide

/-- The braiding of the fermion with itself is `-1`: a transparent object need not have a
trivial braiding with itself. -/
theorem sVec_braiding_fermion :
    IsTransparent fermion ∧ TensorCat.Pointed.scalar (β_ fermion fermion).hom = -1 :=
  ⟨sVec_isTransparent fermion, by rw [TensorCat.Pointed.scalar_braiding_hom]; decide⟩

/-- The fermion is an object of the Müger centre of super vector spaces. -/
theorem sVec_mugerCenter_exists_fermion : ∃ X : MugerCenter SVec, X.obj = fermion :=
  ⟨⟨fermion, sVec_isTransparent fermion⟩, rfl⟩

/-- The fermion is an object of the Müger centre that is not isomorphic to the unit object:
the Müger centre of super vector spaces is not trivial. -/
theorem sVec_mugerCenter_not_iso_unit :
    ∃ X : MugerCenter SVec, ¬ Nonempty (X ≅ 𝟙_ (MugerCenter SVec)) := by
  refine ⟨⟨fermion, sVec_isTransparent fermion⟩, fun ⟨i⟩ => ?_⟩
  have h : ((1 : ZMod 2)) = 0 :=
    TensorCat.Pointed.deg_eq_of_iso ((mugerCenter SVec).ι.mapIso i)
  exact absurd h (by decide)

/-- The Müger centre of super vector spaces has exactly two objects. -/
theorem sVec_mugerCenter_card : Nat.card (MugerCenter SVec) = 2 := by
  have e : MugerCenter SVec ≃ ZMod 2 :=
    { toFun := fun X => X.obj.deg
      invFun := fun g => ⟨⟨g⟩, sVec_isTransparent _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]

/-- The Müger centre of super vector spaces is the whole category. -/
theorem sVec_mugerCenter_ι_essSurj : (mugerCenter SVec).ι.EssSurj :=
  ⟨fun X => (mugerCenter_essImage_iff X).2 (sVec_isTransparent X)⟩

end SuperVec

/-! ### The product of the toric code and super vector spaces -/

section ToricSuperVec

/-- The bicharacter `((a, a', f), (c, c', g)) ↦ (-1)^(a c' + f g)` on triples of integers
modulo two, the product of the two bicharacters above. -/
def toricSignBicharacter : TensorCat.Bicharacter (ZMod 2 × ZMod 2 × ZMod 2) ℤ where
  toFun x y := (-1) ^ (x.1.val * y.2.1.val + x.2.2.val * y.2.2.val)
  map_add_left := by decide
  map_add_right := by decide

/-- The product of the toric code and super vector spaces on its simple objects. -/
abbrev ToricSVec : Type :=
  TensorCat.Pointed toricSignBicharacter

/-- The transparent objects of the product of the toric code and super vector spaces are the
unit object and the fermion of the second factor. -/
theorem toricSVec_isTransparent_iff (X : ToricSVec) :
    IsTransparent X ↔ X = 𝟙_ ToricSVec ∨ X = ⟨(0, 0, 1)⟩ := by
  rw [pointed_isTransparent_iff]
  obtain ⟨g⟩ := X
  change (∀ h : ZMod 2 × ZMod 2 × ZMod 2,
      toricSignBicharacter.toFun g h * toricSignBicharacter.toFun h g = 1) ↔
    (⟨g⟩ : ToricSVec) = ⟨0⟩ ∨ (⟨g⟩ : ToricSVec) = ⟨(0, 0, 1)⟩
  simp only [TensorCat.Pointed.mk.injEq]
  revert g
  decide

/-- The Müger centre of the product of the toric code and super vector spaces has exactly two
objects, the unit object and the fermion: it is neither trivial nor the whole category. -/
theorem toricSVec_mugerCenter_obj :
    (∀ X : MugerCenter ToricSVec, X.obj = 𝟙_ ToricSVec ∨ X.obj = ⟨(0, 0, 1)⟩) ∧
      (∃ X : MugerCenter ToricSVec, X.obj = ⟨(0, 0, 1)⟩) ∧
      ¬ (mugerCenter ToricSVec).ι.essImage ⟨(1, 0, 0)⟩ := by
  refine ⟨fun X => (toricSVec_isTransparent_iff X.obj).1 X.property,
    ⟨⟨⟨(0, 0, 1)⟩, (toricSVec_isTransparent_iff _).2 (Or.inr rfl)⟩, rfl⟩, fun h => ?_⟩
  have h' : (⟨(1, 0, 0)⟩ : ToricSVec) = ⟨0⟩ ∨ (⟨(1, 0, 0)⟩ : ToricSVec) = ⟨(0, 0, 1)⟩ :=
    (toricSVec_isTransparent_iff _).1 ((mugerCenter_essImage_iff _).1 h)
  simp only [TensorCat.Pointed.mk.injEq] at h'
  revert h'
  decide

/-- The Müger centre of the product of the toric code and super vector spaces has exactly two
objects, out of the eight of the ambient category. -/
theorem toricSVec_mugerCenter_card : Nat.card (MugerCenter ToricSVec) = 2 := by
  have e : MugerCenter ToricSVec ≃ ZMod 2 :=
    { toFun := fun X => X.obj.deg.2.2
      invFun := fun f => ⟨⟨(0, 0, f)⟩, (toricSVec_isTransparent_iff _).2 (by
        change (⟨(0, 0, f)⟩ : ToricSVec) = ⟨0⟩ ∨ (⟨(0, 0, f)⟩ : ToricSVec) = ⟨(0, 0, 1)⟩
        simp only [TensorCat.Pointed.mk.injEq]
        revert f
        decide)⟩
      left_inv := fun X => by
        apply ObjectProperty.FullSubcategory.ext
        change (⟨(0, 0, X.obj.deg.2.2)⟩ : ToricSVec) = X.obj
        rcases toricSVec_mugerCenter_obj.1 X with h | h
        · rw [h]
          rfl
        · rw [h]
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]

end ToricSuperVec

/-! ### A braided fusion category with direct sums, and vector spaces -/

section Fusion

/-- Over a field in which `2 ≠ 0`, the Drinfeld centre of the vector spaces graded by the
group with two elements has four simple objects `X t`, indexed by `t` in `ℤ/2 × ℤ/2`, to one
of which every simple object is isomorphic, and `X 0` is isomorphic to the unit object.  The
object `X t` is transparent exactly when `t = 0`, every transparent simple object is
isomorphic to the unit object, and so is every object of the Müger centre that is simple in
the ambient category. -/
theorem toricCenter_isTransparent_iff (k : Type u) [Field k] (h2 : (2 : k) ≠ 0) :
    ∃ X : ZMod 2 × ZMod 2 → TensorCat.CentralizerSanity.ToricCenter k,
      (∀ t, Simple (X t)) ∧
      (∀ Y : TensorCat.CentralizerSanity.ToricCenter k, Simple Y → ∃ t, Nonempty (Y ≅ X t)) ∧
      Nonempty (X 0 ≅ 𝟙_ (TensorCat.CentralizerSanity.ToricCenter k)) ∧
      (∀ t, IsTransparent (X t) ↔ t = 0) ∧
      (∀ Y : TensorCat.CentralizerSanity.ToricCenter k, Simple Y → IsTransparent Y →
        Nonempty (Y ≅ 𝟙_ (TensorCat.CentralizerSanity.ToricCenter k))) ∧
      ∀ Y : MugerCenter (TensorCat.CentralizerSanity.ToricCenter k), Simple Y.obj →
        Nonempty (Y ≅ 𝟙_ (MugerCenter (TensorCat.CentralizerSanity.ToricCenter k))) := by
  obtain ⟨X, h₁, h₂, h₃, -, h₅, h₆⟩ :=
    TensorCat.CentralizerSanity.toricCenter_centralize_iff k h2
  refine ⟨X, h₁, h₂, h₃, fun t => (isTransparent_iff_centralizer_top _).trans (h₅ t),
    fun Y hY hT => h₆ Y hY ((isTransparent_iff_centralizer_top Y).1 hT), fun Y hY => ?_⟩
  obtain ⟨i⟩ := h₆ Y.obj hY ((isTransparent_iff_centralizer_top Y.obj).1 Y.property)
  exact ⟨ObjectProperty.isoMk _ i⟩

/-- Every finite-dimensional vector space is transparent: the Müger centre of the category of
finite-dimensional vector spaces is the whole category. -/
theorem fgModuleCat_isTransparent (k : Type u) [Field k] (V : FGModuleCat.{u} k) :
    IsTransparent V ∧ (mugerCenter (FGModuleCat.{u} k)).ι.EssSurj :=
  ⟨isTransparent_of_symmetric V,
    mugerCenter_ι_essSurj_iff.2 fun X Y => SymmetricCategory.symmetry X Y⟩

end Fusion

end FusionBraidedSanity

end CategoryTheory
