import Canon.CategoryTheory.Monoidal.Center.Lagrangian
import Mathlib.CategoryTheory.Monoidal.Braided.Transport

universe v u

namespace CategoryTheory

open MonoidalCategory

namespace DGNOCenter

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- DGNO's half-braiding on `Z`: isomorphisms `c_{U,Z} : U ⊗ Z ≅ Z ⊗ U`, natural in `U`, with
`c_{U ⊗ U',Z} = α_{Z,U,U'} ∘ (c_{U,Z} ⊗ id_{U'}) ∘ α⁻¹_{U,Z,U'} ∘ (id_U ⊗ c_{U',Z}) ∘ α_{U,U',Z}`
(the hexagon of a braiding in its second variable). The unit condition `c_{𝟙,Z} = ρ⁻¹ ∘ λ` follows
and is not asked, as in Mathlib's `HalfBraiding`.
Catalogue: qt-def-central-functor. -/
structure HalfBraiding (Z : C) where
  /-- The isomorphisms `c_{U,Z} : U ⊗ Z ≅ Z ⊗ U`. -/
  c : ∀ U : C, U ⊗ Z ≅ Z ⊗ U
  /-- The hexagon `c_{U ⊗ U',Z} = α ∘ (c_{U,Z} ⊗ id) ∘ α⁻¹ ∘ (id ⊗ c_{U',Z}) ∘ α`. -/
  monoidal : ∀ U U' : C, (c (U ⊗ U')).hom = (α_ U U' Z).hom ≫ U ◁ (c U').hom ≫
    (α_ U Z U').inv ≫ (c U).hom ▷ U' ≫ (α_ Z U U').hom
  /-- `c_{U,Z}` is natural in `U`. -/
  naturality : ∀ {U U' : C} (g : U ⟶ U'), g ▷ Z ≫ (c U').hom = (c U).hom ≫ Z ◁ g

end DGNOCenter

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- DGNO's centre `Z(C)`: pairs `(Z, c_{-,Z})` of an object and a DGNO half-braiding
`c_{U,Z} : U ⊗ Z ≅ Z ⊗ U`.
Catalogue: qt-def-central-functor. -/
def DGNOCenter : Type (max u v) := Σ Z : C, DGNOCenter.HalfBraiding Z

namespace DGNOCenter

variable {C}

/-- A morphism `(Z, c) → (Z', c')` of DGNO's `Z(C)`: `f : Z → Z'` with
`c'_{U} ∘ (id_U ⊗ f) = (f ⊗ id_U) ∘ c_{U}`.
Catalogue: qt-def-central-functor. -/
@[ext]
structure Hom (X Y : DGNOCenter C) where
  /-- The underlying morphism `f : Z → Z'`. -/
  f : X.1 ⟶ Y.1
  /-- `f` commutes with the half-braidings. -/
  comm : ∀ U : C, U ◁ f ≫ (Y.2.c U).hom = (X.2.c U).hom ≫ f ▷ U

/-- DGNO's `Z(C)` is a category, composition and identities those of `C`.
Catalogue: qt-def-central-functor. -/
instance : Category (DGNOCenter C) where
  Hom := Hom
  id X := ⟨𝟙 X.1, fun U => by simp⟩
  comp {X Y Z} f g := ⟨f.f ≫ g.f, fun U => by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, g.comm, reassoc_of% (f.comm U),
      comp_whiskerRight]⟩
  id_comp f := Hom.ext (Category.id_comp f.f)
  comp_id f := Hom.ext (Category.comp_id f.f)
  assoc f g h := Hom.ext (Category.assoc f.f g.f h.f)

/-- Morphisms of DGNO's `Z(C)` agree when their underlying morphisms do.
Catalogue: qt-def-central-functor. -/
@[ext]
theorem ext {X Y : DGNOCenter C} (f g : X ⟶ Y) (w : Hom.f f = Hom.f g) : f = g :=
  Hom.ext w

/-- The identity of `(Z, c)` has underlying morphism `𝟙 Z`.
Catalogue: qt-def-central-functor. -/
@[simp]
theorem id_f (X : DGNOCenter C) : Hom.f (𝟙 X) = 𝟙 X.1 :=
  rfl

/-- Composition in DGNO's `Z(C)` is composition of underlying morphisms.
Catalogue: qt-def-central-functor. -/
@[simp]
theorem comp_f {X Y Z : DGNOCenter C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.f (f ≫ g) = Hom.f f ≫ Hom.f g :=
  rfl

/-- The half-braiding `β_U = c_{U,Z}⁻¹ : Z ⊗ U ≅ U ⊗ Z` of Mathlib's `Center C` made from a DGNO
half-braiding `c_{-,Z}`.
Catalogue: qt-def-central-functor. -/
def HalfBraiding.toMathlib {Z : C} (h : HalfBraiding Z) : CategoryTheory.HalfBraiding Z where
  β U := (h.c U).symm
  monoidal U U' := by
    rw [Iso.symm_hom, ← Category.comp_id (h.c (U ⊗ U')).inv, Iso.inv_comp_eq, h.monoidal]
    simp only [Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
      hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id]
  naturality {U U'} g := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, h.naturality,
      Iso.inv_hom_id_assoc]

/-- The DGNO half-braiding `c_{U,Z} = β_U⁻¹ : U ⊗ Z ≅ Z ⊗ U` made from a half-braiding `β` of
Mathlib's `Center C`.
Catalogue: qt-def-central-functor. -/
def HalfBraiding.ofMathlib {Z : C} (h : CategoryTheory.HalfBraiding Z) : HalfBraiding Z where
  c U := (h.β U).symm
  monoidal U U' := by
    rw [Iso.symm_hom, ← Category.comp_id (h.β (U ⊗ U')).inv, Iso.inv_comp_eq, h.monoidal]
    simp only [Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
      hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv_assoc, Iso.inv_hom_id]
  naturality {U U'} g := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, h.naturality,
      Iso.inv_hom_id_assoc]

/-- The comparison functor `Z(C) ⥤ Center C`, `(Z, c_{-,Z}) ↦ (Z, β)` with `β_U = c_{U,Z}⁻¹`,
the identity on underlying morphisms.
Catalogue: qt-def-central-functor. -/
@[simps]
def toCenter : DGNOCenter C ⥤ Center C where
  obj X := ⟨X.1, X.2.toMathlib⟩
  map {X Y} f := ⟨Hom.f f, fun U => by
    change Hom.f f ▷ U ≫ (Y.2.c U).inv = (X.2.c U).inv ≫ U ◁ Hom.f f
    rw [Iso.comp_inv_eq, Category.assoc, f.comm, Iso.inv_hom_id_assoc]⟩

/-- The comparison functor `Center C ⥤ Z(C)`, `(Z, β) ↦ (Z, c_{-,Z})` with `c_{U,Z} = β_U⁻¹`,
the identity on underlying morphisms.
Catalogue: qt-def-central-functor. -/
@[simps]
def ofCenter : Center C ⥤ DGNOCenter C where
  obj X := ⟨X.1, HalfBraiding.ofMathlib X.2⟩
  map {X Y} f := ⟨f.f, fun U => by
    change U ◁ f.f ≫ (Y.2.β U).inv = (X.2.β U).inv ≫ f.f ▷ U
    rw [Iso.comp_inv_eq, Category.assoc, Center.Hom.comm, Iso.inv_hom_id_assoc]⟩

/-- The equivalence of DGNO's `Z(C)` with Mathlib's `Center C` by `β_U = c_{U,Z}⁻¹`; both
round trips are the identity on objects and morphisms.
Catalogue: qt-def-central-functor. -/
@[simps! functor_obj inverse_obj]
def equivCenter : DGNOCenter C ≌ Center C where
  functor := toCenter
  inverse := ofCenter
  unitIso := NatIso.ofComponents (fun X => Iso.refl X) fun f => by
    ext
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  counitIso := NatIso.ofComponents (fun X => Iso.refl X) fun f => by
    ext
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  functor_unitIso_comp X := by
    ext
    exact Category.comp_id _

/-- Dictionary: the half-braiding of the image of `(Z, c_{-,Z})` in Mathlib's `Center C` is
`β_U = c_{U,Z}⁻¹`.
Catalogue: qt-def-central-functor. -/
theorem equivCenter_β (X : DGNOCenter C) (U : C) :
    ((equivCenter.functor.obj X).2.β U).hom = (X.2.c U).inv :=
  rfl

/-- Dictionary: DGNO's braiding `c_{Y,Z} : Y ⊗ Z → Z ⊗ Y` of `(Y, c_{-,Y})` and `(Z, c_{-,Z})` is
the underlying morphism of the braiding `reverseBraiding (Center C)` of their images in Mathlib's
`Center C`; Mathlib's default braiding of the images is `c_{Z,Y}⁻¹ : Y ⊗ Z → Z ⊗ Y` instead.
Catalogue: qt-def-central-functor. -/
theorem reverseBraiding_equivCenter_hom_f (Y Z : DGNOCenter C) :
    (letI : BraidedCategory (Center C) := reverseBraiding (Center C);
      (β_ (equivCenter.functor.obj Y) (equivCenter.functor.obj Z)).hom.f = (Z.2.c Y.1).hom) ∧
      (β_ (equivCenter.functor.obj Y) (equivCenter.functor.obj Z)).hom.f = (Y.2.c Z.1).inv := by
  refine ⟨?_, rfl⟩
  show inv (Z.2.c Y.1).inv = _
  exact IsIso.Iso.inv_inv _

variable (C)

/-- DGNO's `Z(C)` as a braided category: the tensor product of Mathlib's `Center C` carried
across `equivCenter`, and the braiding carried across from `reverseBraiding (Center C)`; by
`braiding_hom_f` this braiding is DGNO's `c_{Y,Z}`.
Catalogue: qt-def-central-functor. -/
def Braided : Type (max u v) := Monoidal.Transported (equivCenter (C := C)).symm

/-- The braided `Z(C)` is a category: that of `DGNOCenter C`.
Catalogue: qt-def-central-functor. -/
instance : Category (Braided C) :=
  inferInstanceAs (Category (Monoidal.Transported (equivCenter (C := C)).symm))

/-- The braided `Z(C)` is monoidal: the tensor product of `Center C` carried across.
Catalogue: qt-def-central-functor. -/
noncomputable instance : MonoidalCategory (Braided C) :=
  inferInstanceAs (MonoidalCategory (Monoidal.Transported (equivCenter (C := C)).symm))

/-- The braiding of DGNO's `Z(C)`: carried across from `reverseBraiding (Center C)`.
Catalogue: qt-def-central-functor. -/
noncomputable instance : BraidedCategory (Braided C) :=
  letI : BraidedCategory (Center C) := reverseBraiding (Center C)
  inferInstanceAs (BraidedCategory (Monoidal.Transported (equivCenter (C := C)).symm))

variable {C}

/-- An object of the braided `Z(C)` is a pair `(Z, c_{-,Z})`.
Catalogue: qt-def-central-functor. -/
def Braided.obj (X : Braided C) : DGNOCenter C := X

/-- The underlying morphism of a morphism of the braided `Z(C)`.
Catalogue: qt-def-central-functor. -/
def Braided.homF {X Y : Braided C} (f : X ⟶ Y) : (Braided.obj X).1 ⟶ (Braided.obj Y).1 :=
  Hom.f (X := Braided.obj X) (Y := Braided.obj Y) f

/-- The braided `Z(C)` has tensor product `(Y, c) ⊗ (Z, c')` on the object `Y ⊗ Z`.
Catalogue: qt-def-central-functor. -/
theorem tensorObj_fst (Y Z : Braided C) :
    (Braided.obj (Y ⊗ Z)).1 = (Braided.obj Y).1 ⊗ (Braided.obj Z).1 :=
  rfl

/-- Dictionary: the braiding `Y ⊗ Z → Z ⊗ Y` of the braided `Z(C)` is DGNO's
`c_{Y,Z} = c_{Y,(Z, c_{-,Z})}`, the half-braiding of `Z` at `Y`.
Catalogue: qt-def-central-functor. -/
theorem braiding_hom_f (Y Z : Braided C) :
    Braided.homF (β_ Y Z).hom = ((Braided.obj Z).2.c (Braided.obj Y).1).hom := by
  exact (reverseBraiding_equivCenter_hom_f (Braided.obj Y) (Braided.obj Z)).1

/-- The comparison functor from the braided `Z(C)` to Mathlib's `Center C`, `β_U = c_{U,Z}⁻¹`:
the inverse of the equivalence that carries the structure across.
Catalogue: qt-def-central-functor. -/
def toCenterBraidedFunctor : Braided C ⥤ Center C :=
  (Monoidal.equivalenceTransported (equivCenter (C := C)).symm).inverse

/-- The comparison functor sends `(Z, c_{-,Z})` to `(Z, β)` with `β_U = c_{U,Z}⁻¹`.
Catalogue: qt-def-central-functor. -/
theorem toCenterBraidedFunctor_obj (X : Braided C) (U : C) :
    (toCenterBraidedFunctor.obj X).1 = (Braided.obj X).1 ∧
      ((toCenterBraidedFunctor.obj X).2.β U).hom = ((Braided.obj X).2.c U).inv :=
  ⟨rfl, rfl⟩

/-- The comparison functor is an equivalence of categories.
Catalogue: qt-def-central-functor. -/
theorem toCenterBraidedFunctor_isEquivalence : (toCenterBraidedFunctor (C := C)).IsEquivalence :=
  (Monoidal.equivalenceTransported (equivCenter (C := C)).symm).isEquivalence_inverse

/-- The comparison functor is braided from DGNO's `Z(C)` to `(Center C, reverseBraiding)`: with
`toCenterBraidedFunctor_isEquivalence`, a braided equivalence `Z(C) ≌ (Center C, reverseBraiding)`
given by `β_U = c_{U,Z}⁻¹`.
Catalogue: qt-def-central-functor. -/
@[instance_reducible]
noncomputable def toCenterBraided :
    letI : BraidedCategory (Center C) := reverseBraiding (Center C)
    (toCenterBraidedFunctor (C := C)).Braided :=
  letI : BraidedCategory (Center C) := reverseBraiding (Center C)
  inferInstanceAs
    (Monoidal.equivalenceTransported (equivCenter (C := C)).symm).inverse.Braided

/-- For braided `B`, the functor `Center.ofBraided` for the reverse braiding (the
central functor `B ⥤ Z(B)`) sends `X` to DGNO's `(X, c_{-,X})`: read back
in DGNO's `Z(B)`, its half-braiding at `U` is the braiding `c_{U,X} : U ⊗ X → X ⊗ U` of `B`.
Catalogue: qt-def-central-functor. -/
theorem ofCenter_ofBraided_reverse_c {B : Type u} [Category.{v} B] [MonoidalCategory B]
    [BraidedCategory B] (X U : B) :
    ((equivCenter.inverse.obj ((@Center.ofBraided B _ _ (reverseBraiding B)).obj X)).2.c U).hom =
      (β_ U X).hom :=
  rfl

end DGNOCenter

end CategoryTheory
