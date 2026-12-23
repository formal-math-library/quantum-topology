import Mathlib.CategoryTheory.Adjunction.Reflective
import Mathlib.CategoryTheory.Localization.Bousfield
import Mathlib.CategoryTheory.Localization.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# The localized unit object

A localization of a monoidal category that is compatible with the tensor product makes the localized
unit a monoid, and the unit of a local monoid extends to it as a map of monoids. In the category of
spectra the localized unit is the local sphere.
-/

noncomputable section

open CategoryTheory MonoidalCategory MonObj

namespace ComplementaryLemmas.LocalSphere

variable {C : Type*} [Category* C] {P : ObjectProperty C} [Reflective P.ι]

/-- Maps into a local object extend uniquely along a map that the localization inverts. -/
theorem bijective_comp {X Y : C} (f : X ⟶ Y) (hf : IsIso ((reflector P.ι).map f))
    {Z : C} (hZ : P Z) : Function.Bijective fun g : Y ⟶ Z ↦ f ≫ g :=
  (ObjectProperty.isLocal_iff_isIso_map (reflectorAdjunction P.ι) f).2 hf Z ⟨⟨Z, hZ⟩, rfl⟩

variable [MonoidalCategory C] (P)

/-- The localized unit object. -/
abbrev localUnit : C := P.ι.obj ((reflector P.ι).obj (𝟙_ C))

/-- The localized unit object is local. -/
theorem localUnit_mem : P (localUnit P) := ((reflector P.ι).obj (𝟙_ C)).property

/-- The localization map of the unit object. -/
def toLocalUnit : 𝟙_ C ⟶ localUnit P := (reflectorAdjunction P.ι).unit.app (𝟙_ C)

/-- The localization inverts the localization map of the unit object. -/
theorem isIso_map_toLocalUnit : IsIso ((reflector P.ι).map (toLocalUnit P)) :=
  (ObjectProperty.isLocal_iff_isIso_map (reflectorAdjunction P.ι) _).1
    (ObjectProperty.isLocal_adj_unit_app (reflectorAdjunction P.ι) (𝟙_ C))

section Desc

variable {P} {M : C} [MonObj M] (hM : P M)

/-- The extension of the unit of a local monoid to the localized unit object. -/
def desc : localUnit P ⟶ M :=
  ((bijective_comp _ (isIso_map_toLocalUnit P) hM).surjective one).choose

/-- The extension restricts to the unit of the monoid. -/
@[reassoc]
theorem toLocalUnit_desc : toLocalUnit P ≫ desc hM = one :=
  ((bijective_comp _ (isIso_map_toLocalUnit P) hM).surjective one).choose_spec

/-- Endomorphisms that preserve the unit of a local monoid preserve its extension. -/
theorem desc_comp (f : M ⟶ M) (hf : one ≫ f = one) : desc hM ≫ f = desc hM :=
  (bijective_comp _ (isIso_map_toLocalUnit P) hM).injective <| by
    rw [toLocalUnit_desc_assoc, hf, toLocalUnit_desc]

end Desc

variable [((MorphismProperty.isomorphisms P.FullSubcategory).inverseImage
  (reflector P.ι)).IsMonoidal]

/-- The localization inverts the product of an object with the localization map of the unit. -/
theorem isIso_map_whiskerLeft (X : C) : IsIso ((reflector P.ι).map (X ◁ toLocalUnit P)) :=
  MorphismProperty.IsMonoidal.whiskerLeft (W := (MorphismProperty.isomorphisms
    P.FullSubcategory).inverseImage (reflector P.ι)) X _ (isIso_map_toLocalUnit P)

variable {P} in
/-- Maps into a local object extend uniquely along the product of an object with the localization
map of the unit. -/
theorem bijective_whiskerLeft (X : C) {Z : C} (hZ : P Z) :
    Function.Bijective fun g : X ⊗ localUnit P ⟶ Z ↦ X ◁ toLocalUnit P ≫ g :=
  bijective_comp _ (isIso_map_whiskerLeft P X) hZ

/-- The product of the localized unit object, which extends the right unitor. -/
def localUnitMul : localUnit P ⊗ localUnit P ⟶ localUnit P :=
  ((bijective_whiskerLeft (localUnit P) (localUnit_mem P)).surjective (ρ_ (localUnit P)).hom).choose

/-- The localization map of the unit is a right unit of the product. -/
@[reassoc]
theorem whiskerLeft_localUnitMul :
    localUnit P ◁ toLocalUnit P ≫ localUnitMul P = (ρ_ (localUnit P)).hom :=
  ((bijective_whiskerLeft (localUnit P) (localUnit_mem P)).surjective
    (ρ_ (localUnit P)).hom).choose_spec

/-- The localized unit object is a monoid. -/
abbrev localUnitMonObj : MonObj (localUnit P) where
  one := toLocalUnit P
  mul := localUnitMul P
  one_mul := by
    refine (bijective_whiskerLeft (𝟙_ C) (localUnit_mem P)).injective ?_
    rw [whisker_exchange_assoc, whiskerLeft_localUnitMul, rightUnitor_naturality,
      leftUnitor_naturality, unitors_equal]
  mul_one := whiskerLeft_localUnitMul P
  mul_assoc := by
    refine (bijective_whiskerLeft (localUnit P ⊗ localUnit P) (localUnit_mem P)).injective ?_
    rw [whisker_exchange_assoc, whiskerLeft_localUnitMul, rightUnitor_naturality,
      tensor_whiskerLeft_assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
      whiskerLeft_localUnitMul, ← rightUnitor_tensor_hom_assoc]

variable {P} in
/-- The extension of the unit of a local monoid is a map of monoids. -/
theorem isMonHom_desc {M : C} [MonObj M] (hM : P M) :
    letI := localUnitMonObj P
    IsMonHom (desc hM) :=
  letI := localUnitMonObj P
  { one_hom := toLocalUnit_desc hM
    mul_hom := by
      refine (bijective_whiskerLeft (localUnit P) hM).injective ?_
      change localUnit P ◁ toLocalUnit P ≫ localUnitMul P ≫ desc hM =
        localUnit P ◁ toLocalUnit P ≫ (desc hM ⊗ₘ desc hM) ≫ mul
      rw [whiskerLeft_localUnitMul_assoc, tensorHom_def, Category.assoc, whisker_exchange_assoc,
        ← whiskerLeft_comp_assoc, toLocalUnit_desc, mul_one, rightUnitor_naturality] }

end ComplementaryLemmas.LocalSphere
