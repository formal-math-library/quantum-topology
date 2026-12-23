import Mathlib.CategoryTheory.Localization.Bousfield
import Mathlib.CategoryTheory.Localization.Monoidal.Braided
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Tensor products by reflection

Let `ι : D ⥤ C` be the inclusion of a full subcategory of a symmetric monoidal category.  An object
`X` has a tensor reflection if it has a morphism `u` to an object of `D` such that `u ⊗ Y` is
universal among the morphisms to objects of `D`, for all `Y`.  If the unit and the tensor products
of two objects of `D` have tensor reflections, then the reflections of these tensor products make
`D` a symmetric monoidal category, and the reflection is a symmetric monoidal functor on the objects
that have one.

## Main definitions and results

* `CategoryTheory.ObjectProperty.isTensorLocal`: the morphisms that are local after all tensor
  products.
* `CategoryTheory.tensorReflected ι`: the objects with a tensor reflection.
* `CategoryTheory.tensorReflection ι`: the reflection.
* `CategoryTheory.Reflected ι`: the category `D` with the reflected tensor product, and
  `CategoryTheory.Reflected.reflection ι`: the reflection as a symmetric monoidal functor.
-/

noncomputable section

namespace CategoryTheory

open MonoidalCategory

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]

namespace ObjectProperty

variable (P : ObjectProperty C)

/-- The morphisms that are local after all tensor products. -/
def isTensorLocal : MorphismProperty C :=
  fun _ _ f => ∀ Y, P.isLocal (f ▷ Y)

variable {P}

theorem isTensorLocal_le : P.isTensorLocal ≤ P.isLocal := fun X X' f hf => by
  refine (P.isLocal.cancel_left_of_respectsIso (ρ_ X).hom f).1 ?_
  rw [← rightUnitor_naturality]
  exact P.isLocal.comp_mem _ _ (hf _) (isLocal_of_isIso _ _)

theorem isTensorLocal_of_isIso {X X' : C} (f : X ⟶ X') [IsIso f] : P.isTensorLocal f :=
  fun _ => isLocal_of_isIso _ _

instance : P.isTensorLocal.IsMultiplicative where
  id_mem _ := isTensorLocal_of_isIso _
  comp_mem f g hf hg Y := by
    rw [comp_whiskerRight]
    exact P.isLocal.comp_mem _ _ (hf Y) (hg Y)

instance : P.isTensorLocal.HasTwoOutOfThreeProperty where
  of_postcomp f g hg hfg Y := P.isLocal.of_postcomp _ _ (hg Y) (by
    rw [← comp_whiskerRight]
    exact hfg Y)
  of_precomp f g hf hfg Y := P.isLocal.of_precomp _ _ (hf Y) (by
    rw [← comp_whiskerRight]
    exact hfg Y)

instance : P.isTensorLocal.RespectsIso where
  precomp f (_ : IsIso f) g hg := P.isTensorLocal.comp_mem f g (isTensorLocal_of_isIso f) hg
  postcomp f (_ : IsIso f) g hg := P.isTensorLocal.comp_mem g f hg (isTensorLocal_of_isIso f)

theorem isTensorLocal_whiskerRight {X X' : C} {f : X ⟶ X'} (hf : P.isTensorLocal f) (Z : C) :
    P.isTensorLocal (f ▷ Z) := fun Y => by
  refine (P.isLocal.cancel_right_of_respectsIso _ (α_ X' Z Y).hom).1 ?_
  rw [associator_naturality_left]
  exact P.isLocal.comp_mem _ _ (isLocal_of_isIso _ _) (hf _)

instance [BraidedCategory C] : P.isTensorLocal.IsMonoidal where
  whiskerLeft X _ Y g hg := by
    refine (P.isTensorLocal.cancel_right_of_respectsIso _ (β_ X Y).hom).1 ?_
    rw [BraidedCategory.braiding_naturality_right]
    exact P.isTensorLocal.comp_mem _ _ (isTensorLocal_of_isIso _) (isTensorLocal_whiskerRight hg X)
  whiskerRight _ hf Y := isTensorLocal_whiskerRight hf Y

end ObjectProperty

open ObjectProperty

variable (ι : D ⥤ C)

/-- The objects with a tensor reflection. -/
def tensorReflected : ObjectProperty C :=
  fun X => ∃ (d : D) (u : X ⟶ ι.obj d), isTensorLocal (· ∈ Set.range ι.obj) u

theorem tensorReflected_obj (d : D) : tensorReflected ι (ι.obj d) :=
  ⟨d, 𝟙 _, isTensorLocal_of_isIso _⟩

instance : (tensorReflected ι).IsClosedUnderIsomorphisms where
  of_iso := fun e ⟨d, u, hu⟩ =>
    ⟨d, e.inv ≫ u, (isTensorLocal _).comp_mem _ _ (isTensorLocal_of_isIso _) hu⟩

variable {ι} in
/-- Tensor reflections do not depend on equivalences of the subcategory. -/
theorem tensorReflected_comp {D' : Type*} [Category* D'] (E : D' ⥤ D) [E.EssSurj] {X : C}
    (h : tensorReflected ι X) : tensorReflected (E ⋙ ι) X := by
  obtain ⟨d, u, hu⟩ := h
  refine ⟨E.objPreimage d, u ≫ ι.map (E.objObjPreimageIso d).inv, fun Y => ?_⟩
  rintro _ ⟨e, rfl⟩
  exact (isTensorLocal _).comp_mem _ _ hu (isTensorLocal_of_isIso _) Y _ ⟨E.obj e, rfl⟩

/-- The unit and the tensor products of two objects of `D` have tensor reflections. -/
class ReflectsTensor : Prop where
  tensorReflected_unit : tensorReflected ι (𝟙_ C)
  tensorReflected_tensor (d d' : D) : tensorReflected ι (ι.obj d ⊗ ι.obj d')

instance [BraidedCategory C] [ReflectsTensor ι] : (tensorReflected ι).IsMonoidal where
  prop_unit := ReflectsTensor.tensorReflected_unit
  prop_tensor X X' := by
    rintro ⟨d, u, hu⟩ ⟨d', u', hu'⟩
    obtain ⟨e, v, hv⟩ := ReflectsTensor.tensorReflected_tensor (ι := ι) d d'
    exact ⟨e, (u ⊗ₘ u') ≫ v, (isTensorLocal (· ∈ Set.range ι.obj)).comp_mem _ _
      (MorphismProperty.tensorHom_mem _ _ _ hu hu') hv⟩

/-- The inclusion into the objects with a tensor reflection. -/
abbrev toReflected : D ⥤ (tensorReflected ι).FullSubcategory :=
  (tensorReflected ι).lift ι (tensorReflected_obj ι)

variable {ι}

theorem isLocal_hom_iff {X X' : (tensorReflected ι).FullSubcategory} (f : X ⟶ X') :
    isLocal (· ∈ Set.range ι.obj) f.hom ↔ isLocal (· ∈ Set.range (toReflected ι).obj) f := by
  let c (X : (tensorReflected ι).FullSubcategory) (e : D) :=
    (tensorReflected ι).fullyFaithfulι.homEquiv (X := X) (Y := (toReflected ι).obj e)
  refine ⟨?_, ?_⟩
  · rintro hf _ ⟨e, rfl⟩
    exact ((c X e).symm.bijective.comp (hf _ ⟨e, rfl⟩)).comp (c X' e).bijective
  · rintro hf _ ⟨e, rfl⟩
    exact ((c X e).bijective.comp (hf _ ⟨e, rfl⟩)).comp (c X' e).symm.bijective

/-- Local morphisms of objects with a tensor reflection are local after all tensor products. -/
theorem isTensorLocal_of_isLocal {X X' : C} (hX : tensorReflected ι X) (hX' : tensorReflected ι X')
    {f : X ⟶ X'} (hf : isLocal (· ∈ Set.range ι.obj) f) :
    isTensorLocal (· ∈ Set.range ι.obj) f := by
  obtain ⟨d, u, hu⟩ := hX
  obtain ⟨d', u', hu'⟩ := hX'
  obtain ⟨h, rfl⟩ : ∃ h, (f ≫ u') ≫ h = u := by
    obtain ⟨v, hv⟩ := (hf _ ⟨d, rfl⟩).2 u
    obtain ⟨h, hh⟩ := (isTensorLocal_le _ hu' _ ⟨d, rfl⟩).2 v
    exact ⟨h, (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) hh).trans hv)⟩
  have : IsIso h := (isLocal_iff_isIso _ h ⟨d', rfl⟩ ⟨d, rfl⟩).1 ((isLocal _).of_precomp _ _
    ((isLocal _).comp_mem _ _ hf (isTensorLocal_le _ hu')) (isTensorLocal_le _ hu))
  exact (isTensorLocal _).of_postcomp f u' hu'
    (((isTensorLocal _).cancel_right_of_respectsIso _ h).1 hu)

variable [ι.Full] [ι.Faithful]

/-- Morphisms from the tensor reflection of an object. -/
def reflectionEquiv (X : (tensorReflected ι).FullSubcategory) (e : D) :
    (X.property.choose ⟶ e) ≃ (X ⟶ (toReflected ι).obj e) :=
  (Functor.FullyFaithful.ofFullyFaithful ι).homEquiv.trans
    (((isTensorLocal_le _ X.property.choose_spec.choose_spec).homEquiv _ ⟨e, rfl⟩).trans
      ((tensorReflected ι).fullyFaithfulι.homEquiv (X := X) (Y := (toReflected ι).obj e)).symm)

theorem reflectionEquiv_comp (X : (tensorReflected ι).FullSubcategory) (e e' : D) (g : e ⟶ e')
    (h : X.property.choose ⟶ e) :
    reflectionEquiv X e' (h ≫ g) = reflectionEquiv X e h ≫ (toReflected ι).map g :=
  ObjectProperty.hom_ext _ ((congrArg (X.property.choose_spec.choose ≫ ·)
    (ι.map_comp h g)).trans (Category.assoc _ _ _).symm)

variable (ι)

/-- The tensor reflection. -/
def tensorReflection : (tensorReflected ι).FullSubcategory ⥤ D :=
  Adjunction.leftAdjointOfEquiv reflectionEquiv reflectionEquiv_comp

/-- The tensor reflection is left adjoint to the inclusion. -/
def tensorReflectionAdjunction : tensorReflection ι ⊣ toReflected ι :=
  Adjunction.adjunctionOfEquivLeft reflectionEquiv reflectionEquiv_comp

/-- The morphisms of objects with a tensor reflection that are local after all tensor products. -/
abbrev reflectedLocal : MorphismProperty (tensorReflected ι).FullSubcategory :=
  (isTensorLocal (· ∈ Set.range ι.obj)).inverseImage (tensorReflected ι).ι

instance : (tensorReflection ι).IsLocalization (reflectedLocal ι) := by
  have h : reflectedLocal ι = isLocal (· ∈ Set.range (toReflected ι).obj) := by
    ext X X' f
    rw [← isLocal_hom_iff]
    exact ⟨isTensorLocal_le _, isTensorLocal_of_isLocal X.property X'.property⟩
  rw [h]
  exact isLocalization_isLocal (tensorReflectionAdjunction ι)

variable [SymmetricCategory C] [ReflectsTensor ι]

/-- The category `D` with the reflected tensor product. -/
def Reflected : Type _ :=
  LocalizedMonoidal (tensorReflection ι) (reflectedLocal ι)
    (Iso.refl ((tensorReflection ι).obj (𝟙_ (tensorReflected ι).FullSubcategory)))

namespace Reflected

instance : Category (Reflected ι) :=
  inferInstanceAs (Category D)

instance : MonoidalCategory (Reflected ι) :=
  inferInstanceAs (MonoidalCategory (LocalizedMonoidal _ _ _))

instance : SymmetricCategory (Reflected ι) :=
  inferInstanceAs (SymmetricCategory (LocalizedMonoidal _ _ _))

/-- The tensor reflection, as a symmetric monoidal functor. -/
def reflection : (tensorReflected ι).FullSubcategory ⥤ Reflected ι :=
  tensorReflection ι

instance : (reflection ι).Braided :=
  inferInstanceAs (Localization.Monoidal.toMonoidalCategory (tensorReflection ι) (reflectedLocal ι)
    (Iso.refl ((tensorReflection ι).obj (𝟙_ (tensorReflected ι).FullSubcategory)))).Braided

/-- The inclusion of the category `D`. -/
def inclusion : Reflected ι ⥤ (tensorReflected ι).FullSubcategory :=
  toReflected ι

/-- The reflection is left adjoint to the inclusion. -/
def adjunction : reflection ι ⊣ inclusion ι :=
  tensorReflectionAdjunction ι

end Reflected

end CategoryTheory

end
