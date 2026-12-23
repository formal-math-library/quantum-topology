/-
Biproducts in full subcategories and in the target of an additive functor.
-/
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Biproducts in full subcategories and along additive functors

* `CategoryTheory.hasBinaryBiproduct_fullSubcategory`: a full subcategory that contains a direct sum
  of two of its objects has their biproduct.
* `CategoryTheory.hasFiniteBiproducts_of_surjective`: finite biproducts pass along an additive
  functor that is surjective on objects.
-/

open CategoryTheory CategoryTheory.Limits

open scoped ZeroObject

universe v u v' u'

namespace CategoryTheory

section Generic

variable {C : Type u} [Category.{v} C] [Preadditive C] {D : Type u'} [Category.{v'} D]
  [Preadditive D]

/-- A direct sum of two objects of a full subcategory, taken in the ambient category, is a
biproduct in the subcategory when it belongs to it. -/
theorem hasBinaryBiproduct_fullSubcategory (K : ObjectProperty C) {X Y : K.FullSubcategory}
    (b : BinaryBicone X.obj Y.obj) (hb : b.IsBilimit) (h : K b.pt) : HasBinaryBiproduct X Y :=
  HasBinaryBiproduct.mk
    ⟨{  pt := ⟨b.pt, h⟩
        fst := K.homMk b.fst
        snd := K.homMk b.snd
        inl := K.homMk b.inl
        inr := K.homMk b.inr
        inl_fst := by ext; exact b.inl_fst
        inl_snd := by ext; exact b.inl_snd
        inr_fst := by ext; exact b.inr_fst
        inr_snd := by ext; exact b.inr_snd },
      isBinaryBilimitOfTotal _ (by ext; exact IsBilimit.binary_total hb)⟩

/-- An additive functor sends a biproduct of two objects to a biproduct of their images. -/
theorem hasBinaryBiproduct_map (F : C ⥤ D) [F.Additive] {X Y : C} (b : BinaryBicone X Y)
    (hb : b.IsBilimit) : HasBinaryBiproduct (F.obj X) (F.obj Y) :=
  HasBinaryBiproduct.mk
    ⟨F.mapBinaryBicone b, isBinaryBilimitOfTotal _ (by
      change F.map b.fst ≫ F.map b.inl + F.map b.snd ≫ F.map b.inr = 𝟙 (F.obj b.pt)
      rw [← F.map_comp, ← F.map_comp, ← F.map_add, IsBilimit.binary_total hb, F.map_id])⟩

/-- A preadditive category with binary biproducts and a zero object has finite biproducts. -/
theorem hasFiniteBiproducts_of_hasBinaryBiproducts [HasBinaryBiproducts C] [HasZeroObject C] :
    HasFiniteBiproducts C :=
  have : HasFiniteProducts C := hasFiniteProducts_of_has_binary_and_terminal
  HasFiniteBiproducts.of_hasFiniteProducts

/-- The target of an additive functor that is surjective on objects has finite biproducts when
the source has binary biproducts and a zero object. -/
theorem hasFiniteBiproducts_of_surjective (F : C ⥤ D) [F.Additive]
    (hF : Function.Surjective F.obj) [HasBinaryBiproducts C] [HasZeroObject C] :
    HasFiniteBiproducts D := by
  have h2 : HasBinaryBiproducts D := ⟨fun A B => by
    obtain ⟨X, rfl⟩ := hF A
    obtain ⟨Y, rfl⟩ := hF B
    exact hasBinaryBiproduct_map F _ (BinaryBiproduct.isBilimit X Y)⟩
  have h0 : HasZeroObject D := ⟨⟨F.obj 0, F.map_isZero (isZero_zero C)⟩⟩
  exact hasFiniteBiproducts_of_hasBinaryBiproducts

end Generic

end CategoryTheory
