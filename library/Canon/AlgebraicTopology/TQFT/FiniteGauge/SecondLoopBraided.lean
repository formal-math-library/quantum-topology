import Canon.AlgebraicTopology.TQFT.FiniteGauge.GroupoidRing
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.DayConvolution.Braided
import Mathlib.CategoryTheory.Monoidal.DayConvolution.DayFunctor


noncomputable section

open CategoryTheory MonoidalCategory DayFunctor Limits
open scoped ExternalProduct

universe u

namespace GroupoidRing.BraidedPostnikovData


instance preservesColimitsOfShape_tensorRight {R : Type u} [CommRing R] {J : Type*} [Category J]
    (v : ModuleCat.{u} R) : PreservesColimitsOfShape J (tensorRight v) :=
  preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight v)

section DayBraiding

variable {C : Type*} [Category C] [MonoidalCategory C]
  {V : Type*} [Category V] [MonoidalCategory V]
  [∀ (F G : C ⥤ V), (tensor C).HasPointwiseLeftKanExtension (F ⊠ G)]
  [(Functor.fromPUnit.{0} <| 𝟙_ C).HasPointwiseLeftKanExtension
      (Functor.fromPUnit.{0} <| 𝟙_ V)]
  [∀ (v : V) (d : C), PreservesColimitsOfShape (CostructuredArrow (tensor C) d) (tensorLeft v)]
  [∀ (v : V) (d : C), PreservesColimitsOfShape (CostructuredArrow (tensor C) d) (tensorRight v)]
  [∀ (v : V) (d : C), PreservesColimitsOfShape
      (CostructuredArrow (Functor.fromPUnit.{0} <| 𝟙_ C) d) (tensorLeft v)]
  [∀ (v : V) (d : C), PreservesColimitsOfShape
      (CostructuredArrow (Functor.fromPUnit.{0} <| 𝟙_ C) d) (tensorRight v)]
  [∀ (v : V) (d : C × C), PreservesColimitsOfShape
      (CostructuredArrow ((𝟭 C).prod <| Functor.fromPUnit.{0} <| 𝟙_ C) d) (tensorRight v)]
  [∀ (v : V) (d : C × C), PreservesColimitsOfShape
      (CostructuredArrow ((tensor C).prod (𝟭 C)) d) (tensorRight v)]

open LawfulDayConvolutionMonoidalCategoryStruct

attribute [local instance] LawfulDayConvolutionMonoidalCategoryStruct.convolution
  LawfulDayConvolutionMonoidalCategoryStruct.convolution₂
  LawfulDayConvolutionMonoidalCategoryStruct.convolution₂'

theorem ι_map_whiskerRight {F F' : C ⊛⥤ V} (f : F ⟶ F') (G : C ⊛⥤ V) :
    (ι C V (C ⊛⥤ V)).map (f ▷ G) =
      DayConvolution.map ((ι C V (C ⊛⥤ V)).map f) (𝟙 ((ι C V (C ⊛⥤ V)).obj G)) := by
  rw [← tensorHom_id, ι_map_tensorHom_hom_eq_tensorHom, CategoryTheory.Functor.map_id]

theorem ι_map_whiskerLeft (F : C ⊛⥤ V) {G G' : C ⊛⥤ V} (f : G ⟶ G') :
    (ι C V (C ⊛⥤ V)).map (F ◁ f) =
      DayConvolution.map (𝟙 ((ι C V (C ⊛⥤ V)).obj F)) ((ι C V (C ⊛⥤ V)).map f) := by
  rw [← id_tensorHom, ι_map_tensorHom_hom_eq_tensorHom, CategoryTheory.Functor.map_id]

theorem ι_map_associator_inv (F G H : C ⊛⥤ V) :
    (ι C V (C ⊛⥤ V)).map (α_ F G H).inv = (DayConvolution.associator ((ι C V (C ⊛⥤ V)).obj F)
      ((ι C V (C ⊛⥤ V)).obj G) ((ι C V (C ⊛⥤ V)).obj H)).inv :=
  congrArg Iso.inv (Iso.ext (ι_map_associator_hom_eq_associator_hom
    (C := C) (V := V) (D := C ⊛⥤ V) F G H) : (ι C V (C ⊛⥤ V)).mapIso (α_ F G H) = _)

variable [BraidedCategory C] [BraidedCategory V]

instance dayBraided : BraidedCategory (C ⊛⥤ V) where
  braiding F G :=
    { hom := ⟨(DayConvolution.braiding ((ι C V (C ⊛⥤ V)).obj F)
        ((ι C V (C ⊛⥤ V)).obj G)).hom⟩
      inv := ⟨(DayConvolution.braiding ((ι C V (C ⊛⥤ V)).obj F)
        ((ι C V (C ⊛⥤ V)).obj G)).inv⟩
      hom_inv_id := DayFunctor.hom_ext (Iso.hom_inv_id _)
      inv_hom_id := DayFunctor.hom_ext (Iso.inv_hom_id _) }
  braiding_naturality_right F G H f := (ι C V (C ⊛⥤ V)).map_injective (by
    rw [Functor.map_comp, Functor.map_comp, ι_map_whiskerLeft, ι_map_whiskerRight]
    exact DayConvolution.braiding_naturality_right _ _)
  braiding_naturality_left f H := (ι C V (C ⊛⥤ V)).map_injective (by
    rw [Functor.map_comp, Functor.map_comp, ι_map_whiskerLeft, ι_map_whiskerRight]
    exact DayConvolution.braiding_naturality_left _ _)
  hexagon_forward F G H := (ι C V (C ⊛⥤ V)).map_injective (by
    simp only [Functor.map_comp, ι_map_whiskerLeft, ι_map_whiskerRight,
      ι_map_associator_hom_eq_associator_hom]
    exact DayConvolution.hexagon_forward _ _ _)
  hexagon_reverse F G H := (ι C V (C ⊛⥤ V)).map_injective (by
    simp only [Functor.map_comp, ι_map_whiskerLeft, ι_map_whiskerRight, ι_map_associator_inv]
    exact DayConvolution.hexagon_reverse _ _ _)

end DayBraiding


variable (K : Type u) [CommRing K] {B C : Type u} [CommGroup B] [CommGroup C]

def vectBraidedTensorCat (d : BraidedPostnikovData B C) : BraidedTensorCat :=
  ⟨d.Obj ⊛⥤ ModuleCat.{u} K⟩

end GroupoidRing.BraidedPostnikovData
