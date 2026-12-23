import Canon.CategoryTheory.Enriched.FunctorCategory
import Canon.CategoryTheory.Enriched.FunctorCategory.Sanity
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Category.Preorder


universe v

open CategoryTheory MonoidalCategory Opposite
open scoped MonoidalClosed

namespace HT.Witnesses.CategoryTheory.Enriched.FunctorCategory

section CoYoneda

variable {D : Type v} [EnrichedCategory (Type v) D] {M : Type v} [EnrichedCategory (Type v) M]

private theorem eComp_assoc_type {N : Type v} [EnrichedCategory (Type v) N] {a b c d : N}
    (f : a ⟶[Type v] b) (g : b ⟶[Type v] c) (h : c ⟶[Type v] d) :
    eComp (Type v) a b d (f, eComp (Type v) b c d (g, h)) =
      eComp (Type v) a c d (eComp (Type v) a b c (f, g), h) :=
  (@Category.assoc N (categoryOfEnrichedCategoryType N) a b c d f g h).symm

private theorem eComp_eId_left {N : Type v} [EnrichedCategory (Type v) N] {a b : N}
    (f : a ⟶[Type v] b) : eComp (Type v) a a b (eId (Type v) a PUnit.unit, f) = f :=
  @Category.id_comp N (categoryOfEnrichedCategoryType N) a b f

private theorem eComp_eId_right {N : Type v} [EnrichedCategory (Type v) N] {a b : N}
    (f : a ⟶[Type v] b) : eComp (Type v) a b b (f, eId (Type v) b PUnit.unit) = f :=
  @Category.comp_id N (categoryOfEnrichedCategoryType N) a b f

def representable (d₀ : D) : EnrichedFunctor (Type v) Dᵒᵖ (Type v) where
  obj d := d.unop ⟶[Type v] d₀
  map x y := ↾fun f => (↾fun g => eComp (Type v) y.unop x.unop d₀ (f, g) :
    (x.unop ⟶[Type v] d₀) ⟶ (y.unop ⟶[Type v] d₀))
  map_id x := by
    ext ⟨⟩
    refine ConcreteCategory.hom_ext (C := Type v) _ _ fun g => ?_
    exact eComp_eId_left g
  map_comp x y z := by
    ext ⟨f, f'⟩
    refine ConcreteCategory.hom_ext (C := Type v) _ _ fun g => ?_
    exact (eComp_assoc_type (N := D) (a := z.unop) (b := y.unop) (c := x.unop) f' f g).symm

def coYonedaCowedge (d₀ : D) (F : EnrichedFunctor (Type v) D M) :
    EnrichedCowedge (representable d₀) F where
  pt := F.obj d₀
  ι d := F.map d d₀
  condition d d' := by
    ext ⟨f, x⟩
    exact ConcreteCategory.congr_hom (F.map_comp d d' d₀) ⟨f, x⟩

theorem coYonedaCowedge_isUniversal (d₀ : D) (F : EnrichedFunctor (Type v) D M) :
    (coYonedaCowedge d₀ F).IsUniversal := by
  refine EnrichedCowedge.isUniversal_of_type _ fun c' => ?_
  refine ⟨↾fun _ => c'.ι d₀ (eId (Type v) d₀ PUnit.unit), fun d => ?_, fun g hg => ?_⟩
  · ext x
    have h := ConcreteCategory.congr_hom (c'.condition d d₀) ⟨x, eId (Type v) d₀ PUnit.unit⟩
    exact ((congrArg (fun y => c'.ι d y)
      (eComp_eId_right (N := D) (a := d) (b := d₀) x)).symm.trans h).symm
  · ext ⟨⟩
    have h := ConcreteCategory.congr_hom (hg d₀) (eId (Type v) d₀ PUnit.unit)
    have hid := ConcreteCategory.congr_hom (F.map_id d₀) PUnit.unit
    change eComp (Type v) _ _ _ (F.map d₀ d₀ (eId (Type v) d₀ PUnit.unit), g PUnit.unit) = _ at h
    change F.map d₀ d₀ (eId (Type v) d₀ PUnit.unit) = eId (Type v) (F.obj d₀) PUnit.unit at hid
    rw [hid] at h
    exact (eComp_eId_left (N := M) (a := F.obj d₀) (b := c'.pt) (g PUnit.unit)).symm.trans h

theorem hasEnrichedCoend_coYoneda (d₀ : D) (F : EnrichedFunctor (Type v) D M) :
    HasEnrichedCoend (representable d₀) F :=
  ⟨⟨coYonedaCowedge d₀ F, coYonedaCowedge_isUniversal d₀ F⟩⟩

end CoYoneda

instance enrichedCategoryFinTwo : EnrichedCategory (Type) (Fin 2) :=
  enrichedCategoryTypeOfCategory (Fin 2)

instance enrichedCategoryFinThree : EnrichedCategory (Type) (Fin 3) :=
  enrichedCategoryTypeOfCategory (Fin 3)

theorem nonempty_enrichedFunctorCategory_finTwo_finThree :
    Nonempty (EnrichedFunctorCategory (Type) (Fin 2) (Fin 3)) :=
  CategoryTheory.EnrichedSanity.nonempty_enrichedFunctorCategory_type

def coYonedaCowedgeFinThree :
    EnrichedCowedge (representable (1 : Fin 3)) (EnrichedFunctor.id (Type) (Fin 3)) :=
  coYonedaCowedge 1 (EnrichedFunctor.id (Type) (Fin 3))

theorem hasEnrichedCoend_finThree :
    HasEnrichedCoend (representable (1 : Fin 3)) (EnrichedFunctor.id (Type) (Fin 3)) :=
  hasEnrichedCoend_coYoneda 1 _

end HT.Witnesses.CategoryTheory.Enriched.FunctorCategory
