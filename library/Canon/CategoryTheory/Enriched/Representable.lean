import Canon.CategoryTheory.Enriched.FunctorCategory
import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
import Mathlib.Topology.Category.TopCat.Monoidal


universe w v u u₁

open CategoryTheory MonoidalCategory Limits

namespace CategoryTheory

class Functor.IsBasedContinuous {C : Type u} [Category.{v} C]
    [EnrichedOrdinaryCategory TopCat.{v} C] [HasZeroMorphisms C] {D : Type u₁} [Category.{v} D]
    [EnrichedOrdinaryCategory TopCat.{v} D] [HasZeroMorphisms D] (F : C ⥤ D) : Prop
    extends F.PreservesZeroMorphisms where
  exists_continuous (X Y : C) : ∃ φ : (X ⟶[TopCat.{v}] Y) ⟶ (F.obj X ⟶[TopCat.{v}] F.obj Y),
    ∀ f : X ⟶ Y, eHomEquiv TopCat.{v} (F.map f) = eHomEquiv TopCat.{v} f ≫ φ

section Representable

variable (V : Type u) [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]
  {J : Type u₁} [EnrichedCategory V J]

attribute [local instance] MonoidalClosed.enrichedCategorySelf

def closedEnrichedCoyoneda (j : J) : EnrichedFunctor V J V where
  obj k := j ⟶[V] k
  map k l := MonoidalClosed.curry (eComp V j k l)
  map_id k := by
    rw [← MonoidalClosed.curry_natural_left, MonoidalClosed.enrichedCategorySelf_id,
      MonoidalClosed.id_eq]
    congr 1
    rw [← cancel_epi (ρ_ _).inv]
    simp only [e_comp_id, Iso.inv_hom_id]
  map_comp k l m := by
    have key : ∀ {A B E X Y : V} (a : A ⊗ X ⟶ B) (b : B ⊗ Y ⟶ E),
        A ◁ (MonoidalClosed.curry a ⊗ₘ MonoidalClosed.curry b) ≫
          MonoidalClosed.compTranspose A B E = (α_ A X Y).inv ≫ a ▷ Y ≫ b := by
      intro A B E X Y a b
      rw [MonoidalClosed.compTranspose_eq, tensorHom_def, MonoidalCategory.whiskerLeft_comp,
        Category.assoc, associator_inv_naturality_right_assoc,
        associator_inv_naturality_middle_assoc, whisker_exchange_assoc,
        ← comp_whiskerRight_assoc, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
      exact congrArg (fun t => (α_ A X Y).inv ≫ a ▷ Y ≫ t)
        ((MonoidalClosed.uncurry_eq (MonoidalClosed.curry b)).symm.trans
          (MonoidalClosed.uncurry_curry b))
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_natural_left, MonoidalClosed.enrichedCategorySelf_comp,
      MonoidalClosed.comp_eq, MonoidalClosed.uncurry_curry]
    exact (e_assoc V j k l m).symm.trans (key _ _).symm

def EnrichedFunctor.fromCoyonedaTensor (Y : EnrichedFunctor V J V) (i j : J) :
    Y.obj i ⊗ (i ⟶[V] j) ⟶ Y.obj j :=
  MonoidalClosed.uncurry (Y.map i j)

end Representable

section Coend

variable (V : Type u) [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V]
  [MonoidalClosed V] {J : Type u₁} [EnrichedCategory V J]

attribute [local instance] MonoidalClosed.enrichedCategorySelf

open Opposite

def EnrichedFunctor.coyonedaCowedge (Y : EnrichedFunctor V J V) (j : J) :
    EnrichedCowedge (closedEnrichedCoyoneda V (op j)) Y where
  pt := Y.obj j
  ι i := Y.map i j
  condition i i' := by
    change (MonoidalClosed.curry (eComp V (op j) (op i') (op i)) ▷ _ ≫ (β_ _ _).inv ≫
        (ihom.ev _).app _) ≫ Y.map i j = _
    rw [Category.assoc, Category.assoc, BraidedCategory.braiding_inv_naturality_left_assoc,
      ← Category.assoc _ ((ihom.ev _).app _), ← MonoidalClosed.uncurry_eq,
      MonoidalClosed.uncurry_curry, eComp_op_eq, Category.assoc]
    exact (Iso.inv_hom_id_assoc _ _).trans (Y.map_comp i i' j)

noncomputable def EnrichedFunctor.fromCoyonedaCoend (Y : EnrichedFunctor V J V) (j : J)
    [h : HasEnrichedCoend (closedEnrichedCoyoneda V (op j)) Y] :
    enrichedCoend (closedEnrichedCoyoneda V (op j)) Y ⟶ (Y.coyonedaCowedge V j).pt :=
  MonoidalClosed.uncurry'
    (h.exists_isUniversal.choose_spec.underlying (Y.coyonedaCowedge V j)).exists.choose

end Coend

end CategoryTheory
