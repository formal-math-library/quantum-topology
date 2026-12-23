import Canon.AlgebraicTopology.Quasicategory.Presentable.Localization
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# The local unit of a smashing localisation

Let a strong monoidal functor `F` have a fully faithful right adjoint `G` and call an object local
if the unit of the adjunction is invertible at it.  If the product of a local object with any
object is local, then the adjunct `𝟙 ⟶ G 𝟙` of the comparison of units is idempotent, and tensoring
it with a local object gives an invertible map.

## Main results

* `CategoryTheory.Adjunction.isIso_map_unitAdjunct`: the map is inverted by `F`.
* `CategoryTheory.Adjunction.isIdempotentObject_unitAdjunct`: it is idempotent.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Adjunction

variable {C : Type u₁} [Category.{v₁} C] {B : Type u₂} [Category.{v₂} B]
  {F : C ⥤ B} {G : B ⥤ C} (adj : F ⊣ G) [G.Full] [G.Faithful]

omit [G.Full] [G.Faithful] in
/-- A map between local objects that `F` inverts is invertible. -/
theorem isIso_of_isIso_map_of_local {X Y : C} (f : X ⟶ Y) [IsIso (adj.unit.app X)]
    [IsIso (adj.unit.app Y)] [IsIso (F.map f)] : IsIso f := by
  have : IsIso (adj.unit.app X ≫ G.map (F.map f)) := inferInstance
  rw [show adj.unit.app X ≫ G.map (F.map f) = f ≫ adj.unit.app Y from
    (adj.unit.naturality f).symm] at this
  exact IsIso.of_isIso_comp_right f (adj.unit.app Y)

omit [G.Full] [G.Faithful] in
/-- `F` is bijective on maps into a local object. -/
theorem bijective_map_of_local (X : C) {Y : C} [IsIso (adj.unit.app Y)] :
    Function.Bijective fun f : X ⟶ Y => F.map f := by
  have n : ∀ k : X ⟶ Y, k ≫ adj.unit.app Y = adj.unit.app X ≫ G.map (F.map k) := fun k =>
    adj.unit.naturality k
  refine ⟨fun f g h => ?_, fun g => ⟨adj.unit.app X ≫ G.map g ≫ inv (adj.unit.app Y), ?_⟩⟩
  · rw [← cancel_mono (adj.unit.app Y), n, n]
    exact congrArg (adj.unit.app X ≫ G.map ·) h
  · refine (adj.homEquiv _ _).injective ?_
    rw [adj.homEquiv_unit, adj.homEquiv_unit, ← n]
    simp

variable [MonoidalCategory C] [MonoidalCategory B] [F.Monoidal]

/-- The adjunct of the comparison of units. -/
def unitAdjunct : 𝟙_ C ⟶ G.obj (𝟙_ B) :=
  adj.homEquiv _ _ (Functor.OplaxMonoidal.η F)

/-- `F` inverts the adjunct of the comparison of units. -/
theorem isIso_map_unitAdjunct : IsIso (F.map adj.unitAdjunct) := by
  have h : F.map adj.unitAdjunct ≫ adj.counit.app (𝟙_ B) = Functor.OplaxMonoidal.η F :=
    (adj.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
  have : IsIso (F.map adj.unitAdjunct ≫ adj.counit.app (𝟙_ B)) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (adj.counit.app (𝟙_ B))

variable (hideal : ∀ W X, IsIso (adj.unit.app W) → IsIso (adj.unit.app (W ⊗ X)))

omit [MonoidalCategory B] [F.Monoidal] in
include hideal in
/-- The product of any object with a local one is local. -/
theorem isIso_unit_app_tensor_right [BraidedCategory C] (X : C) {W : C}
    (hW : IsIso (adj.unit.app W)) : IsIso (adj.unit.app (X ⊗ W)) := by
  have := hideal W X hW
  exact (adj.isIso_unit_app_iff_mem_essImage).2
    ((Functor.essImage G).prop_of_iso (β_ W X) (adj.mem_essImage_of_unit_isIso _))

include hideal in
/-- Tensoring a map that `F` inverts with a local object gives an invertible map. -/
theorem isIso_whiskerRight_of_local [BraidedCategory C] {X Y : C} (f : X ⟶ Y)
    [IsIso (F.map f)] {W : C} (hW : IsIso (adj.unit.app W)) : IsIso (f ▷ W) := by
  have := adj.isIso_unit_app_tensor_right hideal X hW
  have := adj.isIso_unit_app_tensor_right hideal Y hW
  have : IsIso (F.map (f ▷ W)) := by
    rw [Functor.Monoidal.map_whiskerRight]
    infer_instance
  exact adj.isIso_of_isIso_map_of_local _

include hideal in
/-- **The adjunct of the comparison of units is idempotent.** -/
theorem isIdempotentObject_unitAdjunct [BraidedCategory C] :
    IsIdempotentObject adj.unitAdjunct := by
  have := adj.isIso_map_unitAdjunct
  have h : IsIso (adj.unitAdjunct ▷ G.obj (𝟙_ B)) :=
    adj.isIso_whiskerRight_of_local hideal _ inferInstance
  refine ⟨h, ?_⟩
  have e : G.obj (𝟙_ B) ◁ adj.unitAdjunct = (β_ (G.obj (𝟙_ B)) (𝟙_ C)).hom ≫
      adj.unitAdjunct ▷ G.obj (𝟙_ B) ≫ (β_ (G.obj (𝟙_ B)) (G.obj (𝟙_ B))).inv := by
    rw [← reassoc_of% (BraidedCategory.braiding_naturality_right (G.obj (𝟙_ B)) adj.unitAdjunct),
      Iso.hom_inv_id, Category.comp_id]
  rw [e]
  infer_instance

end CategoryTheory.Adjunction
