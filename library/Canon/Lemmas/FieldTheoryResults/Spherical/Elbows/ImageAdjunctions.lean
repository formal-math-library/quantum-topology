/-
Adjunctions which are images of exact pairings, and commutations past them.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.ConjugateLoop
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.CobordismLow.DimensionTwo.Bend
import Mathlib.CategoryTheory.Bicategory.End

/-!
# Adjunctions from exact pairings

A monoidal functor into the endomorphisms of an object of a bicategory carries exact pairings to
adjunctions, pairs of morphisms with the same mate to conjugate cells and tensor products of
pairings to composite adjunctions. A family of commutations which carries the units of two
adjunctions past the 1-morphisms of the other has conjugate commutations.

## Main definitions and results

* `FieldTheoryResults.Spherical.imageAdjunction`: the adjunction of the image of a pairing.
* `FieldTheoryResults.Spherical.conjugateEquiv_map`: images of mates are conjugates.
* `FieldTheoryResults.Spherical.unit_imageAdjunction_tensor`: the unit at a tensor product of pairings.
* `FieldTheoryResults.Spherical.conjugateEquiv_commute`: **conjugates of commutations are commutations.**
-/

open CategoryTheory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace FieldTheoryResults.Spherical

universe w v u v₁ u₁

variable {B : Type u} [Bicategory.{w, v} B] {a b : B}

section

open Bicategory
open scoped Bicategory

/-- A cell between right adjoints with the equation of units is the conjugate. -/
theorem conjugateEquiv_eq_of_unit {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a} (adj₁ : l₁ ⊣ r₁)
    (adj₂ : l₂ ⊣ r₂) {α : l₂ ⟶ l₁} {β : r₁ ⟶ r₂}
    (h : adj₁.unit ≫ l₁ ◁ β = adj₂.unit ≫ α ▷ r₂) : conjugateEquiv adj₁ adj₂ α = β :=
  (adj₁.comp_whiskerLeft_unit_bijective r₂).1
    ((Adjunction.unit_conjugateEquiv adj₁ adj₂ α).trans h.symm)

end

section Monoidal

open MonoidalCategory

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] {E : Type*} [Category E]
  [MonoidalCategory E] (F : D ⥤ E) [F.Monoidal] (X Y X₂ Y₂ : D) [ExactPairing X Y]
  [ExactPairing X₂ Y₂]

/-- The image of the coevaluation at a tensor product of pairings. -/
theorem map_tensor_coevaluation :
    (ε F ≫ F.map (η_ (X ⊗ X₂) (Y₂ ⊗ Y)) ≫ δ F (X ⊗ X₂) (Y₂ ⊗ Y)) ≫
        F.obj (X ⊗ X₂) ◁ δ F Y₂ Y =
      ((ε F ≫ F.map (η_ X Y) ≫ δ F X Y) ⊗≫
        F.obj X ◁ (ε F ≫ F.map (η_ X₂ Y₂) ≫ δ F X₂ Y₂) ▷ F.obj Y ⊗≫ 𝟙 _) ≫
          μ F X X₂ ▷ (F.obj Y₂ ⊗ F.obj Y) := by
  have e : η_ (X ⊗ X₂) (Y₂ ⊗ Y) = η_ X Y ≫ X ◁ ((λ_ Y).inv ≫ η_ X₂ Y₂ ▷ Y ≫ (α_ _ _ _).hom) ≫
      (α_ _ _ _).inv := by
    rw [ExactPairing.tensor_coevaluation]
    monoidal
  simp only [e, F.map_comp, Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_leftUnitor_inv, Category.assoc, monoidalComp,
    MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
  simp
  rw [← whisker_exchange, ← associator_inv_naturality_right_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc (F.obj X) (F.obj X₂ ◁ μ F Y₂ Y),
    ← MonoidalCategory.whiskerLeft_comp (F.obj X₂), Functor.Monoidal.μ_δ]
  monoidal

end Monoidal

section Image

open MonoidalCategory
open Bicategory (conjugateEquiv)

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] (F : D ⥤ (a ⟶ a)) [F.Monoidal]
  (X Y : D) [ExactPairing X Y]

/-- The adjunction of the image of an exact pairing. -/
def imageAdjunction : Bicategory.Adjunction (F.obj X) (F.obj Y) where
  unit := ε F ≫ F.map (η_ X Y) ≫ δ F X Y
  counit := μ F Y X ≫ F.map (ε_ X Y) ≫ η F
  left_triangle := by
    have h := (Functor.Monoidal.mapExactPairing F X Y).evaluation_coevaluation'
    refine Eq.trans ?_ h
    change _ = (ε F ≫ F.map (η_ X Y) ≫ δ F X Y) ▷ _ ≫ (α_ _ _ _).hom ≫
      _ ◁ (μ F Y X ≫ F.map (ε_ X Y) ≫ η F)
    simp [Bicategory.leftZigzag, bicategoricalComp]
  right_triangle := by
    have h := (Functor.Monoidal.mapExactPairing F X Y).coevaluation_evaluation'
    refine Eq.trans ?_ h
    change _ = _ ◁ (ε F ≫ F.map (η_ X Y) ≫ δ F X Y) ≫ (α_ _ _ _).inv ≫
      (μ F Y X ≫ F.map (ε_ X Y) ≫ η F) ▷ _
    simp [Bicategory.rightZigzag, bicategoricalComp]

/-- **Images of mates are conjugates.** -/
theorem conjugateEquiv_map {X' Y' : D} [ExactPairing X' Y'] (f : X ⟶ X') (g : Y' ⟶ Y)
    (h : η_ X' Y' ≫ X' ◁ g = η_ X Y ≫ f ▷ Y) :
    conjugateEquiv (imageAdjunction F X' Y') (imageAdjunction F X Y) (F.map f) = F.map g := by
  refine conjugateEquiv_eq_of_unit _ _ ?_
  change (ε F ≫ F.map (η_ X' Y') ≫ δ F X' Y') ≫ F.obj X' ◁ F.map g =
    (ε F ≫ F.map (η_ X Y) ≫ δ F X Y) ≫ F.map f ▷ F.obj Y
  simp only [Category.assoc]
  rw [δ_natural_right F, δ_natural_left F, ← F.map_comp_assoc, h, F.map_comp_assoc]

variable {X₂ Y₂ : D} [ExactPairing X₂ Y₂]

/-- **The unit at a tensor product of pairings** is that of the composite adjunction, through the
tensorators. -/
theorem unit_imageAdjunction_tensor :
    (imageAdjunction F (X ⊗ X₂) (Y₂ ⊗ Y)).unit ≫
        F.obj (X ⊗ X₂) ◁ δ F Y₂ Y =
      ((imageAdjunction F X Y).comp (imageAdjunction F X₂ Y₂)).unit ≫
        μ F X X₂ ▷ (F.obj Y₂ ⊗ F.obj Y) := by
  refine (map_tensor_coevaluation F X Y X₂ Y₂).trans ?_
  simp [imageAdjunction, monoidalComp, bicategoricalComp]

end Image

open Bicategory in
open scoped Bicategory in
/-- **Conjugates of commutations are commutations.** The commutations carry the unit of each of
two adjunctions past a 1-morphism of the other. -/
theorem conjugateEquiv_commute {V U W W' : a ⟶ a} (aV : V ⊣ U) (aW : W ⊣ W')
    (vw : V ≫ W ≅ W ≫ V) (uw : U ≫ W ≅ W ≫ U) (uw' : U ≫ W' ≅ W' ≫ U)
    (hV : (ρ_ W).inv ≫ W ◁ aV.unit ≫ (α_ W V U).inv ≫ vw.inv ▷ U ≫ (α_ V W U).hom =
      (λ_ W).inv ≫ aV.unit ▷ W ≫ (α_ V U W).hom ≫ V ◁ uw.hom)
    (hW : (ρ_ U).inv ≫ U ◁ aW.unit ≫ (α_ U W W').inv ≫ uw.hom ▷ W' ≫ (α_ W U W').hom ≫
        W ◁ uw'.hom =
      (λ_ U).inv ≫ aW.unit ▷ U ≫ (α_ W W' U).hom) :
    conjugateEquiv (aV.comp aW) (aW.comp aV) vw.inv = uw'.inv := by
  refine conjugateEquiv_eq_of_unit _ _ ?_
  simp only [Bicategory.Adjunction.comp_unit, Bicategory.Adjunction.compUnit]
  have hW' : (λ_ U).inv ≫ aW.unit ▷ U ≫ (α_ W W' U).hom ≫ W ◁ uw'.inv =
      (ρ_ U).inv ≫ U ◁ aW.unit ≫ (α_ U W W').inv ≫ uw.hom ▷ W' ≫ (α_ W U W').hom := by
    rw [← reassoc_of% hW]
    simp
  symm
  calc
    _ = 𝟙 _ ⊗≫ aW.unit ⊗≫
          ((ρ_ W).inv ≫ W ◁ aV.unit ≫ (α_ W V U).inv ≫ vw.inv ▷ U ≫ (α_ V W U).hom) ▷ W' ⊗≫
            𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 a ◁ aW.unit ≫ aV.unit ▷ (W ≫ W')) ⊗≫ V ◁ uw.hom ▷ W' ⊗≫ 𝟙 _ := by
      rw [hV]; bicategory
    _ = 𝟙 _ ⊗≫ aV.unit ⊗≫ V ◁ ((ρ_ U).inv ≫ U ◁ aW.unit ≫ (α_ U W W').inv ≫ uw.hom ▷ W' ≫
          (α_ W U W').hom) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = _ := by
      rw [← hW']; bicategory

end FieldTheoryResults.Spherical
