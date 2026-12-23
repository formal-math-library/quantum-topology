import Canon.Lemmas.DouglasReutter.LoopTrace
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Closed traces in a braided category

In a braided category an object `X` with an exact pairing `(η, ev)` has a closed trace
`η ≫ g ▷ X' ≫ β ≫ ev`, which does not depend on the pairing.  A second counit
`ε : X ⊗ X' ⟶ 𝟙` of the same pair is determined by the curl that it gives to `X`, and closing
an endomorphism with `η` and `ε` is the closed trace of its composite with this curl.

## Main results

* `DouglasReutter.LoopTrace.counit_eq_of_curl`: the counit from the curl.
* `DouglasReutter.LoopTrace.comp_counit_eq_closedTrace`: traces as closed traces.
* `DouglasReutter.LoopTrace.map_closedTrace`: braided functors preserve closed traces.
-/

universe v u v' u'

namespace DouglasReutter.LoopTrace

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X X' : C} [ExactPairing X X']

/-- A morphism out of `X' ⊗ X` is recovered from the morphism it gives on `X` by `η`. -/
theorem eq_whiskerLeft_comp_evaluation (γ : X' ⊗ X ⟶ 𝟙_ C) :
    γ = X' ◁ ((λ_ X).inv ≫ η_ X X' ▷ X ≫ (α_ X X' X).hom ≫ X ◁ γ ≫ (ρ_ X).hom) ≫ ε_ X X' := by
  calc
    γ = 𝟙 _ ⊗≫ (X' ◁ η_ X X' ⊗≫ ε_ X X' ▷ X') ▷ X ⊗≫ γ := by
      rw [ExactPairing.coevaluation_evaluation'']
      monoidal
    _ = 𝟙 _ ⊗≫ (X' ◁ η_ X X') ▷ X ⊗≫ (ε_ X X' ▷ (X' ⊗ X) ≫ 𝟙_ C ◁ γ) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (X' ◁ η_ X X') ▷ X ⊗≫ ((X' ⊗ X) ◁ γ ≫ ε_ X X' ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
    _ = _ := by monoidal

variable [BraidedCategory C]

/-- The curl of a counit is the morphism that it gives on `X` after an inverse crossing. -/
theorem curl_eq (ε : X ⊗ X' ⟶ 𝟙_ C) :
    curl (η_ X X') ε =
      (λ_ X).inv ≫ η_ X X' ▷ X ≫ (α_ X X' X).hom ≫ X ◁ ((β_ X X').inv ≫ ε) ≫ (ρ_ X).hom := by
  have h := BraidedCategory.braiding_naturality_right X (η_ X X')
  rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right] at h
  have hx : (β_ X X).hom ▷ X' ≫ (α_ X X X').hom =
      ((β_ X X).hom ▷ X' ≫ (α_ X X X').hom ≫ X ◁ (β_ X X').hom) ≫ X ◁ (β_ X X').inv := by
    simp
  rw [curl, loopTrace, reassoc_of% hx]
  calc
    _ = (ρ_ X).inv ≫ (X ◁ η_ X X' ≫ (α_ X X X').inv ≫ (β_ X X).hom ▷ X' ≫ (α_ X X X').hom ≫
          X ◁ (β_ X X').hom ≫ (α_ X X' X).inv) ≫ (α_ X X' X).hom ≫ X ◁ (β_ X X').inv ≫
          X ◁ ε ≫ (ρ_ X).hom := by simp
    _ = _ := by
      rw [h]
      simp

/-- A counit of a pair with an exact pairing is determined by its curl. -/
theorem counit_eq_of_curl (ε : X ⊗ X' ⟶ 𝟙_ C) :
    ε = (β_ X X').hom ≫ X' ◁ curl (η_ X X') ε ≫ ε_ X X' := by
  rw [curl_eq, ← eq_whiskerLeft_comp_evaluation, Iso.hom_inv_id_assoc]

/-- The closed trace of an endomorphism, through a crossing and the evaluation. -/
def closedTrace (X X' : C) [ExactPairing X X'] (g : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ X X' ≫ g ▷ X' ≫ (β_ X X').hom ≫ ε_ X X'

/-- Closing with a unit and any counit is the closed trace of the composite with the curl. -/
theorem comp_counit_eq_closedTrace (ε : X ⊗ X' ⟶ 𝟙_ C) (g : X ⟶ X) :
    η_ X X' ≫ g ▷ X' ≫ ε = closedTrace X X' (g ≫ curl (η_ X X') ε) := by
  conv_lhs => rw [counit_eq_of_curl ε]
  rw [closedTrace, comp_whiskerRight, Category.assoc,
    ← BraidedCategory.braiding_naturality_left_assoc]

omit [BraidedCategory C] in
/-- A counit with which a second unit straightens the strand of `X` comes from the evaluation. -/
theorem counit_factor {Z : C} (δ : 𝟙_ C ⟶ X ⊗ Z) (δ' : Z ⊗ X ⟶ 𝟙_ C)
    (hz : δ ▷ X ≫ (α_ X Z X).hom ≫ X ◁ δ' = (λ_ X).hom ≫ (ρ_ X).inv) (u : X' ⟶ Z)
    (hu : η_ X X' ≫ X ◁ u = δ) : u ▷ X ≫ δ' = ε_ X X' := by
  rw [eq_whiskerLeft_comp_evaluation (u ▷ X ≫ δ')]
  have : η_ X X' ▷ X ≫ (α_ X X' X).hom ≫ X ◁ (u ▷ X ≫ δ') = (λ_ X).hom ≫ (ρ_ X).inv := by
    rw [whiskerLeft_comp, ← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc, hu, hz]
  rw [reassoc_of% this]
  simp

/-- The closed trace does not depend on the pairing. -/
theorem closedTrace_eq {Z : C} (δ : 𝟙_ C ⟶ X ⊗ Z) (δ' : Z ⊗ X ⟶ 𝟙_ C)
    (hz : δ ▷ X ≫ (α_ X Z X).hom ≫ X ◁ δ' = (λ_ X).hom ≫ (ρ_ X).inv) (g : X ⟶ X) :
    δ ≫ g ▷ Z ≫ (β_ X Z).hom ≫ δ' = closedTrace X X' g := by
  obtain ⟨u, hu⟩ : ∃ u : X' ⟶ Z, η_ X X' ≫ X ◁ u = δ :=
    ⟨_, unit_factor (η_ X X') (ε_ X X') (ExactPairing.evaluation_coevaluation X X') δ⟩
  rw [← hu, Category.assoc, whisker_exchange_assoc,
    BraidedCategory.braiding_naturality_right_assoc, counit_factor δ δ' hz u hu, closedTrace]

/-- The closed trace does not change along an isomorphism. -/
theorem closedTrace_conj {Y Y' : C} [ExactPairing Y Y'] (e : X ≅ Y) (g : X ⟶ X) :
    closedTrace Y Y' (e.inv ≫ g ≫ e.hom) = closedTrace X X' g := by
  have hz : (η_ X X' ≫ e.hom ▷ X') ▷ Y ≫ (α_ Y X' Y).hom ≫ Y ◁ (X' ◁ e.inv ≫ ε_ X X') =
      (λ_ Y).hom ≫ (ρ_ Y).inv := by
    calc
      _ = η_ X X' ▷ Y ≫ ((X ⊗ X') ◁ e.inv ≫ (e.hom ▷ X') ▷ X) ≫ (α_ Y X' X).hom ≫
            Y ◁ ε_ X X' := by
        rw [whisker_exchange, comp_whiskerRight, whiskerLeft_comp]
        simp only [Category.assoc]
        rw [← associator_naturality_right_assoc]
      _ = 𝟙_ C ◁ e.inv ≫ (η_ X X' ▷ X ≫ (α_ X X' X).hom ≫ X ◁ ε_ X X') ≫
            e.hom ▷ 𝟙_ C := by
        simp only [Category.assoc]
        rw [whisker_exchange e.hom (ε_ X X'), whisker_exchange_assoc (η_ X X') e.inv,
          associator_naturality_left_assoc]
      _ = _ := by
        rw [ExactPairing.evaluation_coevaluation]
        simp
  rw [← closedTrace_eq (X := Y) _ _ hz, closedTrace, Category.assoc, ← comp_whiskerRight_assoc,
    Iso.hom_inv_id_assoc, comp_whiskerRight, Category.assoc,
    BraidedCategory.braiding_naturality_left_assoc, ← whiskerLeft_comp_assoc, Iso.hom_inv_id,
    whiskerLeft_id, Category.id_comp]

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal in
/-- A braided functor carries the closed trace to the closed trace of the image. -/
theorem map_closedTrace {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D]
    (F : C ⥤ D) [F.Braided] {W : D} [ExactPairing (F.obj X) W] (g : X ⟶ X) :
    F.map (closedTrace X X' g) = η F ≫ closedTrace (F.obj X) W (F.map g) ≫ ε F := by
  rw [← closedTrace_eq (X := F.obj X) (ε F ≫ F.map (η_ X X') ≫ δ F X X')
    (μ F X' X ≫ F.map (ε_ X X') ≫ η F) ?_ (F.map g), closedTrace]
  · simp
  · have h := congrArg F.map (ExactPairing.evaluation_coevaluation X X')
    simp only [Functor.map_comp, map_whiskerRight, map_whiskerLeft, map_associator,
      map_leftUnitor, map_rightUnitor_inv, Category.assoc] at h
    simp only [μ_δ_assoc] at h
    rw [cancel_epi, ← cancel_mono (δ F X (𝟙_ C))] at h
    simp only [Category.assoc, μ_δ, Category.comp_id] at h
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% h]
    simp

end DouglasReutter.LoopTrace
