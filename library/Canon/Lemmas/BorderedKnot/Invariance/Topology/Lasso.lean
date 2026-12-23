/-
A loop around a strand that starts from nothing comes off.
-/
import Canon.Lemmas.Pivotal.Braided
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Taking off a lasso

In a ribbon category let `P` pass by `x`, where `x ⊗ Z` starts from the unit and `P ⊗ x ⊗ Z` ends
at it.  A double crossing of `P` with `x` does not change the morphism `P ⟶ 𝟙` so obtained: this
is what lets a knot be cut open at any point.

## Main results

* `BorderedKnot.monodromy_lasso`: the double crossing comes off.
* `BorderedKnot.braiding_lasso`: the band may pass over or under.
-/

open CategoryTheory MonoidalCategory

namespace BorderedKnot

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  (t : ∀ X : C, X ⟶ X) (hnat : ∀ {X Y : C} (a : X ⟶ Y), a ≫ t Y = t X ≫ a)
  (hone : t (𝟙_ C) = 𝟙 (𝟙_ C))
  (htensor : ∀ X Y : C, t (X ⊗ Y) = Pivotal.monodromy X Y ≫ (t X ⊗ₘ t Y))
  (hdual : ∀ X : C, rightAdjointMate (t X) = t Xᘁ)

include hnat hone htensor hdual

/-- **The lasso comes off**: a double crossing of `P` with the first factor of a morphism from
the unit does not change a morphism from `P` to the unit. -/
theorem monodromy_lasso [∀ X, IsIso (t X)] (P x Z : C)
    (f : 𝟙_ C ⟶ x ⊗ Z) (g : (P ⊗ x) ⊗ Z ⟶ 𝟙_ C) :
    𝟙 P ⊗≫ P ◁ f ⊗≫ Pivotal.monodromy P x ▷ Z ⊗≫ g = 𝟙 P ⊗≫ P ◁ f ⊗≫ g := by
  let x' : C := xᘁ
  let x'' : C := (xᘁ : C)ᘁ
  let v : x' ⟶ Z := 𝟙 _ ⊗≫ x' ◁ (f ≫ inv (t x) ▷ Z) ⊗≫ ε_ x x' ▷ Z ⊗≫ 𝟙 _
  have hf : η_ x x' ≫ t x ▷ x' ≫ x ◁ v = f := by
    rw [← whisker_exchange]
    rw [← cancel_mono (inv (t x) ▷ Z)]
    simp only [Category.assoc, ← comp_whiskerRight, IsIso.hom_inv_id, id_whiskerRight,
      Category.comp_id]
    calc _ = 𝟙 _ ⊗≫ (η_ x x' ▷ 𝟙_ C ≫ (x ⊗ x') ◁ (f ≫ inv (t x) ▷ Z)) ⊗≫
          x ◁ ε_ x x' ▷ Z ⊗≫ 𝟙 _ := by simp only [v]; monoidal
      _ = 𝟙 _ ⊗≫ (f ≫ inv (t x) ▷ Z) ⊗≫
          (η_ x x' ▷ x ⊗≫ x ◁ ε_ x x') ▷ Z ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal
  let u : (P ⊗ x) ⊗ x' ⟶ 𝟙_ C := (P ⊗ x) ◁ v ≫ g
  let k : P ⊗ x ⟶ x'' := 𝟙 _ ⊗≫ (P ⊗ x) ◁ η_ x' x'' ⊗≫ u ▷ x'' ⊗≫ 𝟙 _
  have hu : k ▷ x' ≫ ε_ x' x'' = u := by
    calc k ▷ x' ≫ ε_ x' x'' = 𝟙 _ ⊗≫ (P ⊗ x) ◁ η_ x' x'' ▷ x' ⊗≫
          (u ▷ (x'' ⊗ x') ≫ 𝟙_ C ◁ ε_ x' x'') ⊗≫ 𝟙 _ := by simp only [k]; monoidal
      _ = 𝟙 _ ⊗≫ (P ⊗ x) ◁ (η_ x' x'' ▷ x' ⊗≫ x' ◁ ε_ x' x'') ⊗≫ u ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; monoidal
      _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal
  let E : (P ⊗ x ⟶ P ⊗ x) → (P ⟶ 𝟙_ C) := fun a => 𝟙 P ⊗≫ P ◁ η_ x x' ⊗≫ a ▷ x' ⊗≫ u
  have hc : η_ x x' ≫ x ◁ t x' = η_ x x' ≫ t x ▷ x' := by
    show η_ x xᘁ ≫ x ◁ t xᘁ = _
    rw [← hdual x]
    exact coevaluation_comp_rightAdjointMate _
  have he : t x'' ▷ x' ≫ ε_ x' x'' = x'' ◁ t x' ≫ ε_ x' x'' := by
    show t (x')ᘁ ▷ x' ≫ ε_ x' (x')ᘁ = _
    rw [← hdual x']
    exact rightAdjointMate_comp_evaluation _
  have hP : ∀ e : P ⟶ 𝟙_ C, t P ≫ e = e := fun e => by rw [← hnat e, hone, Category.comp_id]
  have key : E (P ◁ t x ≫ Pivotal.monodromy P x) = E (P ◁ t x) := by
    calc _ = t P ≫ E (P ◁ t x ≫ Pivotal.monodromy P x) := (hP _).symm
      _ = E (t P ▷ x ≫ P ◁ t x ≫ Pivotal.monodromy P x) := by
          simp only [E]
          calc _ = 𝟙 _ ⊗≫ (t P ▷ 𝟙_ C ≫ P ◁ η_ x x') ⊗≫
                (P ◁ t x ≫ Pivotal.monodromy P x) ▷ x' ⊗≫ u := by monoidal
            _ = _ := by rw [← whisker_exchange]; monoidal
      _ = E (t (P ⊗ x)) := by
          rw [htensor, tensorHom_def, ← Category.assoc (Pivotal.monodromy P x),
            ← Pivotal.monodromy_naturality_left, Category.assoc,
            ← Pivotal.monodromy_naturality_right]
      _ = 𝟙 P ⊗≫ P ◁ η_ x x' ⊗≫ (t (P ⊗ x) ≫ k) ▷ x' ⊗≫ ε_ x' x'' := by
          simp only [E]; rw [← hu]; monoidal
      _ = 𝟙 P ⊗≫ P ◁ η_ x x' ⊗≫ k ▷ x' ⊗≫ (t x'' ▷ x' ≫ ε_ x' x'') := by
          rw [← hnat k]; monoidal
      _ = 𝟙 P ⊗≫ P ◁ η_ x x' ⊗≫ (k ▷ x' ≫ x'' ◁ t x') ⊗≫ ε_ x' x'' := by rw [he]; monoidal
      _ = 𝟙 P ⊗≫ P ◁ (η_ x x' ≫ x ◁ t x') ⊗≫ (k ▷ x' ≫ ε_ x' x'') := by
          rw [← whisker_exchange]; monoidal
      _ = _ := by rw [hc, hu]; simp only [E]; monoidal
  calc _ = 𝟙 P ⊗≫ P ◁ η_ x x' ⊗≫ (P ◁ t x) ▷ x' ⊗≫
        ((P ⊗ x) ◁ v ≫ Pivotal.monodromy P x ▷ Z) ⊗≫ g := by rw [← hf]; monoidal
    _ = E (P ◁ t x ≫ Pivotal.monodromy P x) := by
        rw [whisker_exchange]; simp only [E, u]; monoidal
    _ = E (P ◁ t x) := key
    _ = _ := by rw [← hf]; simp only [E, u]; monoidal

/-- A band from the bottom may pass `x` over or under. -/
theorem braiding_lasso [∀ X, IsIso (t X)] (P x Z : C)
    (f : 𝟙_ C ⟶ x ⊗ Z) (g : (x ⊗ P) ⊗ Z ⟶ 𝟙_ C) :
    𝟙 P ⊗≫ P ◁ f ⊗≫ (β_ P x).hom ▷ Z ⊗≫ g = 𝟙 P ⊗≫ P ◁ f ⊗≫ (β_ x P).inv ▷ Z ⊗≫ g := by
  have h := monodromy_lasso t hnat hone htensor hdual P x Z f ((β_ x P).inv ▷ Z ≫ g)
  calc _ = 𝟙 P ⊗≫ P ◁ f ⊗≫ Pivotal.monodromy P x ▷ Z ⊗≫ ((β_ x P).inv ▷ Z ≫ g) := by
        simp [Pivotal.monodromy, monoidalComp]
    _ = _ := h
    _ = _ := by monoidal

end BorderedKnot
