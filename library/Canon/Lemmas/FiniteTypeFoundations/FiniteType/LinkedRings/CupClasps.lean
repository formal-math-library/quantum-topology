/-
A cup under two clasps is a cup.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LinkedRings.BandSubstitution
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LinkedRings.Ribbon

/-!
# A cup under two clasps

An arc from above clasped with an arc from below that is closed by a cup is an arc with a ring
round its partner leg.  Doing it again gives an arc with two linked rings, the second round it
alone: the rings are contracted and the cup is left.

## Main results

* `FiniteTypeFoundations.LinkedRings.cup_claspArcs`, `cup_claspArcs_claspArcs_slotEq`.
-/

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {v w : C} {α : Type*} {Ψ : (v ⟶ w) → α}
variable {s s' : C} (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C)

/-- A cup under a clasp is a cup with a ring round its second leg. -/
theorem cup_claspArcs :
    η ≫ claspArcs η ev = η ≫ s ◁ closeLoop η ev (Pivotal.monodromy s' s) := by
  calc η ≫ claspArcs η ev
      = (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ η ≫ η ▷ (s ⊗ s')) ⊗≫ s ◁ Pivotal.monodromy s' s ▷ s' ⊗≫
          (s ⊗ s') ◁ ev ≫ (ρ_ (s ⊗ s')).hom := by rw [claspArcs_eq]; monoidal
    _ = (λ_ (𝟙_ C)).inv ≫ (η ▷ 𝟙_ C ≫ (s ⊗ s') ◁ η) ⊗≫ s ◁ Pivotal.monodromy s' s ▷ s' ⊗≫
          (s ⊗ s') ◁ ev ≫ (ρ_ (s ⊗ s')).hom := by rw [whisker_exchange]
    _ = _ := by simp only [closeLoop]; monoidal

/-- A cup under two clasps is a cup with a chain of two rings on its second leg. -/
theorem cup_claspArcs_claspArcs :
    η ≫ claspArcs η ev ≫ claspArcs η ev =
      η ⊗≫ s ◁ chain η ev (Pivotal.monodromy s' s)
        (chain η ev (Pivotal.monodromy s' s) (𝟙 (s' ⊗ 𝟙_ C))) ⊗≫ 𝟙 (s ⊗ s') := by
  calc η ≫ claspArcs η ev ≫ claspArcs η ev
      = (η ≫ s ◁ closeLoop η ev (Pivotal.monodromy s' s)) ≫ claspArcs η ev := by
        rw [← cup_claspArcs, Category.assoc]
    _ = (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ (η ≫ s ◁ closeLoop η ev (Pivotal.monodromy s' s)) ≫
          η ▷ (s ⊗ s')) ⊗≫ s ◁ Pivotal.monodromy s' s ▷ s' ⊗≫
            (s ⊗ s') ◁ ev ≫ (ρ_ (s ⊗ s')).hom := by rw [claspArcs_eq]; monoidal
    _ = (λ_ (𝟙_ C)).inv ≫ (η ▷ 𝟙_ C ≫ (s ⊗ s') ◁ η) ⊗≫
          ((s ⊗ (s' ⊗ s)) ◁ closeLoop η ev (Pivotal.monodromy s' s) ≫
            (s ◁ Pivotal.monodromy s' s) ▷ s') ⊗≫
              (s ⊗ s') ◁ ev ≫ (ρ_ (s ⊗ s')).hom := by
        rw [whisker_exchange]; monoidal
    _ = (λ_ (𝟙_ C)).inv ≫ (η ▷ 𝟙_ C ≫ (s ⊗ s') ◁ η) ⊗≫
          ((s ◁ Pivotal.monodromy s' s) ▷ s' ≫
            (s ⊗ (s' ⊗ s)) ◁ closeLoop η ev (Pivotal.monodromy s' s)) ⊗≫
              (s ⊗ s') ◁ ev ≫ (ρ_ (s ⊗ s')).hom := by
        rw [whisker_exchange]
    _ = _ := by simp only [chain, closeLoop, tensorHom_def]; monoidal

variable (hpair : ∀ σ B E, SlotEq Ψ (linkedPair η ev σ B E) (clasp σ B E))

include hpair in
/-- **A cup under two clasps is a cup.** -/
theorem cup_claspArcs_claspArcs_slotEq :
    SlotEq Ψ (η ≫ claspArcs η ev ≫ claspArcs η ev) η := by
  set G := chain η ev (Pivotal.monodromy s' s) (𝟙 (s' ⊗ 𝟙_ C))
  let fill : (s ⊗ 𝟙_ C ⟶ s ⊗ 𝟙_ C) → (𝟙_ C ⟶ s ⊗ s') := fun u =>
    ((λ_ (𝟙_ C)).inv ≫ η ▷ 𝟙_ C ⊗≫ s ◁ (β_ (𝟙_ C) s').inv ⊗≫ 𝟙 ((𝟙_ C ⊗ (s ⊗ 𝟙_ C)) ⊗ s')) ≫
      (𝟙_ C ◁ u) ▷ s' ≫
        (𝟙 ((𝟙_ C ⊗ (s ⊗ 𝟙_ C)) ⊗ s') ⊗≫ s ◁ (β_ (𝟙_ C) s').hom ⊗≫ 𝟙 (s ⊗ s'))
  have h1 : η ≫ claspArcs η ev ≫ claspArcs η ev =
      fill (chain η ev (clasp false s s) G) := by
    have hs := slide η ev (𝟙_ C) (𝟙 s) G
    simp only [MonoidalCategory.whiskerLeft_id, Category.comp_id] at hs
    calc η ≫ claspArcs η ev ≫ claspArcs η ev
        = ((λ_ (𝟙_ C)).inv ≫ η ▷ 𝟙_ C ⊗≫ s ◁ chain η ev (Pivotal.monodromy s' s) G) ⊗≫
            𝟙 (s ⊗ s') := by rw [cup_claspArcs_claspArcs]; monoidal
      _ = _ := by rw [hs]; simp only [fill]; monoidal
  have hG : chain η ev (clasp false s s) G = linkedPair η ev false s (𝟙_ C) := by
    simp [G, linkedPair, clasp]
  have h2 : fill (clasp false s (𝟙_ C)) = η := by
    simp only [fill, clasp, braiding_inv_tensorUnit_left, braiding_inv_tensorUnit_right,
      braiding_tensorUnit_left]
    monoidal
  rw [h1, hG]
  exact ((hpair false s (𝟙_ C)).frame _ _ _ _).trans (.of_eq h2)

end FiniteTypeFoundations.LinkedRings

end
