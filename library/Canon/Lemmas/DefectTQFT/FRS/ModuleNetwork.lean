/-
The local identities of the network of a Frobenius algebra at the boundary.
-/
import Canon.Lemmas.DefectTQFT.FRS.FrobeniusNetwork
import Mathlib.CategoryTheory.Monoidal.Mod

/-!
# The network of a Frobenius object along a boundary

At a vertex on a boundary segment labelled by a left module `M` one `A`-ribbon leaves the module
ribbon by `coaction = (b ⊗ id) ≫ (id ⊗ act)`.  This file proves the fusion move at the boundary.

## Main results

* `DefectTQFT.FrobeniusNetwork.coaction_comp_coaction`: the fusion move at the boundary.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj

namespace DefectTQFT.FrobeniusNetwork

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [FrobeniusObj A]
  (M : C) [ModObj A M]

/-- The vertex on a boundary segment: an `A`-ribbon leaving the module ribbon. -/
def coaction : M ⟶ A ⊗ M :=
  (λ_ M).inv ≫ copairing A ▷ M ≫ (α_ A A M).hom ≫ A ◁ γ[A, M]

/-- The coaction commutes with the action on the algebra leg by left multiplication. -/
theorem action_comp_coaction : γ[A, M] ≫ coaction A M =
    Δ[A] ▷ M ≫ (α_ A A M).hom ≫ A ◁ γ[A, M] := by
  calc γ[A, M] ≫ coaction A M
      = 𝟙 _ ⊗≫ (copairing A ▷ A ≫ (α_ A A A).hom) ▷ M ⊗≫ A ◁ (A ◁ γ[A, M] ≫ γ[A, M]) := by
        have e : γ[A, M] ≫ coaction A M =
            𝟙 _ ⊗≫ (𝟙_ C ◁ γ[A, M] ≫ copairing A ▷ M) ⊗≫ A ◁ γ[A, M] := by
          rw [coaction]
          monoidal
        rw [e, whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ (copairing A ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) ▷ M ⊗≫ A ◁ γ[A, M] := by
        have h : A ◁ γ[A, M] ≫ γ[A, M] = (α_ A A M).inv ≫ μ[A] ▷ M ≫ γ[A, M] :=
          ModObj.assoc_flip (M := A) M
        rw [h]
        monoidal
    _ = _ := by
        rw [copairing_whiskerRight_mul]
        monoidal

/-- The fusion move at the boundary: two vertices on the module ribbon equal one vertex whose
ribbon branches. -/
theorem coaction_comp_coaction :
    coaction A M ≫ A ◁ coaction A M = coaction A M ≫ Δ[A] ▷ M ≫ (α_ A A M).hom := by
  calc coaction A M ≫ A ◁ coaction A M
      = (λ_ M).inv ≫ copairing A ▷ M ≫ (α_ A A M).hom ≫ A ◁ (γ[A, M] ≫ coaction A M) := by
        conv_lhs => arg 1; rw [coaction]
        simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
    _ = (λ_ M).inv ≫ (tripod A) ▷ M ⊗≫ A ◁ (A ◁ γ[A, M]) := by
        rw [action_comp_coaction, tripod]
        monoidal
    _ = (λ_ M).inv ≫ copairing A ▷ M ⊗≫ (Δ[A] ▷ (A ⊗ M) ≫ (A ⊗ A) ◁ γ[A, M]) ⊗≫ 𝟙 _ := by
        rw [← tripodLeft_comp_associator, tripodLeft]
        monoidal
    _ = _ := by
        rw [← whisker_exchange, coaction]
        monoidal

end DefectTQFT.FrobeniusNetwork
