import Canon.CategoryTheory.Monoidal.BPHopf

/-!
# Copairings and integrals of Hopf objects

A copairing multiplicative in both places is inverted by the antipode on either side, and an
integral element fixed by the antipode which absorbs on one side absorbs on the other.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace CategoryTheory.HopfPairing

open BPHopfObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C} [HopfObj X]
  (w : 𝟙_ C ⟶ X ⊗ X)

theorem antipode_monodromy_right
    (hw : w ≫ X ◁ Δ[X] = w ≫ insertCopairing w ≫ μ[X] ▷ (X ⊗ X))
    (hε : w ≫ X ◁ ε[X] ≫ (ρ_ X).hom = η[X]) :
    (w ≫ X ◁ 𝒮[X]) ≫ monodromy w = (λ_ (𝟙_ C)).inv ≫ (η[X] ⊗ₘ η[X]) := by
  have h := congrArg (· ≫ X ◁ (X ◁ 𝒮[X] ≫ μ[X])) hw
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp] at h
  rw [HopfObj.antipode_right, MonoidalCategory.whiskerLeft_comp] at h
  have e : insertCopairing w ≫ μ[X] ▷ (X ⊗ X) ≫ X ◁ (X ◁ 𝒮[X] ≫ μ[X]) =
      X ◁ 𝒮[X] ≫ monodromy w := by
    simp only [monodromy, insertCopairing, tensorHom_def]
    calc _ = 𝟙 _ ⊗≫ X ◁ w ▷ X ⊗≫ (μ[X] ▷ (X ⊗ X) ≫ X ◁ (X ◁ 𝒮[X])) ⊗≫ X ◁ μ[X] := by monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (w ▷ X ≫ (X ⊗ X) ◁ 𝒮[X]) ⊗≫ μ[X] ▷ (X ⊗ X) ⊗≫ X ◁ μ[X] := by
          rw [← whisker_exchange]
          monoidal
      _ = _ := by
          rw [← whisker_exchange]
          monoidal
  rw [Category.assoc, ← e, ← h]
  calc w ≫ X ◁ ε[X] ≫ X ◁ η[X]
    _ = (w ≫ X ◁ ε[X] ≫ (ρ_ X).hom) ≫ (ρ_ X).inv ≫ X ◁ η[X] := by simp
    _ = _ := by
        rw [hε, tensorHom_def]
        monoidal

theorem antipode_monodromy_left
    (hw : w ≫ Δ[X] ▷ X ≫ (α_ X X X).hom = w ≫ ((ρ_ X).inv ≫ X ◁ w ≫ (α_ X X X).inv) ▷ X ≫
      (α_ (X ⊗ X) X X).hom ≫ (α_ X X (X ⊗ X)).hom ≫ X ◁ X ◁ μ[X])
    (hε : w ≫ ε[X] ▷ X ≫ (λ_ X).hom = η[X]) :
    (w ≫ 𝒮[X] ▷ X) ≫ monodromy w = (λ_ (𝟙_ C)).inv ≫ (η[X] ⊗ₘ η[X]) := by
  have h := congrArg (· ≫ (α_ X X X).inv ≫ (𝒮[X] ▷ X ≫ μ[X]) ▷ X) hw
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight] at h
  rw [HopfObj.antipode_left, comp_whiskerRight] at h
  have e : ((ρ_ X).inv ≫ X ◁ w ≫ (α_ X X X).inv) ▷ X ≫ (α_ (X ⊗ X) X X).hom ≫
        (α_ X X (X ⊗ X)).hom ≫ X ◁ X ◁ μ[X] ≫ (α_ X X X).inv ≫ (𝒮[X] ▷ X ≫ μ[X]) ▷ X =
      𝒮[X] ▷ X ≫ monodromy w := by
    simp only [monodromy, insertCopairing, tensorHom_def']
    calc _ = 𝟙 _ ⊗≫ X ◁ w ▷ X ⊗≫ ((X ⊗ X) ◁ μ[X] ≫ (𝒮[X] ▷ X) ▷ X) ⊗≫ μ[X] ▷ X := by monoidal
      _ = 𝟙 _ ⊗≫ (X ◁ (w ▷ X) ≫ 𝒮[X] ▷ ((X ⊗ X) ⊗ X)) ⊗≫ (X ⊗ X) ◁ μ[X] ⊗≫ μ[X] ▷ X := by
          rw [whisker_exchange]
          monoidal
      _ = _ := by
          rw [whisker_exchange]
          monoidal
  rw [Category.assoc, ← e, ← h]
  calc w ≫ ε[X] ▷ X ≫ η[X] ▷ X
    _ = (w ≫ ε[X] ▷ X ≫ (λ_ X).hom) ≫ (λ_ X).inv ≫ η[X] ▷ X := by simp
    _ = _ := by
        rw [hε, tensorHom_def']
        monoidal

/-- An integral element absorbing on the right and fixed by the antipode absorbs on the left. -/
theorem integral_left (L : 𝟙_ C ⟶ X) (T : X ⟶ X) (hT : T ≫ 𝒮[X] = 𝟙 X)
    (hS : L ≫ 𝒮[X] = L) (hR : (ρ_ X).inv ≫ X ◁ L ≫ μ[X] = ε[X] ≫ L) :
    (λ_ X).inv ≫ L ▷ X ≫ μ[X] = ε[X] ≫ L := by
  have h := congrArg (· ≫ 𝒮[X]) hR
  simp only [Category.assoc, HopfObj.mul_antipode, hS] at h
  have e : (ρ_ X).inv ≫ X ◁ L ≫ (𝒮[X] ⊗ₘ 𝒮[X]) ≫ (β_ X X).hom ≫ μ[X] =
      𝒮[X] ≫ (λ_ X).inv ≫ L ▷ X ≫ μ[X] :=
    calc _ = (ρ_ X).inv ≫ (𝒮[X] ⊗ₘ (L ≫ 𝒮[X])) ≫ (β_ X X).hom ≫ μ[X] := by
          rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp]
      _ = ((ρ_ X).inv ≫ 𝒮[X] ▷ 𝟙_ C) ≫ (X ◁ L ≫ (β_ X X).hom) ≫ μ[X] := by
          rw [hS, tensorHom_def]
          simp
      _ = _ := by
          rw [BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right,
            ← rightUnitor_inv_naturality]
          simp
  rw [e] at h
  calc (λ_ X).inv ≫ L ▷ X ≫ μ[X]
    _ = T ≫ 𝒮[X] ≫ (λ_ X).inv ≫ L ▷ X ≫ μ[X] := by rw [reassoc_of% hT]
    _ = T ≫ (𝒮[X] ≫ ε[X]) ≫ L := by rw [h, HopfObj.antipode_counit]
    _ = _ := by rw [Category.assoc, reassoc_of% hT]

end CategoryTheory.HopfPairing
