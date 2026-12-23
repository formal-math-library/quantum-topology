import Canon.Lemmas.DefectTQFT.AlgebraOver.Central
import Canon.Lemmas.DefectTQFT.Walls.Labels.Bilinear
import Canon.Lemmas.Links3.Frobenius.Cocommutative

/-!
# Frobenius algebras over a pair through the comultiplication

The actions of `A` and `B` on a Frobenius algebra commute with its multiplication, as they do for a
Frobenius algebra over `(A, B)`, exactly when they commute with its comultiplication.

## Main result

* `DefectTQFT.exists_frobeniusAlgebraOver_iff_comul`.
-/

universe v u

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory Published3.Frobenius
open TensorCat (FrobeniusAlgebraOver)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B X : C} [FrobeniusObj X]

/-- An action from the left that commutes with the comultiplication is multiplication with an
element. -/
theorem one_mul_of_comul_left {l : A ⊗ X ⟶ X}
    (h : l ≫ Δ[X] = A ◁ Δ[X] ≫ (α_ A X X).inv ≫ l ▷ X) :
    ((ρ_ A).inv ≫ A ◁ η[X] ≫ l) ▷ X ≫ μ[X] = l := by
  have hs : (λ_ X).inv ≫ (η[X] ≫ Δ[X]) ▷ X ≫ (α_ X X X).hom ≫ X ◁ (μ[X] ≫ ε[X]) ≫ (ρ_ X).hom =
      𝟙 X := by
    rw [comp_whiskerRight, Category.assoc, comul_whiskerRight_pairing, MonObj.one_mul,
      Iso.inv_hom_id]
  rw [← comul_whiskerRight_pairing, ← comp_whiskerRight_assoc, Category.assoc, Category.assoc, h,
    ← MonoidalCategory.whiskerLeft_comp_assoc]
  generalize μ[X] ≫ ε[X] = κ at *
  generalize η[X] ≫ Δ[X] = γ at *
  have e : l ▷ X ▷ X ≫ (α_ X X X).hom ≫ X ◁ κ ≫ (ρ_ X).hom =
      (α_ (A ⊗ X) X X).hom ≫ (A ⊗ X) ◁ κ ≫ (ρ_ (A ⊗ X)).hom ≫ l := by
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]
  simp only [comp_whiskerRight, Category.assoc, e]
  calc _ = A ◁ ((λ_ X).inv ≫ γ ▷ X ≫ (α_ X X X).hom ≫ X ◁ κ ≫ (ρ_ X).hom) ≫ l := by monoidal
    _ = l := by rw [hs, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- An action from the right that commutes with the comultiplication is multiplication with an
element. -/
theorem mul_one_of_comul_right {r : X ⊗ B ⟶ X}
    (h : r ≫ Δ[X] = Δ[X] ▷ B ≫ (α_ X X B).hom ≫ X ◁ r) :
    X ◁ ((λ_ B).inv ≫ η[X] ▷ B ≫ r) ≫ μ[X] = r := by
  have hs : (ρ_ X).inv ≫ X ◁ (η[X] ≫ Δ[X]) ≫ (α_ X X X).inv ≫ (μ[X] ≫ ε[X]) ▷ X ≫ (λ_ X).hom =
      𝟙 X := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_comul_pairing,
      MonObj.mul_one, Iso.inv_hom_id]
  rw [← whiskerLeft_comul_pairing, ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc,
    Category.assoc, h, ← comp_whiskerRight_assoc]
  generalize μ[X] ≫ ε[X] = κ at *
  generalize η[X] ≫ Δ[X] = γ at *
  have e : X ◁ X ◁ r ≫ (α_ X X X).inv ≫ κ ▷ X ≫ (λ_ X).hom =
      (α_ X X (X ⊗ B)).inv ≫ κ ▷ (X ⊗ B) ≫ (λ_ (X ⊗ B)).hom ≫ r := by
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, e]
  calc _ = ((ρ_ X).inv ≫ X ◁ γ ≫ (α_ X X X).inv ≫ κ ▷ X ≫ (λ_ X).hom) ▷ B ≫ r := by monoidal
    _ = r := by rw [hs, id_whiskerRight, Category.id_comp]

variable [BraidedCategory C]

/-- An action from the left that commutes with the comultiplication after passing over the first
factor is multiplication with an element from the right, after passing over. -/
theorem braiding_one_mul_of_comul {l : A ⊗ X ⟶ X}
    (h : l ≫ Δ[X] = A ◁ Δ[X] ≫ (α_ A X X).inv ≫ (β_ A X).hom ▷ X ≫ (α_ X A X).hom ≫ X ◁ l) :
    (β_ A X).hom ≫ X ◁ ((ρ_ A).inv ≫ A ◁ η[X] ≫ l) ≫ μ[X] = l := by
  have hs : (ρ_ X).inv ≫ X ◁ (η[X] ≫ Δ[X]) ≫ (α_ X X X).inv ≫ (μ[X] ≫ ε[X]) ▷ X ≫ (λ_ X).hom =
      𝟙 X := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_comul_pairing,
      MonObj.mul_one, Iso.inv_hom_id]
  rw [← whiskerLeft_comul_pairing, ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc,
    Category.assoc, h, ← MonoidalCategory.whiskerLeft_comp_assoc]
  generalize μ[X] ≫ ε[X] = κ at *
  generalize η[X] ≫ Δ[X] = γ at *
  have hβ : (β_ A X).hom ▷ X ≫ (α_ X A X).hom ≫ X ◁ (β_ A X).hom ≫ (α_ X X A).inv ≫ κ ▷ A =
      (α_ A X X).hom ≫ A ◁ κ ≫ (ρ_ A).hom ≫ (λ_ A).inv := by
    have h' := braiding_naturality_right A κ
    simp only [braiding_tensorUnit_right, braiding_tensor_right_hom, Category.assoc] at h'
    exact ((Iso.eq_inv_comp _).1 h').symm
  have e : X ◁ X ◁ l ≫ (α_ X X X).inv ≫ κ ▷ X ≫ (λ_ X).hom =
      (α_ X X (A ⊗ X)).inv ≫ κ ▷ (A ⊗ X) ≫ (λ_ (A ⊗ X)).hom ≫ l := by
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]
  have e' : (β_ A X).hom ≫ X ◁ (ρ_ A).inv ≫ X ◁ A ◁ γ = (ρ_ (A ⊗ X)).inv ≫ (A ⊗ X) ◁ γ ≫
      (β_ A X).hom ▷ (X ⊗ X) ≫ (α_ X A (X ⊗ X)).hom := by
    rw [whisker_exchange_assoc]
    monoidal
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, e, reassoc_of% e']
  calc _ = (ρ_ (A ⊗ X)).inv ≫ (A ⊗ X) ◁ γ ≫ (α_ (A ⊗ X) X X).inv ≫
      ((β_ A X).hom ▷ X ≫ (α_ X A X).hom ≫ X ◁ (β_ A X).hom ≫ (α_ X X A).inv ≫ κ ▷ A) ▷ X ≫
        (α_ (𝟙_ C) A X).hom ≫ (λ_ (A ⊗ X)).hom ≫ l := by monoidal
    _ = A ◁ ((ρ_ X).inv ≫ X ◁ γ ≫ (α_ X X X).inv ≫ κ ▷ X ≫ (λ_ X).hom) ≫ l := by
      rw [hβ]
      monoidal
    _ = l := by rw [hs, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- An action from the right that commutes with the comultiplication after passing under the second
factor is multiplication with an element from the left, after passing under. -/
theorem braiding_mul_one_of_comul {r : X ⊗ B ⟶ X}
    (h : r ≫ Δ[X] = Δ[X] ▷ B ≫ (α_ X X B).hom ≫ X ◁ (β_ X B).hom ≫ (α_ X B X).inv ≫ r ▷ X) :
    (β_ X B).hom ≫ ((λ_ B).inv ≫ η[X] ▷ B ≫ r) ▷ X ≫ μ[X] = r := by
  have hs : (λ_ X).inv ≫ (η[X] ≫ Δ[X]) ▷ X ≫ (α_ X X X).hom ≫ X ◁ (μ[X] ≫ ε[X]) ≫ (ρ_ X).hom =
      𝟙 X := by
    rw [comp_whiskerRight, Category.assoc, comul_whiskerRight_pairing, MonObj.one_mul,
      Iso.inv_hom_id]
  rw [← comul_whiskerRight_pairing, ← comp_whiskerRight_assoc, Category.assoc, Category.assoc, h,
    ← comp_whiskerRight_assoc]
  generalize μ[X] ≫ ε[X] = κ at *
  generalize η[X] ≫ Δ[X] = γ at *
  have hβ : X ◁ (β_ X B).hom ≫ (α_ X B X).inv ≫ (β_ X B).hom ▷ X ≫ (α_ B X X).hom ≫ B ◁ κ =
      (α_ X X B).inv ≫ κ ▷ B ≫ (λ_ B).hom ≫ (ρ_ B).inv := by
    have h' := braiding_naturality_left κ B
    simp only [braiding_tensorUnit_left, braiding_tensor_left_hom, Category.assoc] at h'
    exact ((Iso.eq_inv_comp _).2 h'.symm)
  have e : r ▷ X ▷ X ≫ (α_ X X X).hom ≫ X ◁ κ ≫ (ρ_ X).hom =
      (α_ (X ⊗ B) X X).hom ≫ (X ⊗ B) ◁ κ ≫ (ρ_ (X ⊗ B)).hom ≫ r := by
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]
  have e' : (β_ X B).hom ≫ (λ_ B).inv ▷ X ≫ γ ▷ B ▷ X = (λ_ (X ⊗ B)).inv ≫ γ ▷ (X ⊗ B) ≫
      (X ⊗ X) ◁ (β_ X B).hom ≫ (α_ (X ⊗ X) B X).inv := by
    rw [← whisker_exchange_assoc]
    monoidal
  simp only [comp_whiskerRight, Category.assoc, e, reassoc_of% e']
  calc _ = (λ_ (X ⊗ B)).inv ≫ γ ▷ (X ⊗ B) ≫ (α_ X X (X ⊗ B)).hom ≫
      X ◁ (X ◁ (β_ X B).hom ≫ (α_ X B X).inv ≫ (β_ X B).hom ▷ X ≫ (α_ B X X).hom ≫ B ◁ κ) ≫
        (α_ X B (𝟙_ C)).inv ≫ (ρ_ (X ⊗ B)).hom ≫ r := by monoidal
    _ = ((λ_ X).inv ≫ γ ▷ X ≫ (α_ X X X).hom ≫ X ◁ κ ≫ (ρ_ X).hom) ▷ B ≫ r := by
      rw [hβ]
      monoidal
    _ = r := by rw [hs, id_whiskerRight, Category.id_comp]

variable [MonObj A] [MonObj B]

/-- `TensorCat.FrobeniusAlgebraOver` can be defined through the comultiplication: a Frobenius
algebra `X` with actions of `A` and `B` is a Frobenius algebra over `(A, B)` exactly when acting and
then splitting is splitting and then acting on the nearer factor, and also acting on the other one
after moving `A` over, and `B` under, the factor between. -/
theorem exists_frobeniusAlgebraOver_iff_comul (P : BimoduleStructure A B X) :
    (∃ F : FrobeniusAlgebraOver A B,
        (⟨F.obj, F.frobenius, F.bimodule⟩ : Σ Y : C, FrobeniusObj Y × BimoduleStructure A B Y) =
          ⟨X, ‹_›, P⟩) ↔
      (P.actLeft ≫ Δ[X] = A ◁ Δ[X] ≫ (α_ A X X).inv ≫ P.actLeft ▷ X ∧
        P.actLeft ≫ Δ[X] =
          A ◁ Δ[X] ≫ (α_ A X X).inv ≫ (β_ A X).hom ▷ X ≫ (α_ X A X).hom ≫ X ◁ P.actLeft) ∧
      P.actRight ≫ Δ[X] = Δ[X] ▷ B ≫ (α_ X X B).hom ≫ X ◁ P.actRight ∧
        P.actRight ≫ Δ[X] =
          Δ[X] ▷ B ≫ (α_ X X B).hom ≫ X ◁ (β_ X B).hom ≫ (α_ X B X).inv ≫ P.actRight ▷ X := by
  constructor
  · rintro ⟨F, h⟩
    cases h
    exact ⟨⟨Walls.actLeft_comul_fst F, Walls.actLeft_comul_snd F⟩, Walls.actRight_comul_snd F,
      Walls.actRight_comul_fst F⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    have ha := one_mul_of_comul_left h₁
    have hb := mul_one_of_comul_right h₃
    have ha' := centralLeft_mul_braiding _ ((braiding_one_mul_of_comul h₂).trans ha.symm)
    have hb' := centralRight_mul_braiding _ ((braiding_mul_one_of_comul h₄).trans hb.symm)
    have ha'' := centralLeft_mul ((ρ_ A).inv ≫ A ◁ η[X] ≫ P.actLeft)
    have hb'' := centralRight_mul ((λ_ B).inv ≫ η[X] ▷ B ≫ P.actRight)
    rw [ha] at ha' ha''
    rw [hb] at hb' hb''
    exact ⟨⟨X, P, ha'', ha', hb'', hb'⟩, rfl⟩

end DefectTQFT
