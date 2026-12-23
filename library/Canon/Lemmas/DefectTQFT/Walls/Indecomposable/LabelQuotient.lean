/-
Quotient algebras of an algebra over a pair.
-/
import Canon.Lemmas.DefectTQFT.Walls.Labels.Bilinear

/-!
# Quotients of algebras over a pair

A split epimorphism of algebras out of an algebra over `(A, B)` carries its actions along.

* `DefectTQFT.Walls.exists_frobeniusAlgebraOver_quotient`: the target is an algebra over `(A, B)`
  and the map respects both actions.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory
open TensorCat (FrobeniusAlgebraOver)

namespace DefectTQFT.Walls

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E] {A B : E}
  [MonObj A] [MonObj B]

/-- The target of a split epimorphism of algebras out of an algebra over `(A, B)` is one, the
map respecting both actions. -/
theorem exists_frobeniusAlgebraOver_quotient (F : FrobeniusAlgebraOver A B) (Y : E)
    [FrobeniusObj Y] (r : F.obj ⟶ Y) [IsMonHom r] [IsSplitEpi r] :
    ∃ P : BimoduleStructure A B Y,
      (A ◁ μ[Y] ≫ P.actLeft = (α_ A Y Y).inv ≫ P.actLeft ▷ Y ≫ μ[Y]) ∧
      (P.actLeft ▷ Y ≫ μ[Y] =
        (β_ A Y).hom ▷ Y ≫ (α_ Y A Y).hom ≫ Y ◁ P.actLeft ≫ μ[Y]) ∧
      (μ[Y] ▷ B ≫ P.actRight = (α_ Y Y B).hom ≫ Y ◁ P.actRight ≫ μ[Y]) ∧
      (P.actRight ▷ Y ≫ μ[Y] =
        (α_ Y B Y).hom ≫ Y ◁ ((β_ Y B).inv ≫ P.actRight) ≫ μ[Y]) ∧
      F.bimodule.actLeft ≫ r = A ◁ r ≫ P.actLeft ∧
      F.bimodule.actRight ≫ r = r ▷ B ≫ P.actRight := by
  let l : A ⊗ Y ⟶ Y := (leftElement F ≫ r) ▷ Y ≫ μ[Y]
  let q : Y ⊗ B ⟶ Y := Y ◁ (rightElement F ≫ r) ≫ μ[Y]
  have hl : F.bimodule.actLeft ≫ r = A ◁ r ≫ l := by
    rw [← leftElement_mul F, Category.assoc, IsMonHom.mul_hom, MonoidalCategory.tensorHom_def,
      Category.assoc, whisker_exchange_assoc, comp_whiskerRight, Category.assoc]
  have hq : F.bimodule.actRight ≫ r = r ▷ B ≫ q := by
    rw [← mul_rightElement F, Category.assoc, IsMonHom.mul_hom, MonoidalCategory.tensorHom_def',
      Category.assoc, ← whisker_exchange_assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have hm : μ[F.obj] ≫ r = (r ⊗ₘ r) ≫ μ[Y] := IsMonHom.mul_hom r
  have hl₁ (Z : E) {U V : E} (f : U ⟶ V) [IsSplitEpi f] : IsSplitEpi (Z ◁ f) :=
    inferInstanceAs (IsSplitEpi ((tensorLeft Z).map f))
  have hr₁ (Z : E) {U V : E} (f : U ⟶ V) [IsSplitEpi f] : IsSplitEpi (f ▷ Z) :=
    inferInstanceAs (IsSplitEpi ((tensorRight Z).map f))
  have hlm : A ◁ μ[Y] ≫ l = (α_ A Y Y).inv ≫ l ▷ Y ≫ μ[Y] := by
    simp only [l]
    generalize leftElement F ≫ r = g
    rw [whisker_exchange_assoc, comp_whiskerRight_assoc, MonObj.mul_assoc]
    monoidal
  have hqm : μ[Y] ▷ B ≫ q = (α_ Y Y B).hom ≫ Y ◁ q ≫ μ[Y] := by
    simp only [q]
    generalize rightElement F ≫ r = g
    rw [← whisker_exchange_assoc, MonoidalCategory.whiskerLeft_comp_assoc, MonObj.mul_assoc]
    monoidal
  refine ⟨⟨l, q, ?_, ?_, ?_, ?_, ?_⟩, hlm, ?_, hqm, ?_, hl, hq⟩
  · rw [← cancel_epi (𝟙_ E ◁ r), whisker_exchange_assoc, ← hl,
      reassoc_of% F.bimodule.one_actLeft, leftUnitor_naturality]
  · rw [← cancel_epi ((A ⊗ A) ◁ r), whisker_exchange_assoc, ← hl,
      reassoc_of% F.bimodule.mul_actLeft, hl, ← whiskerLeft_comp_assoc, hl,
      MonoidalCategory.whiskerLeft_comp_assoc, associator_naturality_right_assoc]
  · rw [← cancel_epi (r ▷ 𝟙_ E), ← whisker_exchange_assoc, ← hq,
      reassoc_of% F.bimodule.actRight_one, rightUnitor_naturality]
  · rw [← cancel_epi (r ▷ (B ⊗ B)), ← whisker_exchange_assoc, ← hq,
      reassoc_of% F.bimodule.actRight_mul, hq, ← comp_whiskerRight_assoc, hq,
      comp_whiskerRight_assoc, associator_inv_naturality_left_assoc]
  · rw [← cancel_epi ((A ◁ r) ▷ B), ← comp_whiskerRight_assoc, ← hl, comp_whiskerRight_assoc,
      ← hq, reassoc_of% F.bimodule.actLeft_actRight, hl, ← whiskerLeft_comp_assoc, hq,
      MonoidalCategory.whiskerLeft_comp_assoc, associator_naturality_middle_assoc]
  · rw [← cancel_epi ((A ◁ r) ▷ Y), ← cancel_epi ((A ⊗ F.obj) ◁ r)]
    calc _ = (A ⊗ F.obj) ◁ r ≫ (A ◁ r ≫ l) ▷ Y ≫ μ[Y] := by monoidal
      _ = (F.bimodule.actLeft ▷ F.obj ≫ μ[F.obj]) ≫ r := by
          rw [← hl, whisker_exchange_assoc, comp_whiskerRight_assoc, Category.assoc, hm,
            MonoidalCategory.tensorHom_def, Category.assoc]
      _ = 𝟙 _ ⊗≫ (β_ A F.obj).hom ▷ F.obj ⊗≫
            (F.obj ◁ (F.bimodule.actLeft ≫ r) ≫ r ▷ Y) ≫ μ[Y] := by
          rw [F.actLeft_mul_braiding]
          simp only [Category.assoc]
          rw [hm, MonoidalCategory.tensorHom_def']
          monoidal
      _ = 𝟙 _ ⊗≫ ((β_ A F.obj).hom ≫ r ▷ A) ▷ F.obj ⊗≫
            Y ◁ (A ◁ r ≫ l) ⊗≫ μ[Y] := by
          rw [hl, whisker_exchange]
          monoidal
      _ = 𝟙 _ ⊗≫ ((A ◁ r ≫ (β_ A Y).hom) ▷ F.obj ≫ (Y ⊗ A) ◁ r) ⊗≫ Y ◁ l ⊗≫ μ[Y] := by
          rw [← braiding_naturality_right]
          monoidal
      _ = _ := by
          rw [← whisker_exchange]
          monoidal
  · rw [← cancel_epi ((r ▷ B) ▷ Y), ← cancel_epi ((F.obj ⊗ B) ◁ r)]
    calc _ = (F.obj ⊗ B) ◁ r ≫ (r ▷ B ≫ q) ▷ Y ≫ μ[Y] := by monoidal
      _ = (F.bimodule.actRight ▷ F.obj ≫ μ[F.obj]) ≫ r := by
          rw [← hq, whisker_exchange_assoc, comp_whiskerRight_assoc, Category.assoc, hm,
            MonoidalCategory.tensorHom_def, Category.assoc]
      _ = 𝟙 _ ⊗≫ (F.obj ◁ ((β_ F.obj B).inv ≫ F.bimodule.actRight ≫ r) ≫ r ▷ Y) ≫ μ[Y] := by
          rw [F.actRight_mul_braiding]
          simp only [Category.assoc]
          rw [hm, MonoidalCategory.tensorHom_def']
          monoidal
      _ = 𝟙 _ ⊗≫ (F.obj ◁ (((β_ F.obj B).inv ≫ r ▷ B) ≫ q) ≫ r ▷ Y) ≫ μ[Y] := by
          simp only [hq, Category.assoc]
      _ = 𝟙 _ ⊗≫ (r ▷ (B ⊗ F.obj) ≫ Y ◁ (B ◁ r)) ⊗≫ Y ◁ ((β_ Y B).inv ≫ q) ≫ μ[Y] := by
          rw [← braiding_inv_naturality_right, whisker_exchange]
          monoidal
      _ = _ := by
          rw [← whisker_exchange]
          monoidal

end DefectTQFT.Walls
