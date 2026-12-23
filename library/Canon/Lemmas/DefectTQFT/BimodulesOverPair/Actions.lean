/-
The laws of the actions of a pair of algebras on a product of two bimodules.
-/
import Canon.TensorCat.SurfaceDefects.BimodulePairAction
import Mathlib.CategoryTheory.Monoidal.CommMon_

/-!
# The actions on a product of two bimodules

The two actions of `A` on `X ⊗ Y` and the two actions of `B` are unital and associative, the two
actions of one algebra commute up to the braiding of that algebra with itself, those of `A`
commute with those of `B`, and all four are natural in `X` and `Y`.
-/

universe v u

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj BraidedCategory

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E] {A B : E}
  [MonObj A] [MonObj B] (X Y : Bimod (Mon.mk A) (Mon.mk B))

omit [BraidedCategory E] in
/-- The unit of `A` fixes a bimodule. -/
theorem bimod_one_actLeft : η[A] ▷ X.X ≫ X.actLeft = (λ_ X.X).hom :=
  X.one_actLeft

omit [BraidedCategory E] in
/-- The unit of `B` fixes a bimodule. -/
theorem bimod_actRight_one : X.X ◁ η[B] ≫ X.actRight = (ρ_ X.X).hom :=
  X.actRight_one

omit [BraidedCategory E] in
/-- The left action of a bimodule is associative. -/
theorem bimod_mul_actLeft :
    μ[A] ▷ X.X ≫ X.actLeft = (α_ A A X.X).hom ≫ A ◁ X.actLeft ≫ X.actLeft :=
  X.left_assoc

omit [BraidedCategory E] in
/-- The right action of a bimodule is associative. -/
theorem bimod_actRight_mul :
    X.X ◁ μ[B] ≫ X.actRight = (α_ X.X B B).inv ≫ X.actRight ▷ B ≫ X.actRight :=
  X.right_assoc

omit [BraidedCategory E] in
/-- The actions of a bimodule commute. -/
theorem bimod_middle :
    X.actLeft ▷ B ≫ X.actRight = (α_ A X.X B).hom ≫ A ◁ X.actRight ≫ X.actLeft :=
  X.middle_assoc

omit [BraidedCategory E] in
/-- `pairLeftFst` is unital. -/
theorem pairLeftFst_one :
    η[A] ▷ (X.X ⊗ Y.X) ≫ pairLeftFst X Y = (λ_ (X.X ⊗ Y.X)).hom := by
  simp only [pairLeftFst]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, bimod_one_actLeft]
  monoidal

omit [BraidedCategory E] in
/-- `pairLeftFst` is associative. -/
theorem pairLeftFst_mul :
    μ[A] ▷ (X.X ⊗ Y.X) ≫ pairLeftFst X Y =
      (α_ A A (X.X ⊗ Y.X)).hom ≫ A ◁ pairLeftFst X Y ≫ pairLeftFst X Y := by
  simp only [pairLeftFst]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, bimod_mul_actLeft]
  monoidal

/-- `pairLeftSnd` is unital. -/
theorem pairLeftSnd_one :
    η[A] ▷ (X.X ⊗ Y.X) ≫ pairLeftSnd X Y = (λ_ (X.X ⊗ Y.X)).hom := by
  simp only [pairLeftSnd]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, braiding_naturality_left,
    comp_whiskerRight_assoc, associator_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp, bimod_one_actLeft, braiding_tensorUnit_left]
  monoidal

/-- `pairLeftSnd` is associative. -/
theorem pairLeftSnd_mul :
    μ[A] ▷ (X.X ⊗ Y.X) ≫ pairLeftSnd X Y =
      (α_ A A (X.X ⊗ Y.X)).hom ≫ A ◁ pairLeftSnd X Y ≫ pairLeftSnd X Y := by
  simp only [pairLeftSnd, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, braiding_naturality_left,
    comp_whiskerRight_assoc, associator_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp, bimod_mul_actLeft, braiding_tensor_left_hom,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  monoidal

/-- The two actions of `A` commute up to the braiding of `A`. -/
theorem pairLeft_comm :
    A ◁ pairLeftFst X Y ≫ pairLeftSnd X Y =
      (α_ A A (X.X ⊗ Y.X)).inv ≫ (β_ A A).hom ▷ (X.X ⊗ Y.X) ≫
        (α_ A A (X.X ⊗ Y.X)).hom ≫ A ◁ pairLeftSnd X Y ≫ pairLeftFst X Y := by
  simp only [pairLeftFst, pairLeftSnd, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    braiding_naturality_right, comp_whiskerRight_assoc, associator_naturality_left_assoc,
    ← whisker_exchange, braiding_tensor_right_hom, associator_inv_naturality_right_assoc]
  simp only [comp_whiskerRight, Category.assoc]
  monoidal

omit [BraidedCategory E] in
/-- `pairRightSnd` is unital. -/
theorem pairRightSnd_one :
    (X.X ⊗ Y.X) ◁ η[B] ≫ pairRightSnd X Y = (ρ_ (X.X ⊗ Y.X)).hom := by
  simp only [pairRightSnd]
  rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp, bimod_actRight_one]
  monoidal

omit [BraidedCategory E] in
/-- `pairRightSnd` is associative. -/
theorem pairRightSnd_mul :
    (X.X ⊗ Y.X) ◁ μ[B] ≫ pairRightSnd X Y =
      (α_ (X.X ⊗ Y.X) B B).inv ≫ pairRightSnd X Y ▷ B ≫ pairRightSnd X Y := by
  simp only [pairRightSnd]
  rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp, bimod_actRight_mul]
  monoidal

/-- `pairRightFst` is unital. -/
theorem pairRightFst_one :
    (X.X ⊗ Y.X) ◁ η[B] ≫ pairRightFst X Y = (ρ_ (X.X ⊗ Y.X)).hom := by
  simp only [pairRightFst]
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, braiding_naturality_right,
    whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc, ← comp_whiskerRight,
    bimod_actRight_one, braiding_tensorUnit_right]
  monoidal

/-- `pairRightFst` is associative. -/
theorem pairRightFst_mul :
    (X.X ⊗ Y.X) ◁ μ[B] ≫ pairRightFst X Y =
      (α_ (X.X ⊗ Y.X) B B).inv ≫ pairRightFst X Y ▷ B ≫ pairRightFst X Y := by
  simp only [pairRightFst, comp_whiskerRight, Category.assoc]
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, braiding_naturality_right,
    whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc, ← comp_whiskerRight,
    bimod_actRight_mul, braiding_tensor_right_hom, associator_naturality_left_assoc,
    ← whisker_exchange_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  monoidal

/-- The two actions of `B` commute up to the braiding of `B`. -/
theorem pairRight_comm :
    pairRightSnd X Y ▷ B ≫ pairRightFst X Y =
      (α_ (X.X ⊗ Y.X) B B).hom ≫ (X.X ⊗ Y.X) ◁ (β_ B B).hom ≫
        (α_ (X.X ⊗ Y.X) B B).inv ≫ pairRightFst X Y ▷ B ≫ pairRightSnd X Y := by
  simp only [pairRightFst, pairRightSnd, comp_whiskerRight, Category.assoc]
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, braiding_naturality_left,
    whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc, whisker_exchange,
    braiding_tensor_left_hom, associator_naturality_left_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  monoidal

/-- The action of `A` through `X` commutes with that of `B` through `X`. -/
theorem pairLeftFst_pairRightFst :
    pairLeftFst X Y ▷ B ≫ pairRightFst X Y =
      (α_ A (X.X ⊗ Y.X) B).hom ≫ A ◁ pairRightFst X Y ≫ pairLeftFst X Y := by
  simp only [pairLeftFst, pairRightFst, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight, bimod_middle]
  monoidal

omit [BraidedCategory E] in
/-- The action of `A` through `X` commutes with that of `B` through `Y`. -/
theorem pairLeftFst_pairRightSnd :
    pairLeftFst X Y ▷ B ≫ pairRightSnd X Y =
      (α_ A (X.X ⊗ Y.X) B).hom ≫ A ◁ pairRightSnd X Y ≫ pairLeftFst X Y := by
  simp only [pairLeftFst, pairRightSnd, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange,
    associator_inv_naturality_right_assoc]
  monoidal

/-- The action of `A` through `Y` commutes with that of `B` through `Y`. -/
theorem pairLeftSnd_pairRightSnd :
    pairLeftSnd X Y ▷ B ≫ pairRightSnd X Y =
      (α_ A (X.X ⊗ Y.X) B).hom ≫ A ◁ pairRightSnd X Y ≫ pairLeftSnd X Y := by
  simp only [pairLeftSnd, pairRightSnd, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp, bimod_middle,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  monoidal

/-- The action of `A` through `Y` commutes with that of `B` through `X`. -/
theorem pairLeftSnd_pairRightFst :
    pairLeftSnd X Y ▷ B ≫ pairRightFst X Y =
      (α_ A (X.X ⊗ Y.X) B).hom ≫ A ◁ pairRightFst X Y ≫ pairLeftSnd X Y := by
  simp only [pairLeftSnd, pairRightFst, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, braiding_naturality_left,
    whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc, whisker_exchange,
    braiding_tensor_left_hom, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc (A ◁ X.actRight), braiding_naturality_right,
    comp_whiskerRight_assoc, associator_naturality_left_assoc, braiding_tensor_right_hom]
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  trans (α_ A (X.X ⊗ Y.X) B).hom ≫ A ◁ (α_ X.X Y.X B).hom ≫ (α_ A X.X (Y.X ⊗ B)).inv ≫
    ((β_ A X.X).hom ▷ (Y.X ⊗ B) ≫ (X.X ⊗ A) ◁ (β_ Y.X B).hom) ≫ (α_ (X.X ⊗ A) B Y.X).inv ≫
      (α_ X.X A B).hom ▷ Y.X ≫ (X.X ◁ (β_ A B).hom) ▷ Y.X ≫ (α_ X.X B A).inv ▷ Y.X ≫
        (α_ (X.X ⊗ B) A Y.X).hom ≫ X.actRight ▷ (A ⊗ Y.X) ≫ X.X ◁ Y.actLeft
  · monoidal
  · rw [← whisker_exchange]
    monoidal

section Naturality

variable {X Y} {X' Y' : Bimod (Mon.mk A) (Mon.mk B)} (f : X ⟶ X') (g : Y ⟶ Y')

omit [BraidedCategory E] in
/-- The left actions of the bimodules commute with their morphisms. -/
theorem bimod_hom_actLeft : X.actLeft ≫ f.hom = A ◁ f.hom ≫ X'.actLeft :=
  f.left_act_hom

omit [BraidedCategory E] in
/-- The right actions of the bimodules commute with their morphisms. -/
theorem bimod_hom_actRight : X.actRight ≫ f.hom = f.hom ▷ B ≫ X'.actRight :=
  f.right_act_hom

omit [BraidedCategory E] in
/-- `pairLeftFst` is natural. -/
theorem pairLeftFst_natural :
    pairLeftFst X Y ≫ (f.hom ⊗ₘ g.hom) = A ◁ (f.hom ⊗ₘ g.hom) ≫ pairLeftFst X' Y' := by
  simp only [pairLeftFst, tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← comp_whiskerRight_assoc, bimod_hom_actLeft, comp_whiskerRight_assoc,
    ← whisker_exchange, associator_inv_naturality_right_assoc,
    associator_inv_naturality_middle_assoc]

/-- `pairLeftSnd` is natural. -/
theorem pairLeftSnd_natural :
    pairLeftSnd X Y ≫ (f.hom ⊗ₘ g.hom) = A ◁ (f.hom ⊗ₘ g.hom) ≫ pairLeftSnd X' Y' := by
  simp only [pairLeftSnd, tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp, bimod_hom_actLeft,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc (A ◁ f.hom),
    braiding_naturality_right, comp_whiskerRight_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp]
  rw [associator_naturality_right_assoc, associator_naturality_left_assoc]

omit [BraidedCategory E] in
/-- `pairRightSnd` is natural. -/
theorem pairRightSnd_natural :
    pairRightSnd X Y ≫ (f.hom ⊗ₘ g.hom) = (f.hom ⊗ₘ g.hom) ▷ B ≫ pairRightSnd X' Y' := by
  simp only [pairRightSnd, tensorHom_def, comp_whiskerRight, Category.assoc]
  rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp, bimod_hom_actRight,
    associator_naturality_middle_assoc, associator_naturality_left_assoc]
  monoidal

/-- `pairRightFst` is natural. -/
theorem pairRightFst_natural :
    pairRightFst X Y ≫ (f.hom ⊗ₘ g.hom) = (f.hom ⊗ₘ g.hom) ▷ B ≫ pairRightFst X' Y' := by
  simp only [pairRightFst, tensorHom_def, comp_whiskerRight, Category.assoc]
  rw [← comp_whiskerRight_assoc, bimod_hom_actRight, comp_whiskerRight_assoc, ← whisker_exchange,
    associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc X'.X (g.hom ▷ B),
    braiding_naturality_left, whiskerLeft_comp_assoc]
  rw [associator_naturality_left_assoc,
    ← whisker_exchange_assoc f.hom (β_ Y.X B).hom]
  monoidal

end Naturality

end DefectTQFT
