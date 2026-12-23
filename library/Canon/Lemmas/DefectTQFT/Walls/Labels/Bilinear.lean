/-
The comultiplication of a Frobenius algebra over a pair is bilinear.
-/
import Canon.TensorCat.SurfaceDefects.AlgebraOver
import Canon.TensorCat.SurfaceDefects.BimodulePairAction

/-!
# The comultiplication of a Frobenius algebra over a pair

For a Frobenius algebra `F` over `(A, B)` the two algebras act through the elements `a · 1` and
`1 · b`, and the comultiplication commutes with all four actions on `F ⊗ F`.

* `DefectTQFT.Walls.labelBimod F`: `F` as an `A`–`B`-bimodule.
* `DefectTQFT.Walls.actLeft_comul_fst`, `DefectTQFT.Walls.actLeft_comul_snd`,
  `DefectTQFT.Walls.actRight_comul_fst`, `DefectTQFT.Walls.actRight_comul_snd`.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory
open TensorCat (FrobeniusAlgebraOver)

namespace DefectTQFT.Walls

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E] {A B : E}
  [MonObj A] [MonObj B]

/-- A Frobenius algebra over `(A, B)` as an `A`–`B`-bimodule. -/
abbrev labelBimod (F : FrobeniusAlgebraOver A B) : Bimod (Mon.mk A) (Mon.mk B) where
  X := F.obj
  actLeft := F.bimodule.actLeft
  actRight := F.bimodule.actRight
  one_actLeft := F.bimodule.one_actLeft
  left_assoc := F.bimodule.mul_actLeft
  actRight_one := F.bimodule.actRight_one
  right_assoc := F.bimodule.actRight_mul
  middle_assoc := F.bimodule.actLeft_actRight

variable (F : FrobeniusAlgebraOver A B)

/-- The image of `A` in a Frobenius algebra over `(A, B)`. -/
def leftElement : A ⟶ F.obj :=
  (ρ_ A).inv ≫ A ◁ η[F.obj] ≫ F.bimodule.actLeft

/-- The image of `B` in a Frobenius algebra over `(A, B)`. -/
def rightElement : B ⟶ F.obj :=
  (λ_ B).inv ≫ η[F.obj] ▷ B ≫ F.bimodule.actRight

/-- The action of `A` is multiplication with its image from the left. -/
theorem leftElement_mul : leftElement F ▷ F.obj ≫ μ[F.obj] = F.bimodule.actLeft := by
  simp only [leftElement, comp_whiskerRight, Category.assoc]
  rw [← (Iso.eq_inv_comp _).1 F.actLeft_mul, associator_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc, MonObj.one_mul]
  simp

/-- The action of `A` is multiplication with its image from the right, after passing over. -/
theorem braiding_leftElement_mul :
    (β_ A F.obj).hom ≫ F.obj ◁ leftElement F ≫ μ[F.obj] = F.bimodule.actLeft := by
  have h : (ρ_ (A ⊗ F.obj)).inv ≫ (A ⊗ F.obj) ◁ η[F.obj] ≫ F.bimodule.actLeft ▷ F.obj ≫
      μ[F.obj] = F.bimodule.actLeft := by
    rw [whisker_exchange_assoc, MonObj.mul_one, ← rightUnitor_inv_naturality_assoc,
      Iso.inv_hom_id, Category.comp_id]
  conv_rhs => rw [← h, F.actLeft_mul_braiding]
  simp only [leftElement, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [whisker_exchange_assoc, associator_naturality_right_assoc,
    ← rightUnitor_inv_naturality_assoc]
  simp

/-- The action of `B` is multiplication with its image from the right. -/
theorem mul_rightElement : F.obj ◁ rightElement F ≫ μ[F.obj] = F.bimodule.actRight := by
  simp only [rightElement, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← (Iso.inv_comp_eq _).2 F.actRight_mul, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, MonObj.mul_one]
  simp

/-- The action of `B` is multiplication with its image from the left, after passing under. -/
theorem braiding_rightElement_mul :
    (β_ F.obj B).hom ≫ rightElement F ▷ F.obj ≫ μ[F.obj] = F.bimodule.actRight := by
  simp only [rightElement, comp_whiskerRight, Category.assoc]
  rw [F.actRight_mul_braiding, associator_naturality_left_assoc, ← whisker_exchange_assoc,
    MonObj.one_mul, leftUnitor_naturality]
  simp

/-- The comultiplication respects the action of `A` on the first factor. -/
theorem actLeft_comul_fst :
    F.bimodule.actLeft ≫ Δ[F.obj] =
      A ◁ Δ[F.obj] ≫ pairLeftFst (labelBimod F) (labelBimod F) := by
  change _ = A ◁ Δ[F.obj] ≫ (α_ A F.obj F.obj).inv ≫ F.bimodule.actLeft ▷ F.obj
  rw [← leftElement_mul F, Category.assoc, FrobeniusObj.mul_comul', comp_whiskerRight,
    ← associator_inv_naturality_left_assoc, whisker_exchange_assoc]

/-- The comultiplication respects the action of `A` on the second factor. -/
theorem actLeft_comul_snd :
    F.bimodule.actLeft ≫ Δ[F.obj] =
      A ◁ Δ[F.obj] ≫ pairLeftSnd (labelBimod F) (labelBimod F) := by
  change _ = A ◁ Δ[F.obj] ≫ (α_ A F.obj F.obj).inv ≫ (β_ A F.obj).hom ▷ F.obj ≫
    (α_ F.obj A F.obj).hom ≫ F.obj ◁ F.bimodule.actLeft
  rw [← braiding_leftElement_mul F]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have h : ∀ {Z : E} (g : F.obj ⊗ F.obj ⊗ A ⟶ Z), (α_ A F.obj F.obj).inv ≫
      (β_ A F.obj).hom ▷ F.obj ≫ (α_ F.obj A F.obj).hom ≫ F.obj ◁ (β_ A F.obj).hom ≫ g =
      (β_ A (F.obj ⊗ F.obj)).hom ≫ (α_ F.obj F.obj A).hom ≫ g := fun g => by
    simp [braiding_tensor_right_hom]
  rw [h, braiding_naturality_right_assoc, ← associator_naturality_right_assoc,
    ← whisker_exchange_assoc, ← FrobeniusObj.mul_comul]

/-- The comultiplication respects the action of `B` on the second factor. -/
theorem actRight_comul_snd :
    F.bimodule.actRight ≫ Δ[F.obj] =
      Δ[F.obj] ▷ B ≫ pairRightSnd (labelBimod F) (labelBimod F) := by
  change _ = Δ[F.obj] ▷ B ≫ (α_ F.obj F.obj B).hom ≫ F.obj ◁ F.bimodule.actRight
  rw [← mul_rightElement F, Category.assoc, FrobeniusObj.mul_comul,
    MonoidalCategory.whiskerLeft_comp, ← associator_naturality_right_assoc,
    ← whisker_exchange_assoc]

/-- The comultiplication respects the action of `B` on the first factor. -/
theorem actRight_comul_fst :
    F.bimodule.actRight ≫ Δ[F.obj] =
      Δ[F.obj] ▷ B ≫ pairRightFst (labelBimod F) (labelBimod F) := by
  change _ = Δ[F.obj] ▷ B ≫ (α_ F.obj F.obj B).hom ≫ F.obj ◁ (β_ F.obj B).hom ≫
    (α_ F.obj B F.obj).inv ≫ F.bimodule.actRight ▷ F.obj
  rw [← braiding_rightElement_mul F]
  simp only [comp_whiskerRight, Category.assoc]
  have h : ∀ {Z : E} (g : (B ⊗ F.obj) ⊗ F.obj ⟶ Z), (α_ F.obj F.obj B).hom ≫
      F.obj ◁ (β_ F.obj B).hom ≫ (α_ F.obj B F.obj).inv ≫ (β_ F.obj B).hom ▷ F.obj ≫ g =
      (β_ (F.obj ⊗ F.obj) B).hom ≫ (α_ B F.obj F.obj).inv ≫ g := fun g => by
    simp [braiding_tensor_left_hom]
  rw [h, braiding_naturality_left_assoc, ← associator_inv_naturality_left_assoc,
    whisker_exchange_assoc, ← FrobeniusObj.mul_comul']

end DefectTQFT.Walls
