/-
An inverse of a linear crossing is linear.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.BubbleVertex
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Split

/-!
# Inverses of crossings

A map back that is inverse to a linear crossing on the contractions is a linear crossing back.

## Main results

* `DefectTQFT.SpecialOrbifoldDatum.sheetBimodule`: `T` as a bimodule through one sheet.
* `DefectTQFT.SpecialOrbifoldDatum.IsCrossingBar.of_inverse`.
-/

universe w v u

noncomputable section

namespace DefectTQFT.SpecialOrbifoldDatum

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- The line label as a bimodule through the sheet `i`. -/
def sheetBimodule (i : Fin 2) : BimoduleStructure D.A D.A D.T where
  actLeft := D.bimodule.actLeft
  actRight := D.actAt i
  one_actLeft := D.bimodule.one_actLeft
  mul_actLeft := D.bimodule.mul_actLeft
  actRight_one := D.actAt_one i
  actRight_mul := D.actAt_mul i
  actLeft_actRight := D.actLeft_actAt i

/-- The other sheet carries a sheet past it. -/
theorem actAt_rev_comm (i : Fin 2) :
    D.actAt i.rev ▷ D.A ≫ D.actAt i =
      actFirstRight (!decide (i = 0)) (D.actAt i) D.A ≫ D.actAt i.rev := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · simp [actFirstRight, crossLeftwards, D.actSnd_actFst]
  · simp [actFirstRight, crossLeftwards, D.actSnd_actFst]

/-- The contraction above a crossing passes the other sheet. -/
theorem contraction_actFirstRight_rev {X : C} (P : BimoduleStructure D.A D.A X) (i : Fin 2) :
    contraction (D.actAt i) P.actLeft ▷ D.A ≫
        actFirstRight (decide (i = 0)) (D.actAt i.rev) X =
      actFirstRight (decide (i = 0)) (D.actAt i.rev) X ≫ contraction (D.actAt i) P.actLeft := by
  have e := contraction_natural (g := 𝟙 X) (l := P.actLeft) (l' := P.actLeft)
    (D.actAt_rev_comm i) (by simp)
  simp only [tensorHom_id, contraction_actFirstRight, Category.assoc] at e
  have hc : (BraidedCategory.crossLeftwards (!decide (i = 0)) X D.A).hom =
      (BraidedCategory.crossLeftwards (decide (i = 0)) D.A X).inv := by
    cases decide (i = 0) <;> simp [crossLeftwards]
  have hc' : (BraidedCategory.crossLeftwards (!decide (i = 0)) X D.A).inv =
      (BraidedCategory.crossLeftwards (decide (i = 0)) D.A X).hom := by
    cases decide (i = 0) <;> simp [crossLeftwards]
  rw [hc, hc'] at e
  simp only [actFirstRight, Category.assoc]
  rw [e]
  simp

variable {D}

/-- An inverse on the contractions of a linear crossing is a linear crossing back. -/
theorem IsCrossingBar.of_inverse {X : C} {P : BimoduleStructure D.A D.A X} {i : Fin 2}
    {t : X ⊗ D.T ⟶ D.T ⊗ X} (h : D.IsCrossing P i t) {s : D.T ⊗ X ⟶ X ⊗ D.T}
    (above_s : contraction (D.actAt i) P.actLeft ≫ s = s)
    (s_below : s ≫ contraction P.actRight D.bimodule.actLeft = s)
    (ts : t ≫ s = contraction P.actRight D.bimodule.actLeft)
    (st : s ≫ t = contraction (D.actAt i) P.actLeft) : D.IsCrossingBar P i s := by
  refine ⟨above_s, s_below, ?_, ?_, ?_⟩
  · symm
    calc
      _ = D.A ◁ (s ≫ contraction P.actRight (D.sheetBimodule i).actLeft) ≫
          actFirstLeft P.actLeft D.T := by
        change _ = D.A ◁ (s ≫ contraction P.actRight D.bimodule.actLeft) ≫ _
        rw [s_below]
      _ = D.A ◁ s ≫ (actFirstLeft P.actLeft D.T ≫ t) ≫ s := by
        rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc,
          contraction_actFirstLeft_comm P (D.sheetBimodule i), ts]
        rfl
      _ = (D.A ◁ contraction (D.sheetBimodule i).actRight P.actLeft ≫
          actFirstLeft (D.sheetBimodule i).actLeft X) ≫ s := by
        rw [h.left, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, st, Category.assoc]
        rfl
      _ = _ := by
        rw [contraction_actFirstLeft_comm (D.sheetBimodule i) P, Category.assoc]
        change _ ≫ contraction (D.actAt i) P.actLeft ≫ s = _
        rw [above_s]
        rfl
  · symm
    calc
      _ = (s ≫ contraction P.actRight (D.sheetBimodule i).actLeft) ▷ D.A ≫
          actSecondRight (D.actAt i) X := by
        change _ = (s ≫ contraction P.actRight D.bimodule.actLeft) ▷ D.A ≫ _
        rw [s_below]
      _ = s ▷ D.A ≫ (actSecondRight (D.actAt i) X ≫ t) ≫ s := by
        change _ ≫ actSecondRight (D.sheetBimodule i).actRight X = _
        rw [comp_whiskerRight, Category.assoc, Category.assoc,
          contraction_actSecondRight_comm P (D.sheetBimodule i), ts]
        rfl
      _ = (contraction (D.sheetBimodule i).actRight P.actLeft ▷ D.A ≫
          actSecondRight P.actRight D.T) ≫ s := by
        rw [h.right, Category.assoc, ← comp_whiskerRight_assoc, st, Category.assoc]
        rfl
      _ = _ := by
        rw [contraction_actSecondRight_comm (D.sheetBimodule i) P, Category.assoc]
        change _ ≫ contraction (D.actAt i) P.actLeft ≫ s = _
        rw [above_s]
  · symm
    calc
      _ = (s ≫ contraction P.actRight (D.sheetBimodule i.rev).actLeft) ▷ D.A ≫
          actSecondRight (D.actAt i.rev) X := by
        change _ = (s ≫ contraction P.actRight D.bimodule.actLeft) ▷ D.A ≫ _
        rw [s_below]
      _ = s ▷ D.A ≫ (actSecondRight (D.actAt i.rev) X ≫ t) ≫ s := by
        change _ ≫ actSecondRight (D.sheetBimodule i.rev).actRight X = _
        rw [comp_whiskerRight, Category.assoc, Category.assoc,
          contraction_actSecondRight_comm P (D.sheetBimodule i.rev), ts]
        rfl
      _ = (contraction (D.actAt i) P.actLeft ▷ D.A ≫
          actFirstRight (decide (i = 0)) (D.actAt i.rev) X) ≫ s := by
        rw [h.rightOther, Category.assoc, ← comp_whiskerRight_assoc, st, Category.assoc]
      _ = _ := by
        rw [D.contraction_actFirstRight_rev, Category.assoc, above_s]

end DefectTQFT.SpecialOrbifoldDatum

end
