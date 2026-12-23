/-
A loop of the network around a bulk insertion may be removed.
-/
import Canon.CategoryTheory.Monoidal.BimoduleStructure
import Canon.Lemmas.DefectTQFT.FRS.FrobeniusNetwork
import Canon.TensorCat.FRS.InductionBimodule

/-!
# The loop around a bulk insertion

A bulk field is a morphism of bimodules out of `U ⊗⁺ A ⊗⁻ V`.  A loop of the algebra around the
insertion passes under the ribbon of `U` and over that of `V`; its two halves are the two actions,
so for `η ≫ Δ ≫ μ = η` it may be removed.

## Main definitions

* `DefectTQFT.FrobeniusNetwork.bareField`: the field with the unit in the middle.
* `DefectTQFT.FrobeniusNetwork.loopCross`: the pair created between `U` and `V` and drawn out to
  the two sides.

## Main results

* `DefectTQFT.FrobeniusNetwork.bareField_whiskerRight_mul`: the product with a leg from below.
* `DefectTQFT.FrobeniusNetwork.loop_bareField`: the loop changes nothing.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory

namespace DefectTQFT.FrobeniusNetwork

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [FrobeniusObj A] {U V : C}

/-- A morphism out of `(U ⊗ A) ⊗ V` with the unit put in the middle. -/
def bareField (f : (U ⊗ A) ⊗ V ⟶ A) : U ⊗ V ⟶ A :=
  U ◁ ((λ_ V).inv ≫ η[A] ▷ V) ≫ (α_ U A V).inv ≫ f

variable [BraidedCategory C]

/-- The pair created between `U` and `V`, whose first leg passes under `U` to the left and whose
second leg passes over `V` to the right. -/
def loopCross (U V : C) : U ⊗ V ⟶ (A ⊗ (U ⊗ V)) ⊗ A :=
  U ◁ ((λ_ V).inv ≫ copairing A ▷ V) ≫
    (U ◁ (α_ A A V).hom ≫ (α_ U A (A ⊗ V)).inv) ≫
    ((β_ U A).hom ⊗ₘ (β_ A V).hom) ≫
    ((α_ A U (V ⊗ A)).hom ≫ A ◁ (α_ U V A).inv ≫ (α_ A (U ⊗ V) A).inv)

/-- A bulk field with the unit in the middle, multiplied from the right, is the field after the
crossing. -/
theorem bareField_whiskerRight_mul (f : (U ⊗ A) ⊗ V ⟶ A)
    (hr : f ▷ A ≫ μ[A] =
      ((BimoduleStructure.self A).induce false true U V).actRight ≫ f) :
    bareField A f ▷ A ≫ μ[A] =
      (α_ U V A).hom ≫ U ◁ (β_ A V).inv ≫ (α_ U A V).inv ≫ f := by
  have hr' : f ▷ A ≫ μ[A] = (α_ (U ⊗ A) V A).hom ≫ (U ⊗ A) ◁ (β_ A V).inv ≫
      (α_ (U ⊗ A) A V).inv ≫ ((α_ U A A).hom ≫ U ◁ μ[A]) ▷ V ≫ f := by
    simpa [BimoduleStructure.induce, BimoduleStructure.induceLeft, BimoduleStructure.induceRight,
      BimoduleStructure.self, crossLeftwards] using hr
  calc bareField A f ▷ A ≫ μ[A]
      = 𝟙 _ ⊗≫ U ◁ (η[A] ▷ (V ⊗ A) ≫ A ◁ (β_ A V).inv) ⊗≫
          U ◁ μ[A] ▷ V ⊗≫ f := by
        rw [bareField, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, hr']
        monoidal
    _ = 𝟙 _ ⊗≫ U ◁ (𝟙_ C ◁ (β_ A V).inv) ⊗≫ U ◁ (η[A] ▷ A ≫ μ[A]) ▷ V ⊗≫ f := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        rw [MonObj.one_mul]
        monoidal

/-- **A loop around a bulk insertion may be removed.** -/
theorem loop_bareField (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A) (f : (U ⊗ A) ⊗ V ⟶ A)
    (hl : A ◁ f ≫ μ[A] =
      ((BimoduleStructure.self A).induce false true U V).actLeft ≫ f)
    (hr : f ▷ A ≫ μ[A] =
      ((BimoduleStructure.self A).induce false true U V).actRight ≫ f) :
    loopCross A U V ≫ (A ◁ bareField A f) ▷ A ≫ μ[A] ▷ A ≫ μ[A] = bareField A f := by
  have hl' : A ◁ f ≫ μ[A] = (α_ A (U ⊗ A) V).inv ≫
      ((α_ A U A).inv ≫ (β_ U A).inv ▷ A ≫ (α_ U A A).hom ≫ U ◁ μ[A]) ▷ V ≫ f := by
    simpa [BimoduleStructure.induce, BimoduleStructure.induceLeft, BimoduleStructure.induceRight,
      BimoduleStructure.self, crossRightwards] using hl
  have hright := bareField_whiskerRight_mul A f hr
  have hunit : copairing A ≫ μ[A] = η[A] := by
    rw [copairing, Category.assoc, hμΔ, Category.comp_id]
  calc loopCross A U V ≫ (A ◁ bareField A f) ▷ A ≫ μ[A] ▷ A ≫ μ[A]
      = loopCross A U V ≫ (α_ A (U ⊗ V) A).hom ≫ A ◁ (bareField A f ▷ A ≫ μ[A]) ≫ μ[A] := by
        simp [MonObj.mul_assoc]
    _ = loopCross A U V ≫ (α_ A (U ⊗ V) A).hom ≫
          A ◁ ((α_ U V A).hom ≫ U ◁ (β_ A V).inv ≫ (α_ U A V).inv) ≫ A ◁ f ≫ μ[A] := by
        rw [hright]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = 𝟙 _ ⊗≫ U ◁ copairing A ▷ V ⊗≫ ((β_ U A).hom ▷ (A ⊗ V)) ⊗≫
          A ◁ (U ◁ ((β_ A V).hom ≫ (β_ A V).inv)) ⊗≫
          (β_ U A).inv ▷ (A ⊗ V) ⊗≫ U ◁ μ[A] ▷ V ⊗≫ f := by
        rw [hl', loopCross, MonoidalCategory.tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ U ◁ copairing A ▷ V ⊗≫
          ((β_ U A).hom ≫ (β_ U A).inv) ▷ (A ⊗ V) ⊗≫ U ◁ μ[A] ▷ V ⊗≫ f := by
        rw [Iso.hom_inv_id]
        monoidal
    _ = 𝟙 _ ⊗≫ U ◁ (copairing A ≫ μ[A]) ▷ V ⊗≫ f := by
        rw [Iso.hom_inv_id]
        monoidal
    _ = _ := by
        rw [hunit, bareField]
        monoidal

end DefectTQFT.FrobeniusNetwork
