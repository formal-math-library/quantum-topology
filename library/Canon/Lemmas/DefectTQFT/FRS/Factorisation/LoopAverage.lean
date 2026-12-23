/-
The loop around the fragment of any coupon averages its morphism.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.BulkFields
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Standard.Expressions

/-!
# The loop averages

A loop of the algebra drawn around a coupon `g : U ⊗ V ⟶ A`, under `U` and over `V`, and joined to
the ribbon which leaves it, gives the average of `g`.  For bulk fields this is
`DefectTQFT.FrobeniusNetwork.loop_bareField`.

## Main results

* `DefectTQFT.FrobeniusNetwork.loopCross_comp_mul`: the loop gives the average.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj BraidedCategory

noncomputable section

namespace DefectTQFT.FrobeniusNetwork

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] (A : C)
  [FrobeniusObj A] {U V : C}

omit [BraidedCategory C] in
private theorem slide_first {X Y Z : C} (b : 𝟙_ C ⟶ X ⊗ Y) (s : Z ⊗ X ≅ X ⊗ Z)
    (t : Z ⊗ Y ≅ Y ⊗ Z)
    (h : (λ_ Z).inv ≫ b ▷ Z ≫ (α_ X Y Z).hom =
      (ρ_ Z).inv ≫ Z ◁ b ≫ (α_ Z X Y).inv ≫ s.hom ▷ Y ≫ (α_ X Z Y).hom ≫ X ◁ t.hom) :
    (λ_ Z).inv ≫ b ▷ Z ≫ (α_ X Y Z).hom ≫ X ◁ t.inv =
      (ρ_ Z).inv ≫ Z ◁ b ≫ (α_ Z X Y).inv ≫ s.hom ▷ Y ≫ (α_ X Z Y).hom := by
  rw [reassoc_of% h, ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id,
    MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- The pair created between `U` and `V` and drawn out is the pair created at the left whose
second leg crosses to the right. -/
theorem loopCross_eq : loopCross A U V = (λ_ (U ⊗ V)).inv ≫ copairing A ▷ (U ⊗ V) ≫
    (α_ A A (U ⊗ V)).hom ≫ A ◁ (fieldCrossing A U V).hom ≫ (α_ A (U ⊗ V) A).inv := by
  have hU := slide_first (copairing A) (β_ U A) (β_ U A) (by
    have h := BraidedCategory.braiding_naturality_right U (copairing A)
    rw [braiding_tensorUnit_right, braiding_tensor_right_hom] at h
    rw [← cancel_mono (α_ A A U).inv]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    calc (λ_ U).inv ≫ copairing A ▷ U
        = (ρ_ U).inv ≫ ((ρ_ U).hom ≫ (λ_ U).inv) ≫ copairing A ▷ U := by simp
      _ = _ := by simpa using ((ρ_ U).inv ≫= h).symm)
  calc loopCross A U V
      = 𝟙 _ ⊗≫ ((ρ_ U).inv ≫ U ◁ copairing A ≫ (α_ U A A).inv ≫ (β_ U A).hom ▷ A ≫
          (α_ A U A).hom) ▷ V ⊗≫ A ◁ U ◁ (β_ A V).hom ⊗≫ 𝟙 _ := by
        rw [loopCross, MonoidalCategory.tensorHom_def]
        monoidal
    _ = _ := by
        rw [← hU, fieldCrossing]
        simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
          crossRightwards]
        monoidal

/-- **The loop averages.** -/
theorem loopCross_comp_mul (g : U ⊗ V ⟶ A) :
    loopCross A U V ≫ (A ◁ g) ▷ A ≫ μ[A] ▷ A ≫ μ[A] =
      TensorCat.average (fieldCrossing A U V).hom (copairing A) g := by
  rw [loopCross_eq, TensorCat.average, MonObj.mul_assoc]
  monoidal

end DefectTQFT.FrobeniusNetwork

end
