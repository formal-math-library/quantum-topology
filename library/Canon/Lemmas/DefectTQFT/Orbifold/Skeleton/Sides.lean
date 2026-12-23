/-
The ends of a skeleton on the left of a line.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.BubbleLoop
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Combs

/-!
# The ends of a skeleton on the left of a line

On the left of a line the strands of a skeleton run down.  One strand of `A` that runs up is turned
by the pairing of `A`.  Read upwards, a strand that begins on the line going down gives the action
of `A` from the left and a strand that ends there the coaction.

## Main definitions

* `DefectTQFT.turnedStrand A`: one strand that runs up as a strand that runs down.

## Main results

* `DefectTQFT.turnedStrand_start`: the first strand that begins on the line, read upwards.
* `DefectTQFT.turnedStrand_stop`: the last strand that ends on the line, read upwards.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj TensorCat

noncomputable section

universe v u

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {A M : C}
  [FrobeniusObj A]

variable (A) in
/-- One strand of `A` that runs up as a strand that runs down, through the pairing of `A`. -/
def turnedStrand : A ⟶ ((strandRow A 1)ᘁ : C) :=
  pairingMapRight A ε[A] ≫ (ρ_ A).homᘁ

variable [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {l : A ⊗ M ⟶ M} (γ : A ⟶ A)

omit [FrobeniusObj A] in
/-- Both mates of a map agree under the twisted coevaluation. -/
theorem coevaluationTwisted_whiskerLeft {X Y : C} (f : X ⟶ Y) :
    coevaluationTwisted θ X ≫ (Xᘁ : C) ◁ f = coevaluationTwisted θ Y ≫ (fᘁ) ▷ Y := by
  have h : η_ X (Xᘁ : C) ≫ f ▷ (Xᘁ : C) = η_ Y (Yᘁ : C) ≫ Y ◁ (fᘁ) :=
    (coevaluation_comp_rightAdjointMate f).symm
  have hθ : θ.hom.app X ≫ f = f ≫ θ.hom.app Y := (θ.hom.naturality f).symm
  simp only [coevaluationTwisted, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp, hθ, MonoidalCategory.whiskerLeft_comp,
    ← BraidedCategory.braiding_naturality_left_assoc, reassoc_of% h,
    BraidedCategory.braiding_naturality_right_assoc, whisker_exchange]

/-- **The first strand of a skeleton on the left of a line gives the action of `A`.** -/
theorem turnedStrand_start (hθ : IsRibbon θ) (hs : IsSymmetricAlgebra A θ ε[A])
    (one_l : η[A] ▷ M ≫ l = (λ_ M).hom) (mul_l : μ[A] ▷ M ≫ l = (α_ A A M).hom ≫ A ◁ l ≫ l) :
    turnedStrand A ▷ M ≫ (SkeletonPart.start 0).inLeft θ γ l = l := by
  have h1 : (SkeletonPart.start 0).inLeft θ γ l =
      shrinkLeft θ l ((η[A] ≫ Δ[A]) ≫ A ◁ (ρ_ A).inv) := by
    rw [SkeletonPart.inLeft, ← shrinkLeft_comb_zero hθ one_l, stripLeft_shrinkLeft hθ mul_l]
    congr 1
    have h := (SkeletonPart.start 0).stripRight_strip (γ := γ) (MonObj.mul_one A)
      (MonObj.mul_assoc_flip A)
    rw [stripRight] at h
    rw [h, SkeletonPart.draw, coRight_mul_eq_comul, comb, fan]
    monoidal
  have h2 : strandRow A 1 ◁ turnedStrand A ≫ evaluationTwisted θ (strandRow A 1) =
      (ρ_ A).hom ▷ A ≫ μ[A] ≫ ε[A] := by
    rw [turnedStrand, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      ← whiskerRight_evaluationTwisted, whisker_exchange_assoc,
      pairingMapRight_evaluationTwisted hθ hs]
  rw [h1, shrinkLeft]
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ turnedStrand A ≫ (η[A] ≫ Δ[A]) ▷ ((strandRow A 1)ᘁ : C)) ▷ M ⊗≫
        (A ◁ (ρ_ A).inv) ▷ ((strandRow A 1)ᘁ : C) ▷ M ⊗≫
        A ◁ evaluationTwisted θ (strandRow A 1) ▷ M ⊗≫ l := by monoidal
    _ = 𝟙 _ ⊗≫ (η[A] ≫ Δ[A]) ▷ A ▷ M ⊗≫ A ◁ ((ρ_ A).inv ▷ A ≫ strandRow A 1 ◁ turnedStrand A ≫
        evaluationTwisted θ (strandRow A 1)) ▷ M ⊗≫ l := by
      rw [whisker_exchange]; monoidal
    _ = ((λ_ A).inv ≫ (η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ ε[A]) ≫
        (ρ_ A).hom) ▷ M ≫ l := by
      rw [h2]; monoidal
    _ = _ := by rw [copairing_form_right]; simp

/-- **The last strand of a skeleton on the left of a line gives the coaction of `A`.** -/
theorem turnedStrand_stop (hθ : IsRibbon θ) (hs : IsSymmetricAlgebra A θ ε[A]) :
    (withLeftIso A M 0).hom ≫ (SkeletonPart.stop 0).inLeft θ γ l =
      coLeft l ≫ turnedStrand A ▷ M := by
  have h1 : (SkeletonPart.stop 0).strip γ = 𝟙 (strandRow A 1) := by
    calc
      _ = (λ_ A).inv ▷ 𝟙_ C ≫ (η[A] ▷ A ≫ μ[A]) ▷ 𝟙_ C := by
        rw [SkeletonPart.strip, SkeletonPart.draw]; monoidal
      _ = _ := by rw [MonObj.one_mul]; simp
  have h2 : coevaluationTwisted θ (strandRow A 1) ≫ ((strandRow A 1)ᘁ : C) ◁ (ρ_ A).hom =
      (η[A] ≫ Δ[A]) ≫ turnedStrand A ▷ A := by
    rw [turnedStrand, comp_whiskerRight, ← Category.assoc, ← coevaluationTwisted_eq_copairing hs,
      coevaluationTwisted_whiskerLeft]
  have h3 : turnedStrip θ (𝟙 (strandRow A 1)) =
      dualUnit C ≫ (η[A] ≫ Δ[A]) ≫ turnedStrand A ▷ A := by
    rw [turnedStrip, evaluationTwisted_unit hθ, ← h2]
    calc
      _ = 𝟙 _ ⊗≫ (coevaluationTwisted θ (strandRow A 1) ▷ _ ≫ _ ◁ dualUnit C) ⊗≫
          ((strandRow A 1)ᘁ : C) ◁ (ρ_ A).hom := by monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  rw [← Iso.eq_inv_comp, withLeftIso_zero_inv, SkeletonPart.inLeft, h1, h3, stripLeft, coLeft]
  refine (Category.comp_id _).trans ?_
  calc
    _ = dualUnit C ▷ M ⊗≫ (η[A] ≫ Δ[A]) ▷ M ⊗≫
        (turnedStrand A ▷ (A ⊗ M) ≫ ((strandRow A 1)ᘁ : C) ◁ l) := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

end DefectTQFT

end
