/-
A copairing carried around a pair of strands.
-/
import Canon.Lemmas.Pivotal.Ribbon
import Canon.DefectTQFT.Orbifold.SpecialDatum

/-!
# A copairing carried around a pair of strands

An action on `N` is transposed to `Nᘁ` by the right duality; under the other evaluation of
`(N, Nᘁ)` the two differ by carrying the algebra strand around, which does not change the
copairing of a symmetric Frobenius algebra.

## Main results

* `DefectTQFT.FrobeniusNetwork.whiskerRight_comp_rotate`: a copairing beside `W` whose second leg
  is carried around.
* `DefectTQFT.FrobeniusNetwork.dualActLeft_comp_evaluation`: the transposed action under the
  evaluation.
* `DefectTQFT.FrobeniusNetwork.action_comp_twistedEvaluation`: the action under the other
  evaluation.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory

namespace DefectTQFT.FrobeniusNetwork

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {A : C}

/-- A copairing that is invariant under rotation, left of `W`, with its second leg carried around
into a form `q` on `W ⊗ A`, is the copairing right of `W`, its first leg in `q`. -/
theorem whiskerRight_comp_rotate {W : C} {b : 𝟙_ C ⟶ A ⊗ A} {t : A ⟶ A}
    (hb : b ≫ (β_ A A).hom ≫ t ▷ A = b) (q : W ⊗ A ⟶ 𝟙_ C) :
    (λ_ W).inv ≫ b ▷ W ≫ (α_ A A W).hom ≫
        A ◁ ((β_ A W).hom ≫ W ◁ t ≫ q) ≫ (ρ_ A).hom =
      (ρ_ W).inv ≫ W ◁ b ≫ (α_ W A A).inv ≫ q ▷ A ≫ (λ_ A).hom := by
  have hb' : (b ≫ A ◁ t) ≫ (β_ A A).hom = b := by
    rw [Category.assoc, BraidedCategory.braiding_naturality_right, hb]
  have hq : A ◁ q ≫ (ρ_ A).hom =
      (β_ A (W ⊗ A)).hom ≫ q ▷ A ≫ (λ_ A).hom := by
    rw [← BraidedCategory.braiding_naturality_right_assoc, braiding_tensorUnit_right]
    simp
  have hW : (λ_ W).inv ≫ (b ≫ A ◁ t) ▷ W ≫ (α_ A A W).hom ≫ A ◁ (β_ A W).hom =
      (ρ_ W).inv ≫ W ◁ (b ≫ A ◁ t) ≫ (α_ W A A).inv ≫ (β_ A W).inv ▷ A ≫
        (α_ A W A).hom := by
    have h := BraidedCategory.braiding_naturality_left (b ≫ A ◁ t) W
    rw [braiding_tensor_left_hom, braiding_tensorUnit_left] at h
    simp only [Category.assoc] at h
    rw [← cancel_mono ((α_ A W A).inv ≫ (β_ A W).hom ▷ A ≫ (α_ W A A).hom)]
    simp only [Category.assoc]
    rw [h]
    simp
  calc _ = ((λ_ W).inv ≫ (b ≫ A ◁ t) ▷ W ≫ (α_ A A W).hom ≫ A ◁ (β_ A W).hom) ≫
        A ◁ q ≫ (ρ_ A).hom := by
        have e : A ◁ t ▷ W ≫ A ◁ (β_ A W).hom =
            A ◁ (β_ A W).hom ≫ A ◁ W ◁ t := by
          simp only [← MonoidalCategory.whiskerLeft_comp]
          exact congrArg (A ◁ ·) (BraidedCategory.braiding_naturality_left (t) W)
        simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
        rw [associator_naturality_middle_assoc, reassoc_of% e]
    _ = 𝟙 _ ⊗≫ W ◁ ((b ≫ A ◁ t) ≫ (β_ A A).hom) ⊗≫ q ▷ A ⊗≫ 𝟙 _ := by
        rw [hW, hq, braiding_tensor_right_hom]
        simp only [Category.assoc]
        rw [Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
          Category.id_comp]
        monoidal
    _ = _ := by
        rw [hb']
        monoidal

variable [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {N : C} (l : A ⊗ N ⟶ N)

omit [BraidedCategory C] in
/-- The transposed action under the evaluation of the right dual. -/
theorem dualActLeft_comp_evaluation :
    DefectTQFT.dualActLeft l ▷ N ≫ ε_ N (Nᘁ : C) =
      (α_ (Nᘁ : C) A N).hom ≫ (Nᘁ : C) ◁ l ≫ ε_ N (Nᘁ : C) := by
  calc _ = 𝟙 _ ⊗≫ ((Nᘁ : C) ⊗ A) ◁ η_ N (Nᘁ : C) ▷ N ⊗≫
        (((Nᘁ : C) ◁ l ≫ ε_ N (Nᘁ : C)) ▷ ((Nᘁ : C) ⊗ N) ≫
          𝟙_ C ◁ ε_ N (Nᘁ : C)) ⊗≫ 𝟙 _ := by
        rw [DefectTQFT.dualActLeft]
        monoidal
    _ = 𝟙 _ ⊗≫ ((Nᘁ : C) ⊗ A) ◁ (η_ N (Nᘁ : C) ▷ N ⊗≫ N ◁ ε_ N (Nᘁ : C)) ⊗≫
          ((Nᘁ : C) ◁ l ≫ ε_ N (Nᘁ : C)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        rw [ExactPairing.evaluation_coevaluation'']
        monoidal

/-- The action on `N` under the evaluation `N ⊗ Nᘁ ⟶ 𝟙` of the twist is the transposed action
under it with the algebra strand carried around. -/
theorem action_comp_twistedEvaluation (hθ : TensorCat.IsTwist θ) :
    letI := TensorCat.twistedPairing θ N
    l ▷ (Nᘁ : C) ≫ ε_ (Nᘁ : C) N =
      (α_ A N (Nᘁ : C)).hom ≫ (β_ A (N ⊗ (Nᘁ : C))).hom ≫ (N ⊗ (Nᘁ : C)) ◁ θ.hom.app A ≫
        (α_ N (Nᘁ : C) A).hom ≫ N ◁ DefectTQFT.dualActLeft l ≫ ε_ (Nᘁ : C) N := by
  let _ := TensorCat.twistedPairing θ N
  have he : ε_ (Nᘁ : C) N = θ.hom.app N ▷ (Nᘁ : C) ≫ (β_ N (Nᘁ : C)).hom ≫
      @ExactPairing.evaluation C _ _ N (Nᘁ : C) inferInstance := rfl
  rw [he]
  have hn : l ≫ θ.hom.app N = θ.hom.app (A ⊗ N) ≫ l := by
    simpa using θ.hom.naturality l
  calc _ = θ.hom.app (A ⊗ N) ▷ (Nᘁ : C) ≫ l ▷ (Nᘁ : C) ≫ (β_ N (Nᘁ : C)).hom ≫
        @ExactPairing.evaluation C _ _ N (Nᘁ : C) inferInstance := by
        rw [← comp_whiskerRight_assoc, hn, comp_whiskerRight_assoc]
    _ = θ.hom.app (A ⊗ N) ▷ (Nᘁ : C) ≫ (β_ (A ⊗ N) (Nᘁ : C)).hom ≫ (Nᘁ : C) ◁ l ≫
        @ExactPairing.evaluation C _ _ N (Nᘁ : C) inferInstance := by
        rw [BraidedCategory.braiding_naturality_left_assoc]
    _ = _ := by
        rw [hθ A N, MonoidalCategory.tensorHom_def']
        have hρ := dualActLeft_comp_evaluation l
        have e1 : N ◁ DefectTQFT.dualActLeft l ≫ θ.hom.app N ▷ (Nᘁ : C) =
            θ.hom.app N ▷ ((Nᘁ : C) ⊗ A) ≫ N ◁ DefectTQFT.dualActLeft l :=
          whisker_exchange _ _
        rw [reassoc_of% e1, BraidedCategory.braiding_naturality_right_assoc, hρ]
        obtain ⟨tA, htA⟩ : ∃ t : A ⟶ A, θ.hom.app A = t := ⟨_, rfl⟩
        obtain ⟨tN, htN⟩ : ∃ t : N ⟶ N, θ.hom.app N = t := ⟨_, rfl⟩
        simp only [Functor.id_obj, comp_whiskerRight, Category.assoc, htA, htN]
        have h2 : (β_ N A).hom ▷ (Nᘁ : C) ≫ (A ◁ tN) ▷ (Nᘁ : C) ≫ tA ▷ N ▷ (Nᘁ : C) ≫
              (β_ (A ⊗ N) (Nᘁ : C)).hom =
            (N ◁ tA) ▷ (Nᘁ : C) ≫ tN ▷ A ▷ (Nᘁ : C) ≫
              (β_ (N ⊗ A) (Nᘁ : C)).hom ≫ (Nᘁ : C) ◁ (β_ N A).hom := by
          rw [← BraidedCategory.braiding_naturality_left]
          simp only [← comp_whiskerRight_assoc]
          refine congrArg (fun x => x ▷ (Nᘁ : C) ≫ _) ?_
          rw [whisker_exchange, BraidedCategory.braiding_naturality_left,
            BraidedCategory.braiding_naturality_right_assoc]
        have h3 : (β_ A (N ⊗ (Nᘁ : C))).hom ≫ (N ⊗ (Nᘁ : C)) ◁ tA ≫
              (α_ N (Nᘁ : C) A).hom ≫ tN ▷ ((Nᘁ : C) ⊗ A) =
            (α_ A N (Nᘁ : C)).inv ≫ (β_ A N).hom ▷ (Nᘁ : C) ≫
              (N ◁ tA) ▷ (Nᘁ : C) ≫ tN ▷ A ▷ (Nᘁ : C) ≫ (α_ N A (Nᘁ : C)).hom ≫
              N ◁ (β_ A (Nᘁ : C)).hom := by
          rw [braiding_tensor_right_hom]
          simp only [Category.assoc, ← associator_inv_naturality_right_assoc,
            ← MonoidalCategory.whiskerLeft_comp_assoc]
          rw [← BraidedCategory.braiding_naturality_left]
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
            ← associator_naturality_middle_assoc, associator_naturality_left_assoc]
          rw [Iso.inv_hom_id_assoc, whisker_exchange]
        rw [reassoc_of% h2, reassoc_of% h3, Iso.hom_inv_id_assoc, braiding_tensor_left_hom,
          braiding_tensor_right_hom]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]

end DefectTQFT.FrobeniusNetwork
