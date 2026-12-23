import Canon.AGS.ModuliAlgebra
import Canon.Lemmas.AGS.GenusAction
import Canon.Lemmas.Pivotal.Ribbon

/-!
# The q-trace acts by a loop

When the monodromy `M` acts on `W` by the double braiding, its q-trace at `a` acts
by the loop coloured `a` around `W`, and the product of invariant elements acts by the composite.

## Main results

* `AGS.invariantOperator`: the operator of an invariant element.
* `AGS.invariantOperator_invariantMul`: the operator of a product.
* `AGS.invariantOperator_quantumTrace`: the operator of a q-trace.
* `AGS.IsFaithfulAction.bijective_invariantOperator`: every operator is one of exactly one element.
-/

open CategoryTheory MonoidalCategory CategoryTheory.BraidedCategory MonObj TensorCat

namespace AGS

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- The operator on `W` of an element `x : 𝟙 ⟶ A` of an object that acts. -/
abbrev invariantOperator {A W : C} (act : A ⊗ W ⟶ W) (x : 𝟙_ C ⟶ A) : W ⟶ W :=
  (λ_ W).inv ≫ x ▷ W ≫ act

/-- Under a faithful action an invariant element is known by its operator. -/
theorem IsFaithfulAction.bijective_invariantOperator {A W : C} [HasRightDual W]
    {act : A ⊗ W ⟶ W} (h : IsFaithfulAction act) :
    Function.Bijective (invariantOperator act) :=
  Function.Bijective.comp (g := fun f : 𝟙_ C ⊗ W ⟶ W => (λ_ W).inv ≫ f)
    ⟨fun _ _ e => (cancel_epi (λ_ W).inv).1 e, fun y => ⟨(λ_ W).hom ≫ y, by simp⟩⟩
    (h.bijective _)

/-- The operator of a product of invariant elements is the composite of the operators. -/
theorem invariantOperator_invariantMul {A W : C} [MonObj A] (act : A ⊗ W ⟶ W)
    (hmul : μ[A] ▷ W ≫ act = (α_ A A W).hom ≫ A ◁ act ≫ act) (x y : 𝟙_ C ⟶ A) :
    invariantOperator act (invariantMul x y) =
      invariantOperator act y ≫ invariantOperator act x := by
  simp only [invariantOperator, invariantMul, comp_whiskerRight, Category.assoc, hmul,
    MonoidalCategory.tensorHom_def']
  calc _ = 𝟙 _ ⊗≫ (𝟙_ C) ◁ (y ▷ W) ⊗≫ (x ▷ (A ⊗ W) ≫ A ◁ act) ≫ act := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

variable [BraidedCategory C] [RightRigidCategory C]

/-- **The operator of a q-trace** of a monodromy that acts by the double braiding is
the loop around `W`. -/
theorem invariantOperator_quantumTrace (θ : 𝟭 C ≅ 𝟭 C) {A W : C} (act : A ⊗ W ⟶ W)
    (M : Monodromy A) (a : C)
    (hM : matrixOperator act (M a) = (β_ a W).hom ≫ (β_ W a).hom) :
    invariantOperator act (quantumTrace θ M a) =
      @Pivotal.encircle C _ _ _ a (aᘁ : C) _ (twistedPairing θ a) W := by
  let _ := twistedPairing θ a
  obtain ⟨t, htd⟩ : ∃ t : a ⟶ a, t = θ.hom.app a := ⟨θ.hom.app a, rfl⟩
  have hε : ε_ (aᘁ : C) a = t ▷ (aᘁ : C) ≫ (β_ a (aᘁ : C)).hom ≫ ε_ a (aᘁ : C) :=
    htd ▸ Pivotal.twistedSwap_evaluation a (aᘁ : C) (θ.app a)
  have hl := linked_evaluation (C := C) a W
  rw [Iso.inv_hom_id_assoc] at hl
  have hc := braiding_naturality_right W
    (η_ a (aᘁ : C) ≫ t ▷ (aᘁ : C) ≫ (β_ a (aᘁ : C)).hom)
  rw [braiding_tensor_right_hom, braiding_tensorUnit_right] at hc
  have hn := braiding_naturality_left (Pivotal.monodromy W a) (aᘁ : C)
  rw [braiding_tensor_left_hom] at hn
  have hm := Pivotal.monodromy_naturality_right W t
  simp only [Pivotal.monodromy] at hn hm
  let m : (aᘁ : C) ⊗ a ⟶ A := M a
  have hm' : matrixOperator act m = (β_ a W).hom ≫ (β_ W a).hom := hM
  suffices key : (λ_ W).inv ≫
      ((η_ a (aᘁ : C) ≫ t ▷ (aᘁ : C) ≫ (β_ a (aᘁ : C)).hom) ≫ m) ▷ W ≫ act =
        Pivotal.encircle a (aᘁ : C) W by
    subst htd
    exact key
  rw [comp_whiskerRight_assoc, whiskerRight_comp_eq act m, hm', dualEval_eq]
  simp only [Pivotal.encircle, Pivotal.rightPartialTrace, Pivotal.monodromy, hε]
  symm
  calc _ = 𝟙 _ ⊗≫ W ◁ η_ a (aᘁ : C) ⊗≫
        (((β_ W a).hom ≫ (β_ a W).hom) ≫ W ◁ t) ▷ (aᘁ : C) ⊗≫
        W ◁ (β_ a (aᘁ : C)).hom ⊗≫
        (((β_ W (aᘁ : C)).hom ≫ (β_ W (aᘁ : C)).inv) ▷ a) ⊗≫
        W ◁ ε_ a (aᘁ : C) ⊗≫ 𝟙 _ := by rw [Iso.hom_inv_id]; monoidal
    _ = 𝟙 _ ⊗≫ W ◁ η_ a (aᘁ : C) ⊗≫ W ◁ t ▷ (aᘁ : C) ⊗≫
        (((β_ W a).hom ≫ (β_ a W).hom) ▷ (aᘁ : C) ≫ ((α_ W a (aᘁ : C)).hom ≫
          W ◁ (β_ a (aᘁ : C)).hom ≫ (α_ W (aᘁ : C) a).inv ≫ (β_ W (aᘁ : C)).hom ▷ a ≫
          (α_ (aᘁ : C) W a).hom)) ⊗≫
        (β_ W (aᘁ : C)).inv ▷ a ⊗≫ W ◁ ε_ a (aᘁ : C) ⊗≫ 𝟙 _ := by
      rw [← hm]; monoidal
    _ = 𝟙 _ ⊗≫ (W ◁ (η_ a (aᘁ : C) ≫ t ▷ (aᘁ : C) ≫ (β_ a (aᘁ : C)).hom) ≫
          (α_ W (aᘁ : C) a).inv ≫ (β_ W (aᘁ : C)).hom ▷ a ≫ (α_ (aᘁ : C) W a).hom) ⊗≫
        (aᘁ : C) ◁ ((β_ W a).hom ≫ (β_ a W).hom) ⊗≫
        (𝟙 ((aᘁ : C) ⊗ W ⊗ a) ⊗≫ (β_ W (aᘁ : C)).inv ▷ a ⊗≫ W ◁ ε_ a (aᘁ : C) ⊗≫ 𝟙 W) := by
      rw [hn]; monoidal
    _ = 𝟙 _ ⊗≫ (W ◁ (η_ a (aᘁ : C) ≫ t ▷ (aᘁ : C) ≫ (β_ a (aᘁ : C)).hom) ≫
          ((α_ W (aᘁ : C) a).inv ≫ (β_ W (aᘁ : C)).hom ▷ a ≫ (α_ (aᘁ : C) W a).hom ≫
            (aᘁ : C) ◁ (β_ W a).hom ≫ (α_ (aᘁ : C) a W).inv)) ⊗≫
        (aᘁ : C) ◁ ((β_ a W).hom ≫ (β_ W a).hom) ⊗≫ ε_ a (aᘁ : C) ▷ W ⊗≫ 𝟙 W := by
      rw [hl]; monoidal
    _ = _ := by rw [hc]; monoidal

end AGS
