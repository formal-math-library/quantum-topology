import Canon.Lemmas.AGS.FaithfulAction
import Canon.Lemmas.AGS.TorusFamilies

/-!
# The loop algebra of the punctured torus acts faithfully on the coend

The two copies of the coend `F` act on `F` by the product and by the loop family.  The composite
is read, on each component, through the pairing `ω` of two loops linked once; when this pairing
is non-degenerate the action is faithful.

## Main results

* `AGS.exists_loopPairing`: the loops around the objects and the pairing `ω`.
* `AGS.ι_comp_mul_eq_braiding`: the product with a leg on the right is the product with that
  leg on the left after a braid.
* `AGS.isFaithfulAction_torus`: faithfulness.
-/

open CategoryTheory MonoidalCategory CategoryTheory.BraidedCategory

namespace AGS

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
  (F : CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint]

/-- The coend acts on every object by a loop around it, and two loops linked once give a pairing
of the coend with itself. -/
theorem exists_loopPairing : ∃ (loop : ∀ X : C, F.X ⊗ X ⟶ X) (ω : F.X ⊗ F.X ⟶ 𝟙_ C),
    (∀ (V X : C) [HasRightDual V], F.ι V ▷ X ≫ loop X =
      (α_ (Vᘁ : C) V X).hom ≫ dualEval V ((β_ V X).hom ≫ (β_ X V).hom)) ∧
    ∀ (X : C) [HasRightDual X], F.X ◁ F.ι X ≫ ω = (α_ F.X (Xᘁ : C) X).inv ≫
      (β_ F.X (Xᘁ : C)).hom ▷ X ≫ (α_ (Xᘁ : C) F.X X).hom ≫ (Xᘁ : C) ◁ loop X ≫
        ε_ X (Xᘁ : C) := by
  have key : ∀ X : C, ∃ l : F.X ⊗ X ⟶ X, ∀ (V : C) [HasRightDual V], F.ι V ▷ X ≫ l =
      (α_ (Vᘁ : C) V X).hom ≫ dualEval V ((β_ V X).hom ≫ (β_ X V).hom) := fun X =>
    exists_action_of_natural F _ fun f => by
      rw [braiding_naturality_left_assoc, braiding_naturality_right, Category.assoc]
  choose loop hloop using key
  have hnat : ∀ {X Y : C} (f : X ⟶ Y), F.X ◁ f ≫ loop Y = loop X ≫ f := fun {X Y} f => by
    refine F.whiskerRight_hom_ext X fun V _ => ?_
    rw [← whisker_exchange_assoc, hloop, reassoc_of% hloop X V, dualEval_comp,
      associator_naturality_right_assoc, whiskerLeft_dualEval, braiding_naturality_right_assoc,
      braiding_naturality_left, Category.assoc]
  obtain ⟨ω, hω⟩ := F.exists_desc_whiskerLeft F.X (fun X _ => (α_ F.X (Xᘁ : C) X).inv ≫
      (β_ F.X (Xᘁ : C)).hom ▷ X ≫ (α_ (Xᘁ : C) F.X X).hom ≫ (Xᘁ : C) ◁ loop X ≫ ε_ X (Xᘁ : C))
    fun X Y _ _ f => by
      rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
        braiding_naturality_right, comp_whiskerRight_assoc, associator_naturality_left_assoc,
        ← whisker_exchange_assoc, rightAdjointMate_comp_evaluation,
        associator_inv_naturality_right_assoc, whisker_exchange_assoc,
        associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc (Yᘁ : C),
        ← MonoidalCategory.whiskerLeft_comp_assoc (Yᘁ : C), hnat]
  exact ⟨loop, ω, fun V X _ => hloop X V, hω⟩

/-- The product with a leg on the right is the product with that leg on the left after the free
factor has crossed over the dual of the leg and back under the leg. -/
theorem ι_comp_mul_eq_braiding (X : C) [HasRightDual X] :
    F.X ◁ F.ι X ≫ F.mul = (α_ F.X (Xᘁ : C) X).inv ≫ (β_ F.X (Xᘁ : C)).hom ▷ X ≫
      (α_ (Xᘁ : C) F.X X).hom ≫ (Xᘁ : C) ◁ (β_ X F.X).inv ≫
      (α_ (Xᘁ : C) X F.X).inv ≫ F.ι X ▷ F.X ≫ F.mul := by
  refine F.whiskerRight_hom_ext _ fun U _ => ?_
  rw [← MonoidalCategory.tensorHom_def_assoc, mul_tensorLeg,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, braiding_naturality_left,
    comp_whiskerRight_assoc, associator_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, braiding_inv_naturality_left,
    MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
    ← MonoidalCategory.tensorHom_def'_assoc, mul_tensorLeg]
  symm
  calc _ = 𝟙 _ ⊗≫ (β_ ((Uᘁ : C) ⊗ U) (Xᘁ : C)).hom ▷ X ⊗≫
        (Xᘁ : C) ◁ ((β_ X ((Uᘁ : C) ⊗ U)).inv ≫ (α_ X (Uᘁ : C) U).inv ≫
          (β_ X (Uᘁ : C)).hom ▷ U) ⊗≫
        (β_ (Xᘁ : C) (Uᘁ : C)).hom ▷ X ▷ U ⊗≫ tensorLeg F X U := by
        simp only [coendBraid, braiding_tensor_left_hom (Xᘁ : C) X (Uᘁ : C)]
        monoidal
    _ = 𝟙 _ ⊗≫ (β_ ((Uᘁ : C) ⊗ U) (Xᘁ : C)).hom ▷ X ⊗≫
        (((Xᘁ : C) ⊗ (Uᘁ : C)) ◁ (β_ X U).inv ≫
          (β_ (Xᘁ : C) (Uᘁ : C)).hom ▷ (X ⊗ U)) ⊗≫ tensorLeg F X U := by
        rw [braiding_tensor_right_inv]
        simp only [Category.assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight, Category.comp_id]
        monoidal
    _ = 𝟙 _ ⊗≫ (β_ ((Uᘁ : C) ⊗ U) (Xᘁ : C)).hom ▷ X ⊗≫
        (β_ (Xᘁ : C) (Uᘁ : C)).hom ▷ (U ⊗ X) ⊗≫
          (((Uᘁ : C) ⊗ (Xᘁ : C)) ◁ (β_ X U).inv ≫ tensorLeg F X U) := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ ((Uᘁ : C) ⊗ U) (Xᘁ : C)).hom ▷ X ⊗≫
        ((β_ (Xᘁ : C) (Uᘁ : C)).hom ≫ (β_ (Xᘁ : C) (Uᘁ : C)).inv) ▷ (U ⊗ X) ⊗≫
          tensorLeg F U X := by
        rw [braiding_inv_comp_tensorLeg]; monoidal
    _ = _ := by
        rw [Iso.hom_inv_id]
        simp only [coendBraid]
        monoidal

omit [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- Two strands that pass an object meet the second component there. -/
theorem strand_move (a b P Q : C) {Q' : C} (u : b ⊗ Q ⟶ Q') :
    (β_ (a ⊗ b) (P ⊗ Q)).inv ≫ (α_ a b (P ⊗ Q)).hom ≫
        a ◁ ((α_ b P Q).inv ≫ (β_ b P).hom ▷ Q ≫ (α_ P b Q).hom ≫ P ◁ u) ≫
        (α_ a P Q').inv ≫ (β_ a P).hom ▷ Q' ≫ (α_ P a Q').hom =
      (α_ P Q (a ⊗ b)).hom ≫ P ◁ ((β_ (a ⊗ b) Q).inv ≫ (α_ a b Q).hom ≫ a ◁ u) := by
  rw [Iso.inv_comp_eq]
  symm
  calc _ = 𝟙 _ ⊗≫ (β_ (a ⊗ b) P).hom ▷ Q ⊗≫
        P ◁ ((β_ (a ⊗ b) Q).hom ≫ (β_ (a ⊗ b) Q).inv) ⊗≫ P ◁ a ◁ u ⊗≫ 𝟙 _ := by
        simp only [braiding_tensor_right_hom]
        monoidal
    _ = 𝟙 _ ⊗≫ a ◁ (β_ b P).hom ▷ Q ⊗≫
          ((β_ a P).hom ▷ (b ⊗ Q) ≫ (P ⊗ a) ◁ u) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id, braiding_tensor_left_hom]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

variable [RightRigidCategory C]

/-- **The punctured torus acts faithfully on the coend** when the pairing of two linked loops is
non-degenerate. -/
theorem isFaithfulAction_torus {Ψ : ∀ V : C, V ⊗ F.X ⟶ V ⊗ F.X}
    (hΨ : ∀ (V X : C) [HasRightDual X], V ◁ F.ι X ≫ Ψ V =
      conjLeft (Xᘁ : C) ((β_ V X).hom ≫ (β_ X V).hom) ≫ V ◁ F.ι X)
    {B : F.X ⊗ F.X ⟶ F.X}
    (hB : ∀ (V : C) [HasRightDual V],
      F.ι V ▷ F.X ≫ B = (α_ (Vᘁ : C) V F.X).hom ≫ dualEval V (Ψ V))
    {loop : ∀ X : C, F.X ⊗ X ⟶ X}
    (hloop : ∀ (V X : C) [HasRightDual V], F.ι V ▷ X ≫ loop X =
      (α_ (Vᘁ : C) V X).hom ≫ dualEval V ((β_ V X).hom ≫ (β_ X V).hom))
    {ω : F.X ⊗ F.X ⟶ 𝟙_ C}
    (hω : ∀ (X : C) [HasRightDual X], F.X ◁ F.ι X ≫ ω = (α_ F.X (Xᘁ : C) X).inv ≫
      (β_ F.X (Xᘁ : C)).hom ▷ X ≫ (α_ (Xᘁ : C) F.X X).hom ≫ (Xᘁ : C) ◁ loop X ≫
        ε_ X (Xᘁ : C))
    (hnd : ∀ Z : C, Function.Bijective fun x : Z ⟶ F.X => x ▷ F.X ≫ ω) :
    IsFaithfulAction ((α_ F.X F.X F.X).hom ≫ F.X ◁ B ≫ F.mul) := by
  have hBleg : ∀ (X : C) [HasRightDual X], F.X ◁ F.ι X ≫ B = (α_ F.X (Xᘁ : C) X).inv ≫
      (β_ F.X (Xᘁ : C)).hom ▷ X ≫ (α_ (Xᘁ : C) F.X X).hom ≫ (Xᘁ : C) ◁ loop X ≫ F.ι X :=
    fun X _ => by
    refine F.whiskerRight_hom_ext _ fun V _ => ?_
    rw [← whisker_exchange_assoc, hB, associator_naturality_right_assoc, whiskerLeft_dualEval,
      hΨ, ← dualEval_comp, reassoc_of% dualEval_conjLeft V (Xᘁ : C),
      associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, braiding_naturality_left,
      comp_whiskerRight_assoc, associator_naturality_middle_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, hloop, MonoidalCategory.whiskerLeft_comp_assoc]
  let k₀ : F.X ⊗ (F.X ⊗ F.X) ⟶ F.X :=
    (β_ (F.X ⊗ F.X) F.X).inv ≫ (α_ F.X F.X F.X).hom ≫ F.X ◁ B ≫ F.mul
  let m₀ : F.X ⊗ (F.X ⊗ F.X) ⟶ F.X :=
    (β_ (F.X ⊗ F.X) F.X).inv ≫ (α_ F.X F.X F.X).hom ≫ F.X ◁ ω ≫ (ρ_ F.X).hom
  have hops : ∀ X : C, matrixOperator k₀ (F.ι X) = matrixOperator m₀ (F.ι X) ≫
      (β_ F.X X).inv ≫ (β_ X F.X).inv ≫ regular F X := fun X => by
    have hm : matrixOperator m₀ (F.ι X) = (β_ (F.X ⊗ F.X) X).inv ≫ (α_ F.X F.X X).hom ≫
        F.X ◁ loop X ≫ (β_ F.X X).hom := by
      refine matrixOperator_eq _ _ ?_
      have hn : F.X ◁ ε_ X (Xᘁ : C) ≫ (ρ_ F.X).hom =
          ((α_ F.X (Xᘁ : C) X).inv ≫ (β_ F.X (Xᘁ : C)).hom ▷ X ≫
            (α_ (Xᘁ : C) F.X X).hom) ≫
            (Xᘁ : C) ◁ (β_ F.X X).hom ≫ (α_ (Xᘁ : C) X F.X).inv ≫
              ε_ X (Xᘁ : C) ▷ F.X ≫ (λ_ F.X).hom := by
        have hr := braiding_naturality_right F.X (ε_ X (Xᘁ : C))
        rw [braiding_tensor_right_hom, braiding_tensorUnit_right] at hr
        have hr' := congrArg (fun f => f ≫ (λ_ F.X).hom) hr
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at hr' ⊢
        exact hr'
      simp only [m₀]
      rw [braiding_inv_naturality_left_assoc, associator_naturality_right_assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc, hω]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [hn]
      have hs := strand_move F.X F.X (Xᘁ : C) X (loop X)
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc] at hs ⊢
      rw [reassoc_of% hs, dualEval_eq]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [hm]
    refine matrixOperator_eq _ _ ?_
    simp only [k₀]
    rw [braiding_inv_naturality_left_assoc, associator_naturality_right_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, hBleg]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [ι_comp_mul_eq_braiding, whiskerRight_comp_eq F.mul]
    have hs := strand_move F.X F.X (Xᘁ : C) X (loop X)
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc] at hs ⊢
    rw [reassoc_of% hs, Iso.inv_hom_id_assoc, whiskerLeft_dualEval, whiskerLeft_dualEval,
      whiskerLeft_dualEval, whiskerLeft_dualEval, Iso.hom_inv_id_assoc]
  have hm : ∀ Z : C, Function.Bijective fun x : Z ⟶ F.X ⊗ F.X =>
      x ▷ F.X ≫ (α_ F.X F.X F.X).hom ≫ F.X ◁ ω ≫ (ρ_ F.X).hom := by
    let t := tensorRightHomEquiv F.X F.X (F.Xᘁ : C) (𝟙_ C) ω
    have ht : IsIso t := isIso_of_bijective_comp _ fun Z => by
      have h := hnd Z
      have e : (fun x : Z ⟶ F.X => x ▷ F.X ≫ ω) =
          fun x => (tensorRightHomEquiv Z F.X (F.Xᘁ : C) (𝟙_ C)).symm (x ≫ t) := by
        funext x
        rw [tensorRightHomEquiv_symm_naturality, Equiv.symm_apply_apply]
      rw [e] at h
      exact (Equiv.comp_bijective _ _).1 h
    intro Z
    have e : (fun x : Z ⟶ F.X ⊗ F.X =>
        x ▷ F.X ≫ (α_ F.X F.X F.X).hom ≫ F.X ◁ ω ≫ (ρ_ F.X).hom) =
        fun x => (tensorRightHomEquiv Z F.X (F.Xᘁ : C) F.X).symm
          (x ≫ F.X ◁ t ≫ F.X ◁ (λ_ (F.Xᘁ : C)).hom) := by
      funext x
      have hω' : ω = (tensorRightHomEquiv F.X F.X (F.Xᘁ : C) (𝟙_ C)).symm t :=
        (Equiv.symm_apply_apply _ _).symm
      rw [hω']
      simp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk]
      monoidal
    rw [e]
    exact (Equiv.bijective _).comp ⟨fun x y hxy => (cancel_mono _).1 hxy,
      fun y => ⟨y ≫ inv (F.X ◁ t ≫ F.X ◁ (λ_ (F.Xᘁ : C)).hom), by simp⟩⟩
  have hmove : ∀ {Z W' : C} (x : Z ⟶ F.X ⊗ F.X) (r : (F.X ⊗ F.X) ⊗ F.X ⟶ W'),
      x ▷ F.X ≫ r = (β_ Z F.X).hom ≫ F.X ◁ x ≫ (β_ (F.X ⊗ F.X) F.X).inv ≫ r := fun x r => by
    rw [← reassoc_of% (braiding_naturality_left x F.X), Iso.hom_inv_id_assoc]
  have hnatT : ∀ {V V' : C} (f : V ⟶ V'),
      f ▷ F.X ≫ (β_ F.X V').inv ≫ (β_ V' F.X).inv ≫ regular F V' =
        ((β_ F.X V).inv ≫ (β_ V F.X).inv ≫ regular F V) ≫ f ▷ F.X := fun f => by
    rw [braiding_inv_naturality_left_assoc, braiding_inv_naturality_right_assoc,
      natural_matrixOperator F F.mul f]
    simp only [Category.assoc]
  have hTiso : ∀ X : C, IsIso ((β_ F.X X).inv ≫ (β_ X F.X).inv ≫ regular F X) := fun X => by
    have := (isActionFamily_regular F).isIso X
    infer_instance
  refine isFaithfulAction_of_bijective fun Z => ?_
  have hops' : ∀ (x : Z ⟶ F.X ⊗ F.X) (V : C), matrixOperator (F.X ◁ x ≫ k₀) (F.ι V) =
      matrixOperator (F.X ◁ x ≫ m₀) (F.ι V) ≫ (β_ F.X V).inv ≫ (β_ V F.X).inv ≫ regular F V :=
    fun x V => by
    have hp : ∀ r : F.X ⊗ (F.X ⊗ F.X) ⟶ F.X, matrixOperator (F.X ◁ x ≫ r) (F.ι V) =
        V ◁ x ≫ matrixOperator r (F.ι V) := fun r => by
      refine matrixOperator_eq _ _ ?_
      rw [← whisker_exchange_assoc, whiskerRight_comp_eq r, associator_naturality_right_assoc,
        whiskerLeft_dualEval]
    rw [hp, hp, hops, Category.assoc]
  have hext : ∀ {k k' : F.X ⊗ Z ⟶ F.X}, (∀ V : C, matrixOperator k (F.ι V) =
      matrixOperator k' (F.ι V)) → k = k' := fun {k k'} h => by
    refine F.whiskerRight_hom_ext Z fun V _ => ?_
    have e : ∀ j : F.X ⊗ Z ⟶ F.X, matrixOperator j (F.ι V) =
        @matrixOperator C _ _ _ _ _ j V (RightRigidCategory.rightDual V)
          (@CoendAlgebra.ι C _ _ _ F V (RightRigidCategory.rightDual V)) := fun j => by
      have e' := @natural_matrixOperator C _ _ _ F Z F.X j V V
        (RightRigidCategory.rightDual V) _ (𝟙 V)
      simp only [id_whiskerRight, Category.id_comp, Category.comp_id] at e'
      exact e'
    rw [whiskerRight_comp_eq k, whiskerRight_comp_eq k', e k, e k', h V]
  refine ⟨fun x y hxy => ?_, fun r => ?_⟩
  · have h₁ : F.X ◁ x ≫ k₀ = F.X ◁ y ≫ k₀ := by
      have h := hxy
      simp only [hmove] at h
      exact (cancel_epi _).1 h
    have h₂ : F.X ◁ x ≫ m₀ = F.X ◁ y ≫ m₀ := hext fun V => by
      have := hTiso V
      rw [← cancel_mono ((β_ F.X V).inv ≫ (β_ V F.X).inv ≫ regular F V), ← hops', ← hops', h₁]
    refine (hm Z).1 ?_
    change x ▷ F.X ≫ _ = y ▷ F.X ≫ _
    rw [hmove x, hmove y]
    exact congrArg _ h₂
  · let T : ∀ V : C, V ⊗ F.X ⟶ V ⊗ F.X :=
      fun V => (β_ F.X V).inv ≫ (β_ V F.X).inv ≫ regular F V
    have : ∀ V, IsIso (T V) := hTiso
    let k : F.X ⊗ Z ⟶ F.X := (β_ Z F.X).inv ≫ r
    obtain ⟨k', hk'⟩ := exists_action_of_natural F
      (fun V => matrixOperator k (F.ι V) ≫ inv (T V)) fun {V V'} f => by
        rw [← Category.assoc, natural_matrixOperator F k f, Category.assoc, Category.assoc]
        congr 1
        rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
        exact (hnatT f).symm
    obtain ⟨x, hx⟩ := (hm Z).2 ((β_ Z F.X).hom ≫ k')
    have h₂ : F.X ◁ x ≫ m₀ = k' := by
      have h := hx
      simp only [hmove] at h
      exact (cancel_epi _).1 h
    refine ⟨x, ?_⟩
    have h₁ : F.X ◁ x ≫ k₀ = k := hext fun V => by
      rw [hops', h₂, matrixOperator_eq k' _ (hk' V), Category.assoc]
      simp [T]
    change x ▷ F.X ≫ _ = r
    rw [hmove x]
    exact (congrArg ((β_ Z F.X).hom ≫ ·) h₁).trans (by simp [k])

end AGS
