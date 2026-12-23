import Canon.Lemmas.AGS.ActionFamily

/-!
# The two families of operators of the punctured torus on the coend

The loop `a` of the punctured torus acts on the coend `F` by the product of `F`; its operators
are the regular family.  The loop `b` acts by the family that carries `V` past `Xᘁ` and winds it
once around `X` on the component `Xᘁ ⊗ X`.  These two families satisfy the exchange relation of
two linked handles, and their commutator is the double braiding with `F`, corrected by a twist.

## Main results

* `AGS.whiskerLeft_ι_comp_regular`: the regular family on the components of `F`.
* `AGS.exists_loopFamily`: the family of the loop `b`.
* `AGS.regular_exchange_loop`: the exchange relation.
* `AGS.regular_commutator_loop`: the commutator.
-/

open CategoryTheory MonoidalCategory CategoryTheory.BraidedCategory

namespace AGS

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

omit [RightRigidCategory C] in
/-- The coevaluation passes a strand. -/
theorem coevaluation_whiskerRight_braiding (V P : C) [HasRightDual V] :
    η_ V (Vᘁ : C) ▷ P ≫ (α_ V (Vᘁ : C) P).hom ≫ V ◁ (β_ (Vᘁ : C) P).hom ≫
        (α_ V P (Vᘁ : C)).inv =
      (λ_ P).hom ≫ (ρ_ P).inv ≫ P ◁ η_ V (Vᘁ : C) ≫ (α_ P V (Vᘁ : C)).inv ≫
        (β_ V P).inv ▷ (Vᘁ : C) := by
  have h := braiding_naturality_left (η_ V (Vᘁ : C)) P
  rw [braiding_tensor_left_hom, braiding_tensorUnit_left] at h
  rw [← cancel_mono ((β_ V P).hom ▷ (Vᘁ : C) ≫ (α_ P V (Vᘁ : C)).hom)]
  simpa only [Category.assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id, Category.comp_id] using h

/-- The map `V ⊗ X ⟶ V ⊗ (Vᘁ ⊗ (V ⊗ X))` inserting the coevaluation. -/
def insertCoev (V X : C) [HasRightDual V] : V ⊗ X ⟶ V ⊗ ((Vᘁ : C) ⊗ (V ⊗ X)) :=
  (λ_ (V ⊗ X)).inv ≫ η_ V (Vᘁ : C) ▷ (V ⊗ X) ≫ (α_ V (Vᘁ : C) (V ⊗ X)).hom

omit [RightRigidCategory C] in
/-- A strand carried past an inserted pair of legs is unchanged. -/
theorem insertCoev_conjLeft (U V X : C) [HasRightDual V] (h : U ⊗ (V ⊗ X) ⟶ U ⊗ (V ⊗ X)) :
    U ◁ insertCoev V X ≫ conjLeft V (conjLeft (Vᘁ : C) h) = h ≫ U ◁ insertCoev V X := by
  have ht : conjLeft V (conjLeft (Vᘁ : C) h) = U ◁ (α_ V (Vᘁ : C) (V ⊗ X)).inv ≫
      conjLeft (V ⊗ (Vᘁ : C)) h ≫ U ◁ (α_ V (Vᘁ : C) (V ⊗ X)).hom := by
    rw [conjLeft_tensor]
    simp
  rw [ht]
  simp only [insertCoev, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    whiskerLeft_hom_inv_assoc]
  rw [conjLeft_naturality_assoc, conjLeft_unit]
  simp

omit [RightRigidCategory C] [BraidedCategory C] in
/-- A map after an inserted pair of legs may be made before it. -/
theorem comp_insertCoev (V X : C) [HasRightDual V] (f : V ⊗ X ⟶ V ⊗ X) :
    f ≫ insertCoev V X = insertCoev V X ≫ V ◁ (Vᘁ : C) ◁ f := by
  rw [insertCoev, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
  simp

omit [RightRigidCategory C] in
/-- The inverse braiding of two objects, as a morphism, has the inverse braiding of the duals
as its mate. -/
theorem rightAdjointMate_braiding_inv (V X : C) [HasRightDual V] [HasRightDual X] :
    @rightAdjointMate C _ _ (V ⊗ X) (X ⊗ V) hasRightDualTensor hasRightDualTensor
        (β_ X V).inv = (β_ (Xᘁ : C) (Vᘁ : C)).inv := by
  let iVX : HasRightDual (V ⊗ X) := hasRightDualTensor
  let _ : HasRightDual (X ⊗ V) := hasRightDualTensor
  have slide : (α_ (Xᘁ : C) (Vᘁ : C) V).inv ≫ (β_ (Xᘁ : C) (Vᘁ : C)).hom ▷ V ≫
      (α_ (Vᘁ : C) (Xᘁ : C) V).hom ≫ (Vᘁ : C) ◁ (β_ (Xᘁ : C) V).hom ≫
        (α_ (Vᘁ : C) V (Xᘁ : C)).inv ≫ ε_ V (Vᘁ : C) ▷ (Xᘁ : C) =
      (Xᘁ : C) ◁ ε_ V (Vᘁ : C) ≫ (β_ (Xᘁ : C) (𝟙_ C)).hom := by
    rw [braiding_naturality_right, braiding_tensor_right_hom]
    simp only [Category.assoc]
  have bend := braiding_inv_comp_evaluation V X
  suffices key : @rightAdjointMate C _ _ (V ⊗ X) (X ⊗ V) hasRightDualTensor hasRightDualTensor
      (β_ X V).inv ▷ (V ⊗ X) ≫ ε_ (V ⊗ X) iVX.rightDual =
      (β_ (Xᘁ : C) (Vᘁ : C)).inv ▷ (V ⊗ X) ≫ ε_ (V ⊗ X) iVX.rightDual by
    have h := congrArg (tensorRightHomEquiv _ (V ⊗ X) iVX.rightDual _) key
    erw [tensorRightHomEquiv_whiskerRight_comp_evaluation,
      tensorRightHomEquiv_whiskerRight_comp_evaluation] at h
    exact (cancel_mono _).1 h
  rw [rightAdjointMate_comp_evaluation]
  erw [ExactPairing.tensor_evaluation, ExactPairing.tensor_evaluation]
  symm
  calc _ = 𝟙 _ ⊗≫ (β_ (Xᘁ : C) (Vᘁ : C)).inv ▷ V ▷ X ⊗≫
        ((Xᘁ : C) ◁ ε_ V (Vᘁ : C) ≫ (β_ (Xᘁ : C) (𝟙_ C)).hom) ▷ X ⊗≫ ε_ X (Xᘁ : C) := by
        rw [braiding_tensorUnit_right]; monoidal
    _ = 𝟙 _ ⊗≫ ((β_ (Xᘁ : C) (Vᘁ : C)).inv ≫ (β_ (Xᘁ : C) (Vᘁ : C)).hom) ▷ (V ⊗ X) ⊗≫
          (Vᘁ : C) ◁ (β_ (Xᘁ : C) V).hom ▷ X ⊗≫
          (ε_ V (Vᘁ : C) ▷ ((Xᘁ : C) ⊗ X) ≫ (𝟙_ C) ◁ ε_ X (Xᘁ : C)) ⊗≫ 𝟙 _ := by
        rw [← slide]; monoidal
    _ = 𝟙 _ ⊗≫ (Vᘁ : C) ◁ (𝟙 ((Xᘁ : C) ⊗ V ⊗ X) ⊗≫ (β_ (Xᘁ : C) V).hom ▷ X ⊗≫
            V ◁ ε_ X (Xᘁ : C) ⊗≫ 𝟙 V) ⊗≫
          ε_ V (Vᘁ : C) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id, ← whisker_exchange]; monoidal
    _ = _ := by rw [← bend]; monoidal

variable (F : CoendAlgebra C)

/-- The coend map of `V ⊗ X`, with the dual `Xᘁ ⊗ Vᘁ`. -/
def tensorLeg (V X : C) [HasRightDual V] [HasRightDual X] :
    ((Xᘁ : C) ⊗ (Vᘁ : C)) ⊗ (V ⊗ X) ⟶ F.X :=
  @CoendAlgebra.ι C _ _ _ F (V ⊗ X) hasRightDualTensor

omit [RightRigidCategory C] in
/-- The product of two coend maps is the coend map of the tensor product after the braid. -/
theorem mul_tensorLeg (V X : C) [HasRightDual V] [HasRightDual X] :
    (F.ι V ⊗ₘ F.ι X) ≫ F.mul = coendBraid (Vᘁ : C) V (Xᘁ : C) X ≫ tensorLeg F V X :=
  F.mul_ι V X

omit [RightRigidCategory C] in
/-- The inverse braiding of the objects may be traded for that of their duals before the coend
map. -/
theorem braiding_inv_comp_tensorLeg (V X : C) [HasRightDual V] [HasRightDual X] :
    ((Vᘁ : C) ⊗ (Xᘁ : C)) ◁ (β_ X V).inv ≫ tensorLeg F X V =
      (β_ (Xᘁ : C) (Vᘁ : C)).inv ▷ (V ⊗ X) ≫ tensorLeg F V X := by
  have h := @CoendAlgebra.dinatural C _ _ _ F (V ⊗ X) (X ⊗ V) hasRightDualTensor
    hasRightDualTensor (β_ X V).inv
  rw [rightAdjointMate_braiding_inv] at h
  exact h.symm

variable [∀ X : C, (tensorLeft X).IsLeftAdjoint]

omit [RightRigidCategory C] in
/-- Maps out of `U ⊗ (V ⊗ F)` are determined by their restrictions along the legs. -/
theorem whiskerLeft₂_hom_ext (U V : C) {M : C} {f g : U ⊗ (V ⊗ F.X) ⟶ M}
    (h : ∀ (X : C) [HasRightDual X], U ◁ V ◁ F.ι X ≫ f = U ◁ V ◁ F.ι X ≫ g) : f = g := by
  rw [← cancel_epi (α_ U V F.X).hom]
  refine F.whiskerLeft_hom_ext _ fun X _ => ?_
  rw [associator_naturality_right_assoc, associator_naturality_right_assoc, h X]

/-- The regular family, the operators of the product of the coend algebra. -/
abbrev regular (V : C) : V ⊗ F.X ⟶ V ⊗ F.X := matrixOperator F.mul (F.ι V)

/-- The regular family is multiplicative. -/
theorem isActionFamily_regular : IsActionFamily (regular F) :=
  isActionFamily_matrixOperator F F.mul F.mul_assoc F.one_mul

omit [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- The regular family on the components of `F`: a pair of legs is inserted behind `Xᘁ`. -/
theorem whiskerLeft_ι_comp_regular (V X : C) [HasRightDual X] :
    V ◁ F.ι X ≫ regular F V = conjLeft (Xᘁ : C) (insertCoev V X) ≫
      V ◁ ((α_ (Xᘁ : C) (Vᘁ : C) (V ⊗ X)).inv ≫ tensorLeg F V X) := by
  calc V ◁ F.ι X ≫ regular F V
      = 𝟙 _ ⊗≫ η_ V (Vᘁ : C) ▷ (V ⊗ ((Xᘁ : C) ⊗ X)) ⊗≫
          V ◁ ((F.ι V ⊗ₘ F.ι X) ≫ F.mul) := by
        simp only [matrixOperator, tensorLeftHomEquiv, Equiv.coe_fn_mk]
        rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
          MonoidalCategory.tensorHom_def']
        monoidal
    _ = 𝟙 _ ⊗≫ (η_ V (Vᘁ : C) ▷ (V ⊗ (Xᘁ : C)) ≫
            (V ⊗ (Vᘁ : C)) ◁ (β_ V (Xᘁ : C)).hom) ▷ X ⊗≫
          V ◁ ((β_ (Vᘁ : C) (Xᘁ : C)).hom ▷ V) ▷ X ⊗≫
          V ◁ tensorLeg F V X := by
        rw [mul_tensorLeg]
        simp only [coendBraid, braiding_tensor_left_hom]
        monoidal
    _ = 𝟙 _ ⊗≫ (β_ V (Xᘁ : C)).hom ▷ X ⊗≫
          (η_ V (Vᘁ : C) ▷ (Xᘁ : C) ≫ (α_ V (Vᘁ : C) (Xᘁ : C)).hom ≫
            V ◁ (β_ (Vᘁ : C) (Xᘁ : C)).hom ≫ (α_ V (Xᘁ : C) (Vᘁ : C)).inv) ▷ (V ⊗ X) ⊗≫
          V ◁ tensorLeg F V X := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by
        rw [coevaluation_whiskerRight_braiding]
        simp only [conjLeft, insertCoev]
        monoidal

omit [RightRigidCategory C] in
/-- There is a multiplicative family on `F` that on the component `Xᘁ ⊗ X` carries `V` past `Xᘁ`
and winds it around `X`. -/
theorem exists_loopFamily : ∃ Ψ : ∀ V : C, V ⊗ F.X ⟶ V ⊗ F.X, IsActionFamily Ψ ∧
    ∀ (V X : C) [HasRightDual X], V ◁ F.ι X ≫ Ψ V =
      conjLeft (Xᘁ : C) ((β_ V X).hom ≫ (β_ X V).hom) ≫ V ◁ F.ι X := by
  have key : ∀ V : C, ∃ p : V ⊗ F.X ⟶ V ⊗ F.X, ∀ (X : C) [HasRightDual X], V ◁ F.ι X ≫ p =
      conjLeft (Xᘁ : C) ((β_ V X).hom ≫ (β_ X V).hom) ≫ V ◁ F.ι X := fun V => by
    refine F.exists_desc_whiskerLeft V _ fun X Y _ _ f => ?_
    rw [conjLeft_naturality_assoc, ← MonoidalCategory.whiskerLeft_comp, F.dinatural,
      MonoidalCategory.whiskerLeft_comp, ← conjLeft_whiskerLeft (Yᘁ : C) f,
      ← conjLeft_comp_assoc, ← conjLeft_comp_assoc]
    simp
  choose Ψ hΨ using key
  refine ⟨Ψ, ⟨fun {V V'} f => ?_, fun U V => ?_, ?_⟩, fun V X _ => hΨ V X⟩
  · refine F.whiskerLeft_hom_ext V fun X _ => ?_
    rw [whisker_exchange_assoc, hΨ, reassoc_of% hΨ V X, ← conjLeft_whiskerRight (Xᘁ : C) f,
      ← conjLeft_comp_assoc, whisker_exchange, ← conjLeft_whiskerRight (Xᘁ : C) f,
      ← conjLeft_comp_assoc]
    simp
  · rw [← cancel_mono (α_ U V F.X).hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
    refine F.whiskerLeft_hom_ext _ fun X _ => ?_
    rw [reassoc_of% hΨ (U ⊗ V) X, associator_naturality_right,
      associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hΨ,
      MonoidalCategory.whiskerLeft_comp_assoc, ← conjLeft_whiskerLeft V (F.ι X), ← conjLeft_comp,
      hΨ U X, conjLeft_comp V, conjLeft_whiskerLeft, conjLeft_conjLeft, whiskerLeft_conjLeft,
      ← conjLeft₂_comp_assoc, ← monodromy_tensor_left, conjLeft₂]
    simp
  · refine F.whiskerLeft_hom_ext _ fun X _ => ?_
    rw [hΨ, braiding_tensorUnit_left, braiding_tensorUnit_right]
    simp

omit [RightRigidCategory C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- A family given on the components, on a component of the form `(V ⊗ X)ᘁ ⊗ (V ⊗ X)`. -/
theorem whiskerLeft_tensorLeg_comp {U : C} {p : U ⊗ F.X ⟶ U ⊗ F.X}
    (h : ∀ Q : C, U ⊗ Q ⟶ U ⊗ Q)
    (hp : ∀ (X : C) [HasRightDual X], U ◁ F.ι X ≫ p = conjLeft (Xᘁ : C) (h X) ≫ U ◁ F.ι X)
    (V X : C) [HasRightDual V] [HasRightDual X] :
    U ◁ ((α_ (Xᘁ : C) (Vᘁ : C) (V ⊗ X)).inv ≫ tensorLeg F V X) ≫ p =
      conjLeft (Xᘁ : C) (conjLeft (Vᘁ : C) (h (V ⊗ X))) ≫
        U ◁ ((α_ (Xᘁ : C) (Vᘁ : C) (V ⊗ X)).inv ≫ tensorLeg F V X) := by
  have e : U ◁ tensorLeg F V X ≫ p =
      conjLeft ((Xᘁ : C) ⊗ (Vᘁ : C)) (h (V ⊗ X)) ≫ U ◁ tensorLeg F V X :=
    @hp (V ⊗ X) hasRightDualTensor
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, e, conjLeft_tensor]
  simp only [Category.assoc, whiskerLeft_inv_hom_assoc]

/-- **The exchange relation of the two families**, that of two linked handles. -/
theorem regular_exchange_loop {Ψ : ∀ V : C, V ⊗ F.X ⟶ V ⊗ F.X}
    (hΨ : ∀ (V X : C) [HasRightDual X], V ◁ F.ι X ≫ Ψ V =
      conjLeft (Xᘁ : C) ((β_ V X).hom ≫ (β_ X V).hom) ≫ V ◁ F.ι X) (U V : C) :
    U ◁ regular F V ≫ conjLeft V (Ψ U) =
      conjLeft V (Ψ U) ≫ (α_ U V F.X).inv ≫ ((β_ U V).hom ≫ (β_ V U).hom) ▷ F.X ≫
        (α_ U V F.X).hom ≫ U ◁ regular F V := by
  refine whiskerLeft₂_hom_ext F U V fun X _ => ?_
  have hl : ∀ L : (Xᘁ : C) ⊗ ((Vᘁ : C) ⊗ (V ⊗ X)) ⟶ F.X,
      U ◁ V ◁ L ≫ conjLeft V (Ψ U) = conjLeft V (U ◁ L ≫ Ψ U) := fun L => by
    rw [conjLeft_comp, conjLeft_whiskerLeft]
  have hU := whiskerLeft_tensorLeg_comp F (fun Q => (β_ U Q).hom ≫ (β_ Q U).hom)
    (fun Y _ => hΨ U Y) V X
  conv_lhs => rw [← MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_ι_comp_regular,
    MonoidalCategory.whiskerLeft_comp_assoc, hl, hU, conjLeft_comp V, conjLeft_whiskerLeft,
    conjLeft_conjLeft, whiskerLeft_conjLeft, ← conjLeft₂_comp_assoc, insertCoev_conjLeft,
    monodromy_tensor_right]
  conv_rhs => rw [← conjLeft_whiskerLeft V (F.ι X), ← conjLeft_comp_assoc, hΨ, conjLeft_comp V,
    conjLeft_whiskerLeft, Category.assoc, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, associator_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp, whiskerLeft_ι_comp_regular,
    MonoidalCategory.whiskerLeft_comp, whiskerLeft_conjLeft, conjLeft_conjLeft,
    ← reassoc_of% (conjLeft₂_whiskerRight (Xᘁ : C) ((β_ U V).hom ≫ (β_ V U).hom) (Q := X)),
    ← conjLeft₂_comp_assoc, ← conjLeft₂_comp_assoc]

omit [RightRigidCategory C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- The double braiding of a strand with an object, met after an inserted pair of legs of that
strand, moves to the inserted dual. -/
theorem insertCoev_monodromy (V P X : C) [HasRightDual V] :
    conjLeft P (insertCoev V X) ≫
        V ◁ ((α_ P (Vᘁ : C) (V ⊗ X)).inv ≫
          ((β_ (Vᘁ : C) P).inv ≫ (β_ P (Vᘁ : C)).inv) ▷ (V ⊗ X) ≫
          (α_ P (Vᘁ : C) (V ⊗ X)).hom) =
      conjLeft P (insertCoev V X) ≫ (α_ V P _).inv ≫
        ((β_ V P).hom ≫ (β_ P V).hom) ▷ _ ≫ (α_ V P _).hom := by
  have hc := coevaluation_whiskerRight_braiding (C := C) V P
  have hr := braiding_naturality_right P (η_ V (Vᘁ : C))
  rw [braiding_tensor_right_hom, braiding_tensorUnit_right] at hr
  have arc : P ◁ η_ V (Vᘁ : C) ≫ (α_ P V (Vᘁ : C)).inv ≫ (β_ V P).inv ▷ (Vᘁ : C) ≫
      (α_ V P (Vᘁ : C)).hom ≫ V ◁ ((β_ (Vᘁ : C) P).inv ≫ (β_ P (Vᘁ : C)).inv) =
    P ◁ η_ V (Vᘁ : C) ≫ (α_ P V (Vᘁ : C)).inv ≫ (β_ P V).hom ▷ (Vᘁ : C) ≫
      (α_ V P (Vᘁ : C)).hom := by
    rw [← cancel_epi ((λ_ P).hom ≫ (ρ_ P).inv)]
    simp only [Category.assoc]
    rw [← reassoc_of% hc]
    rw [← cancel_mono (V ◁ (β_ P (Vᘁ : C)).hom ≫ (α_ V (Vᘁ : C) P).inv)]
    simp only [Category.assoc]
    rw [hr]
    simp
  symm
  calc _ = 𝟙 _ ⊗≫ (β_ V P).hom ▷ X ⊗≫
        ((P ◁ η_ V (Vᘁ : C)) ⊗≫ ((β_ V P).inv ≫ (β_ V P).hom) ▷ (Vᘁ : C) ⊗≫
          (β_ P V).hom ▷ (Vᘁ : C) ⊗≫ 𝟙 (V ⊗ (P ⊗ (Vᘁ : C)))) ▷ (V ⊗ X) ⊗≫ 𝟙 _ := by
        simp only [conjLeft, insertCoev]
        monoidal
    _ = 𝟙 _ ⊗≫ (β_ V P).hom ▷ X ⊗≫ (P ◁ η_ V (Vᘁ : C) ≫ (α_ P V (Vᘁ : C)).inv ≫
          (β_ P V).hom ▷ (Vᘁ : C) ≫ (α_ V P (Vᘁ : C)).hom) ▷ (V ⊗ X) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; monoidal
    _ = _ := by
        rw [← arc]
        simp only [conjLeft, insertCoev]
        monoidal

/-- **The commutator of the two families** is the double braiding with `F`, with a map `t` of `V`
that the coevaluation absorbs with the double braiding of `V` and its dual. -/
theorem regular_commutator_loop {Ψ : ∀ V : C, V ⊗ F.X ⟶ V ⊗ F.X}
    (hΨ : ∀ (V X : C) [HasRightDual X], V ◁ F.ι X ≫ Ψ V =
      conjLeft (Xᘁ : C) ((β_ V X).hom ≫ (β_ X V).hom) ≫ V ◁ F.ι X) (V : C) [IsIso (Ψ V)]
    (t : V ⟶ V)
    (ht : η_ V (Vᘁ : C) ≫ t ▷ (Vᘁ : C) ≫ (β_ V (Vᘁ : C)).hom ≫ (β_ (Vᘁ : C) V).hom =
      η_ V (Vᘁ : C)) :
    regular F V ≫ inv (Ψ V) ≫ t ▷ F.X ≫ (β_ V F.X).hom ≫ (β_ F.X V).hom =
      inv (Ψ V) ≫ regular F V := by
  have hinv : ∀ (X : C) [HasRightDual X], V ◁ F.ι X ≫ inv (Ψ V) =
      conjLeft (Xᘁ : C) ((β_ X V).inv ≫ (β_ V X).inv) ≫ V ◁ F.ι X := fun X _ => by
    rw [IsIso.comp_inv_eq, Category.assoc, hΨ, ← conjLeft_comp_assoc]
    simp
  refine F.whiskerLeft_hom_ext V fun X _ => ?_
  have hmove : (Xᘁ : C) ◁ (Vᘁ : C) ◁ ((β_ X V).inv ≫ (β_ V X).inv) ≫
      (α_ (Xᘁ : C) (Vᘁ : C) (V ⊗ X)).inv ≫ tensorLeg F V X =
      ((α_ (Xᘁ : C) (Vᘁ : C) (V ⊗ X)).inv ≫
          ((β_ (Vᘁ : C) (Xᘁ : C)).inv ≫ (β_ (Xᘁ : C) (Vᘁ : C)).inv) ▷ (V ⊗ X) ≫
          (α_ (Xᘁ : C) (Vᘁ : C) (V ⊗ X)).hom) ≫
        (α_ (Xᘁ : C) (Vᘁ : C) (V ⊗ X)).inv ≫ tensorLeg F V X := by
    rw [associator_inv_naturality_right_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
      braiding_inv_comp_tensorLeg, whisker_exchange_assoc, braiding_inv_comp_tensorLeg]
    simp only [comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]
  have hn : ((β_ (V ⊗ X) V).inv ≫ (β_ V (V ⊗ X)).inv) ≫ t ▷ (V ⊗ X) ≫
      (β_ V (V ⊗ X)).hom ≫ (β_ (V ⊗ X) V).hom = t ▷ (V ⊗ X) := by
    rw [braiding_naturality_left_assoc, braiding_naturality_right]
    simp
  simp only [Category.assoc] at hn
  have hk : insertCoev V X ≫ t ▷ ((Vᘁ : C) ⊗ (V ⊗ X)) ≫ (α_ V (Vᘁ : C) (V ⊗ X)).inv ≫
      ((β_ V (Vᘁ : C)).hom ≫ (β_ (Vᘁ : C) V).hom) ▷ (V ⊗ X) ≫
        (α_ V (Vᘁ : C) (V ⊗ X)).hom = insertCoev V X := by
    simp only [insertCoev, Category.assoc]
    rw [associator_inv_naturality_left_assoc, Iso.hom_inv_id_assoc,
      ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
    simp only [Category.assoc, ht]
  have hnat : ∀ {Y : C} (K : Y ⟶ F.X),
      V ◁ K ≫ t ▷ F.X ≫ (β_ V F.X).hom ≫ (β_ F.X V).hom =
        t ▷ Y ≫ ((β_ V Y).hom ≫ (β_ Y V).hom) ≫ V ◁ K := fun K => by
    rw [whisker_exchange_assoc, braiding_naturality_right_assoc, braiding_naturality_left]
    simp only [Category.assoc]
  have hV := whiskerLeft_tensorLeg_comp F (fun Q => (β_ Q V).inv ≫ (β_ V Q).inv)
    (fun Y _ => hinv Y) V X
  calc V ◁ F.ι X ≫ regular F V ≫ inv (Ψ V) ≫ t ▷ F.X ≫ (β_ V F.X).hom ≫ (β_ F.X V).hom
      = conjLeft (Xᘁ : C) (insertCoev V X) ≫
          conjLeft (Xᘁ : C) (conjLeft (Vᘁ : C) ((β_ (V ⊗ X) V).inv ≫ (β_ V (V ⊗ X)).inv)) ≫
          conjLeft (Xᘁ : C) (t ▷ ((Vᘁ : C) ⊗ (V ⊗ X))) ≫
          ((β_ V ((Xᘁ : C) ⊗ (Vᘁ : C) ⊗ V ⊗ X)).hom ≫
            (β_ ((Xᘁ : C) ⊗ (Vᘁ : C) ⊗ V ⊗ X) V).hom) ≫
          V ◁ ((α_ (Xᘁ : C) (Vᘁ : C) (V ⊗ X)).inv ≫ tensorLeg F V X) := by
        rw [reassoc_of% whiskerLeft_ι_comp_regular F V X, reassoc_of% hV, hnat,
          conjLeft_whiskerRight]
    _ = conjLeft (Xᘁ : C) (insertCoev V X) ≫ (α_ V (Xᘁ : C) _).inv ≫
          ((β_ V (Xᘁ : C)).hom ≫ (β_ (Xᘁ : C) V).hom) ▷ _ ≫ (α_ V (Xᘁ : C) _).hom ≫
          V ◁ ((α_ (Xᘁ : C) (Vᘁ : C) (V ⊗ X)).inv ≫ tensorLeg F V X) := by
        rw [monodromy_tensor_right (Xᘁ : C), monodromy_tensor_right (Vᘁ : C)]
        simp only [← conjLeft_whiskerRight (Vᘁ : C) (Q := V ⊗ X) t, ← conjLeft_comp_assoc,
          Category.assoc]
        rw [hn, conjLeft_whiskerRight, hk]
    _ = conjLeft (Xᘁ : C) (insertCoev V X) ≫
          V ◁ ((Xᘁ : C) ◁ (Vᘁ : C) ◁ ((β_ X V).inv ≫ (β_ V X).inv) ≫
            (α_ (Xᘁ : C) (Vᘁ : C) (V ⊗ X)).inv ≫ tensorLeg F V X) := by
        rw [hmove, MonoidalCategory.whiskerLeft_comp _ (_ ≫ _ ≫ _),
          reassoc_of% (insertCoev_monodromy V (Xᘁ : C) X)]
    _ = _ := by
        rw [reassoc_of% hinv X, whiskerLeft_ι_comp_regular, ← conjLeft_comp_assoc,
          comp_insertCoev, conjLeft_comp_assoc, conjLeft_whiskerLeft,
          ← MonoidalCategory.whiskerLeft_comp]

end AGS
