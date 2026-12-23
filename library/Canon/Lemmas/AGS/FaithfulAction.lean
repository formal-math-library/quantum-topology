import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Faithful actions

An action `act : L ⊗ W ⟶ W` is faithful when its transpose `L ⟶ W ⊗ Wᘁ` is invertible, that is
when the morphisms into `L` are the families of endomorphisms of `W`.  The action of a product
`L ⊗ L'` on `W ⊗ W'`, the second factor carried past `W`, is faithful when both are.
-/

open CategoryTheory MonoidalCategory BraidedCategory

namespace AGS

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- The transpose `L ⟶ W ⊗ Wᘁ` of an action is invertible. -/
def IsFaithfulAction {L W : C} [HasRightDual W] (act : L ⊗ W ⟶ W) : Prop :=
  IsIso (tensorRightHomEquiv L W (Wᘁ : C) W act)

omit [MonoidalCategory C] in
/-- A map that induces bijections on the morphisms into it is an isomorphism. -/
theorem isIso_of_bijective_comp {A B : C} (a : A ⟶ B)
    (h : ∀ Z : C, Function.Bijective fun x : Z ⟶ A => x ≫ a) : IsIso a := by
  obtain ⟨b, hb⟩ := (h B).2 (𝟙 B)
  exact ⟨b, (h A).1 (by simp only [Category.assoc, hb, Category.id_comp, Category.comp_id]), hb⟩

variable {L W : C} [HasRightDual W] {act : L ⊗ W ⟶ W}

/-- The action of a morphism into `L` is the transpose of its composite with that of the
action. -/
theorem whiskerRight_comp_eq_symm {Z : C} (x : Z ⟶ L) :
    x ▷ W ≫ act =
      (tensorRightHomEquiv Z W (Wᘁ : C) W).symm (x ≫ tensorRightHomEquiv L W (Wᘁ : C) W act) := by
  rw [tensorRightHomEquiv_symm_naturality, Equiv.symm_apply_apply]

/-- A faithful action identifies morphisms into `L` with the families of endomorphisms of `W`. -/
theorem IsFaithfulAction.bijective (h : IsFaithfulAction act) (Z : C) :
    Function.Bijective fun x : Z ⟶ L => x ▷ W ≫ act := by
  have : IsIso (tensorRightHomEquiv L W (Wᘁ : C) W act) := h
  simp only [whiskerRight_comp_eq_symm]
  exact (Equiv.bijective _).comp
    ⟨fun x y hxy => (cancel_mono _).1 hxy,
      fun y => ⟨y ≫ inv (tensorRightHomEquiv L W (Wᘁ : C) W act), by simp⟩⟩

/-- An action that identifies morphisms into `L` with the families of endomorphisms is
faithful. -/
theorem isFaithfulAction_of_bijective
    (h : ∀ Z : C, Function.Bijective fun x : Z ⟶ L => x ▷ W ≫ act) : IsFaithfulAction act :=
  isIso_of_bijective_comp _ fun Z => by
    have := h Z
    simp only [whiskerRight_comp_eq_symm] at this
    exact (Equiv.comp_bijective _ _).1 this

variable [BraidedCategory C]

/-- **The product of two faithful actions is faithful.** -/
theorem IsFaithfulAction.tensor {L' W' : C} [HasRightDual W'] [HasRightDual (W ⊗ W')]
    {act' : L' ⊗ W' ⟶ W'} (h : IsFaithfulAction act) (h' : IsFaithfulAction act') :
    IsFaithfulAction ((α_ L L' (W ⊗ W')).hom ≫ L ◁ ((α_ L' W W').inv ≫ (β_ L' W).hom ▷ W' ≫
      (α_ W L' W').hom ≫ W ◁ act') ≫ (α_ L W W').inv ≫ act ▷ W') := by
  have : IsIso (tensorRightHomEquiv L W (Wᘁ : C) W act) := h
  have : IsIso (tensorRightHomEquiv L' W' (W'ᘁ : C) W' act') := h'
  let k : L ⊗ W' ⟶ (W ⊗ W') ⊗ (Wᘁ : C) :=
    tensorRightHomEquiv L W (Wᘁ : C) W act ▷ W' ≫ (α_ W (Wᘁ : C) W').hom ≫
      W ◁ (β_ W' (Wᘁ : C)).inv ≫ (α_ W W' (Wᘁ : C)).inv
  have hk : (tensorRightHomEquiv (L ⊗ W') W (Wᘁ : C) (W ⊗ W')).symm k =
      (α_ L W' W).hom ≫ L ◁ (β_ W' W).hom ≫ (α_ L W W').inv ≫ act ▷ W' := by
    have hb : (β_ W' (Wᘁ : C)).inv ▷ W ≫ (α_ W' (Wᘁ : C) W).hom ≫ W' ◁ ε_ W (Wᘁ : C) =
        (α_ (Wᘁ : C) W' W).hom ≫ (Wᘁ : C) ◁ (β_ W' W).hom ≫ (α_ (Wᘁ : C) W W').inv ≫
          ε_ W (Wᘁ : C) ▷ W' ≫ (λ_ W').hom ≫ (ρ_ W').inv := by
      have hn := braiding_naturality_right W' (ε_ W (Wᘁ : C))
      rw [braiding_tensor_right_hom, braiding_tensorUnit_right] at hn
      rw [← cancel_mono (ρ_ W').hom, ← cancel_epi ((β_ W' (Wᘁ : C)).hom ▷ W),
        ← cancel_epi (α_ W' (Wᘁ : C) W).inv]
      simp only [Category.assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc]
      have hn' := congrArg (fun f => f ≫ (λ_ W').hom) hn
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at hn'
      rw [hn']
      simp
    have ha : act = (tensorRightHomEquiv L W (Wᘁ : C) W).symm
        (tensorRightHomEquiv L W (Wᘁ : C) W act) := (Equiv.symm_apply_apply _ _).symm
    conv_rhs => rw [ha]
    simp only [k]
    generalize tensorRightHomEquiv L W (Wᘁ : C) W act = a
    simp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk]
    symm
    calc _ = 𝟙 _ ⊗≫ (L ◁ (β_ W' W).hom ≫ a ▷ (W ⊗ W')) ⊗≫ W ◁ (ε_ W (Wᘁ : C) ▷ W' ≫
          (λ_ W').hom ≫ (ρ_ W').inv) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ a ▷ (W' ⊗ W) ⊗≫ W ◁ ((α_ (Wᘁ : C) W' W).hom ≫ (Wᘁ : C) ◁ (β_ W' W).hom ≫
          (α_ (Wᘁ : C) W W').inv ≫ ε_ W (Wᘁ : C) ▷ W' ≫ (λ_ W').hom ≫ (ρ_ W').inv) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
      _ = _ := by rw [← hb]; monoidal
  have : IsIso k := inferInstance
  refine isFaithfulAction_of_bijective fun Z => ?_
  let e₁ : (Z ⟶ L ⊗ L') → (Z ⊗ W' ⟶ L ⊗ W') := fun x =>
    (tensorRightHomEquiv Z W' (W'ᘁ : C) (L ⊗ W')).symm
      (x ≫ L ◁ tensorRightHomEquiv L' W' (W'ᘁ : C) W' act' ≫ (α_ L W' (W'ᘁ : C)).inv)
  let e₂ : (Z ⊗ W' ⟶ L ⊗ W') → ((Z ⊗ W') ⊗ W ⟶ W ⊗ W') := fun y =>
    (tensorRightHomEquiv (Z ⊗ W') W (Wᘁ : C) (W ⊗ W')).symm (y ≫ k)
  let e₃ : ((Z ⊗ W') ⊗ W ⟶ W ⊗ W') → (Z ⊗ (W ⊗ W') ⟶ W ⊗ W') := fun y =>
    Z ◁ (β_ W' W).inv ≫ (α_ Z W' W).inv ≫ y
  have he₁ : Function.Bijective e₁ := (Equiv.bijective _).comp
    ⟨fun x y hxy => (cancel_mono _).1 hxy, fun y => ⟨y ≫ inv (L ◁ tensorRightHomEquiv L' W'
      (W'ᘁ : C) W' act' ≫ (α_ L W' (W'ᘁ : C)).inv), by simp⟩⟩
  have he₂ : Function.Bijective e₂ := (Equiv.bijective _).comp
    ⟨fun x y hxy => (cancel_mono _).1 hxy, fun y => ⟨y ≫ inv k, by simp⟩⟩
  have he₃ : Function.Bijective e₃ :=
    ⟨fun x y hxy => (cancel_epi (α_ Z W' W).inv).1 ((cancel_epi (Z ◁ (β_ W' W).inv)).1 hxy),
      fun y => ⟨(α_ Z W' W).hom ≫ Z ◁ (β_ W' W).hom ≫ y, by simp [e₃]⟩⟩
  convert he₃.comp (he₂.comp he₁) using 1
  funext x
  have h₁ : e₁ x = x ▷ W' ≫ (α_ L L' W').hom ≫ L ◁ act' := by
    have ha : act' = (tensorRightHomEquiv L' W' (W'ᘁ : C) W').symm
        (tensorRightHomEquiv L' W' (W'ᘁ : C) W' act') := (Equiv.symm_apply_apply _ _).symm
    conv_rhs => rw [ha]
    simp only [e₁]
    generalize tensorRightHomEquiv L' W' (W'ᘁ : C) W' act' = a
    simp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk]
    monoidal
  simp only [Function.comp, e₂, e₃, tensorRightHomEquiv_symm_naturality, hk]
  rw [h₁]
  have hn : act' ▷ W ≫ (β_ W' W).hom = (β_ (L' ⊗ W') W).hom ≫ W ◁ act' :=
    braiding_naturality_left _ _
  symm
  calc _ = 𝟙 _ ⊗≫ (Z ◁ (β_ W' W).inv ≫ x ▷ (W' ⊗ W)) ⊗≫ L ◁ (act' ▷ W ≫ (β_ W' W).hom) ⊗≫
        act ▷ W' := by monoidal
    _ = 𝟙 _ ⊗≫ x ▷ (W ⊗ W') ⊗≫ L ◁ L' ◁ ((β_ W' W).inv ≫ (β_ W' W).hom) ⊗≫
          L ◁ ((α_ L' W W').inv ≫ (β_ L' W).hom ▷ W' ≫ (α_ W L' W').hom ≫ W ◁ act') ⊗≫
          act ▷ W' := by
        rw [whisker_exchange, hn, braiding_tensor_left_hom]; monoidal
    _ = _ := by rw [Iso.inv_hom_id]; monoidal

end AGS
