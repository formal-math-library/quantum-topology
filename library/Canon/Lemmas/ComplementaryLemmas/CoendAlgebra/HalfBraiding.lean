/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CoendAlgebra.InvariantProduct
import Mathlib.CategoryTheory.Monoidal.Center

/-!
# The half-braiding of the coend algebra through the field goal

In a braided category whose tensor product has right adjoints in one variable, every object `V`
moves across the coend algebra `F = ∫^X X* ⊗ X` through the field goal, over the leg `X*` and under
the leg `X` of each component.  These maps are the inverses of a half-braiding on `F`, and the unit
and the product of `F` pass through it: `F` is an algebra of the Drinfeld centre.

## Main results

* `ComplementaryLemmas.CoendHalfBraiding.existsUnique_halfBraiding`: the half-braiding exists and is unique.
* `ComplementaryLemmas.CoendHalfBraiding.one_central`, `ComplementaryLemmas.CoendHalfBraiding.mul_central`: the
  unit and the product pass through it.
-/

open CategoryTheory MonoidalCategory BraidedCategory

noncomputable section

namespace ComplementaryLemmas.CoendHalfBraiding

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- The strand `V` moves from the left of `a ⊗ b` to its right, over `a` and under `b`. -/
def goal (V a b : C) : V ⊗ (a ⊗ b) ≅ (a ⊗ b) ⊗ V :=
  (α_ V a b).symm ≪≫ whiskerRightIso (β_ V a) b ≪≫ α_ a V b ≪≫ whiskerLeftIso a (β_ b V).symm ≪≫
    (α_ a b V).symm

/-- The field goal on a component of the coend. -/
theorem goal_hom (V X : C) [HasRightDual X] : (goal V (Xᘁ : C) X).hom = fieldGoal V X := by
  simp [goal, fieldGoal]

/-- The field goal is natural in the first leg. -/
theorem goal_whiskerRight (V : C) {a a' : C} (p : a ⟶ a') (b : C) :
    V ◁ (p ▷ b) ≫ (goal V a' b).hom = (goal V a b).hom ≫ (p ▷ b) ▷ V := by
  simp only [goal, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, braiding_naturality_right,
    comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left]

/-- The field goal is natural in the second leg. -/
theorem goal_whiskerLeft (V a : C) {b b' : C} (q : b ⟶ b') :
    V ◁ (a ◁ q) ≫ (goal V a b').hom = (goal V a b).hom ≫ (a ◁ q) ▷ V := by
  simp only [goal, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, braiding_inv_naturality_right,
    whiskerLeft_comp_assoc, associator_inv_naturality_middle]

/-- The strand `V` may pass two pairs one after the other, or both at once after the braid of the
coend product. -/
theorem goal_coendBraid (V a b c d : C) :
    V ◁ coendBraid a b c d ≫ (goal V (c ⊗ a) (b ⊗ d)).hom =
      (α_ V (a ⊗ b) (c ⊗ d)).inv ≫ (goal V a b).hom ▷ (c ⊗ d) ≫ (α_ (a ⊗ b) V (c ⊗ d)).hom ≫
        (a ⊗ b) ◁ (goal V c d).hom ≫ (α_ (a ⊗ b) (c ⊗ d) V).inv ≫ coendBraid a b c d ▷ V := by
  have h := braiding_naturality_left (goal V a b).hom c
  rw [braiding_tensor_left_hom (a ⊗ b) V, braiding_tensor_left_hom V (a ⊗ b)] at h
  simp only [Category.assoc] at h
  calc _ = 𝟙 _ ⊗≫ ((α_ V (a ⊗ b) c).hom ≫ V ◁ (β_ (a ⊗ b) c).hom ≫ (α_ V c (a ⊗ b)).inv ≫
        (β_ V c).hom ▷ (a ⊗ b) ≫ (α_ c V (a ⊗ b)).hom ≫ c ◁ (goal V a b).hom) ▷ d ⊗≫
          (c ⊗ a ⊗ b) ◁ (β_ d V).inv ⊗≫ 𝟙 _ := by
        simp only [coendBraid, goal, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
          whiskerLeftIso_hom, braiding_tensor_right_hom, braiding_tensor_left_inv]
        monoidal
    _ = 𝟙 _ ⊗≫ ((goal V a b).hom ▷ c ≫ (α_ (a ⊗ b) V c).hom ≫ (a ⊗ b) ◁ (β_ V c).hom ≫
        (α_ (a ⊗ b) c V).inv ≫ (β_ (a ⊗ b) c).hom ▷ V ≫ (α_ c (a ⊗ b) V).hom) ▷ d ⊗≫
          (c ⊗ a ⊗ b) ◁ (β_ d V).inv ⊗≫ 𝟙 _ := by
        rw [h]
    _ = 𝟙 _ ⊗≫ (goal V a b).hom ▷ (c ⊗ d) ⊗≫ (a ⊗ b) ◁ (β_ V c).hom ▷ d ⊗≫
        ((β_ (a ⊗ b) c).hom ▷ (V ⊗ d) ≫ (c ⊗ a ⊗ b) ◁ (β_ d V).inv) ⊗≫ 𝟙 _ := by
        monoidal
    _ = _ := by
        rw [← whisker_exchange]
        simp only [coendBraid, goal, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
          whiskerLeftIso_hom]
        monoidal

/-- The strand `V` moves past two copies of the unit object by the coherence isomorphisms. -/
theorem goal_unit (V : C) : V ◁ (λ_ (𝟙_ C)).inv ≫ (goal V (𝟙_ C) (𝟙_ C)).hom =
    (ρ_ V).hom ≫ (λ_ V).inv ≫ (λ_ (𝟙_ C)).inv ▷ V := by
  simp only [goal, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    braiding_tensorUnit_right, braiding_inv_tensorUnit_left]
  monoidal

variable [∀ X : C, (tensorLeft X).IsLeftAdjoint] (F : CoendAlgebra C)

/-- In a closed category, maps out of `V ⊗ (F ⊗ F)` are determined by their values on the products
of two components. -/
theorem whiskerLeft_tensor_hom_ext (V : C) {M : C} {f g : V ⊗ (F.X ⊗ F.X) ⟶ M}
    (h : ∀ (X Y : C) [HasRightDual X] [HasRightDual Y],
      V ◁ (F.ι X ⊗ₘ F.ι Y) ≫ f = V ◁ (F.ι X ⊗ₘ F.ι Y) ≫ g) : f = g := by
  let adj := Adjunction.ofIsLeftAdjoint (tensorLeft V)
  apply (adj.homEquiv (F.X ⊗ F.X) M).injective
  refine F.tensor_hom_ext fun Y X _ _ => ?_
  rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left]
  exact congrArg (adj.homEquiv _ M) (h X Y)

/-- The object `V` moves from the left of the coend algebra to its right through the field goal, by
an isomorphism. -/
theorem exists_passIso (V : C) : ∃ τ : V ⊗ F.X ≅ F.X ⊗ V,
    ∀ (X : C) [HasRightDual X], V ◁ F.ι X ≫ τ.hom = fieldGoal V X ≫ F.ι X ▷ V := by
  have hr : ∀ {X Y : C} [HasRightDual X] [HasRightDual Y] (f : X ⟶ Y),
      rightAdjointMate f ▷ X ▷ V ≫ (goal V (Xᘁ : C) X).inv =
        (goal V (Yᘁ : C) X).inv ≫ V ◁ rightAdjointMate f ▷ X := fun {X _ _ _} f => by
    rw [Iso.comp_inv_eq, Category.assoc, goal_whiskerRight, Iso.inv_hom_id_assoc]
  have hl : ∀ {X Y : C} [HasRightDual Y] (f : X ⟶ Y),
      ((Yᘁ : C) ◁ f) ▷ V ≫ (goal V (Yᘁ : C) Y).inv =
        (goal V (Yᘁ : C) X).inv ≫ V ◁ (Yᘁ : C) ◁ f := fun f => by
    rw [Iso.comp_inv_eq, Category.assoc, goal_whiskerLeft, Iso.inv_hom_id_assoc]
  obtain ⟨τ, hτ⟩ := F.exists_desc_whiskerLeft V (fun X _ => (goal V (Xᘁ : C) X).hom ≫ F.ι X ▷ V)
    fun X Y _ _ f => by
      rw [reassoc_of% goal_whiskerRight V, reassoc_of% goal_whiskerLeft V, ← comp_whiskerRight,
        ← comp_whiskerRight, F.dinatural]
  obtain ⟨σ, hσ⟩ := F.exists_desc_whiskerRight V (fun X _ => (goal V (Xᘁ : C) X).inv ≫ V ◁ F.ι X)
    fun X Y _ _ f => by
      rw [reassoc_of% hr f, reassoc_of% hl f, ← whiskerLeft_comp, ← whiskerLeft_comp, F.dinatural]
  refine ⟨⟨τ, σ, F.whiskerLeft_hom_ext V fun X _ => ?_, F.whiskerRight_hom_ext V fun X _ => ?_⟩,
    fun X _ => (hτ X).trans (by rw [goal_hom])⟩
  · rw [reassoc_of% hτ X, hσ, Iso.hom_inv_id_assoc, Category.comp_id]
  · rw [reassoc_of% hσ X, hτ, Iso.inv_hom_id_assoc, Category.comp_id]

/-- **The half-braiding of the coend algebra through the field goal** exists and is unique: the
inverse of its component at `V` carries `V` over the leg `X*` and under the leg `X` of every
component. -/
theorem existsUnique_halfBraiding : ∃! b : HalfBraiding F.X, ∀ (V X : C) [HasRightDual X],
    V ◁ F.ι X ≫ (b.β V).inv = fieldGoal V X ≫ F.ι X ▷ V := by
  choose τ hτ using exists_passIso F
  refine ⟨⟨fun V => (τ V).symm, fun U V => ?_, fun {U V} f => ?_⟩, fun V X _ => hτ V X,
    fun b hb => ?_⟩
  · have h : (τ (U ⊗ V)).hom = (α_ U V F.X).hom ≫ U ◁ (τ V).hom ≫ (α_ U F.X V).inv ≫
        (τ U).hom ▷ V ≫ (α_ F.X U V).hom := by
      refine F.whiskerLeft_hom_ext _ fun X _ => ?_
      rw [hτ, fieldGoal_tensor, associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, hτ,
        whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
        hτ, comp_whiskerRight_assoc]
      simp only [Category.assoc, associator_naturality_left]
    rw [← cancel_epi (τ (U ⊗ V)).hom, Iso.symm_hom, Iso.hom_inv_id, h]
    simp
  · rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    refine F.whiskerLeft_hom_ext U fun X _ => ?_
    rw [reassoc_of% hτ, ← whisker_exchange, reassoc_of% whisker_exchange f, hτ,
      reassoc_of% fieldGoal_natural f]
  · obtain ⟨β, hm, hn⟩ := b
    obtain rfl : β = fun V => (τ V).symm := funext fun V => by
      rw [← Iso.symm_eq_iff]
      exact Iso.ext (F.whiskerLeft_hom_ext V fun X _ => (hb V X).trans (hτ V X).symm)
    rfl

section

variable {F} {b : HalfBraiding F.X}
  (hb : ∀ (V X : C) [HasRightDual X], V ◁ F.ι X ≫ (b.β V).inv = fieldGoal V X ≫ F.ι X ▷ V) (V : C)

include hb

omit [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- The unit of the coend algebra passes through the half-braiding. -/
theorem one_central : F.one ▷ V ≫ (b.β V).hom = (λ_ V).hom ≫ (ρ_ V).inv ≫ V ◁ F.one := by
  have h : V ◁ F.one ≫ (b.β V).inv = (ρ_ V).hom ≫ (λ_ V).inv ≫ F.one ▷ V := by
    let l : 𝟙_ C ⊗ 𝟙_ C ⟶ F.X := F.ι (𝟙_ C)
    have h0 : V ◁ l ≫ (b.β V).inv = (goal V (𝟙_ C) (𝟙_ C)).hom ≫ l ▷ V :=
      (hb V (𝟙_ C)).trans (congrArg (· ≫ l ▷ V) (goal_hom V (𝟙_ C)).symm)
    rw [show F.one = (λ_ (𝟙_ C)).inv ≫ l from F.one_eq, whiskerLeft_comp_assoc, h0,
      reassoc_of% goal_unit V, comp_whiskerRight]
  rw [← Iso.eq_comp_inv, Category.assoc, Category.assoc, h]
  simp

/-- The product of the coend algebra passes through the half-braiding. -/
theorem mul_central : F.mul ▷ V ≫ (b.β V).hom =
    (α_ F.X F.X V).hom ≫ F.X ◁ (b.β V).hom ≫ (α_ F.X V F.X).inv ≫ (b.β V).hom ▷ F.X ≫
      (α_ V F.X F.X).hom ≫ V ◁ F.mul := by
  have h : V ◁ F.mul ≫ (b.β V).inv = (α_ V F.X F.X).inv ≫ (b.β V).inv ▷ F.X ≫
      (α_ F.X V F.X).hom ≫ F.X ◁ (b.β V).inv ≫ (α_ F.X F.X V).inv ≫ F.mul ▷ V := by
    refine whiskerLeft_tensor_hom_ext F V fun X Y _ _ => ?_
    let l : ((Yᘁ : C) ⊗ (Xᘁ : C)) ⊗ (X ⊗ Y) ⟶ F.X :=
      @CoendAlgebra.ι C _ _ _ F (X ⊗ Y) hasRightDualTensor
    have hl : V ◁ l ≫ (b.β V).inv = (goal V ((Yᘁ : C) ⊗ (Xᘁ : C)) (X ⊗ Y)).hom ≫ l ▷ V :=
      (@hb V (X ⊗ Y) hasRightDualTensor).trans
        (congrArg (· ≫ l ▷ V) (@goal_hom C _ _ _ V (X ⊗ Y) hasRightDualTensor).symm)
    have hm : (F.ι X ⊗ₘ F.ι Y) ≫ F.mul = coendBraid (Xᘁ : C) X (Yᘁ : C) Y ≫ l := F.mul_ι X Y
    rw [← whiskerLeft_comp_assoc, hm, whiskerLeft_comp_assoc, hl, reassoc_of% goal_coendBraid V,
      ← comp_whiskerRight, ← hm, goal_hom, goal_hom]
    calc _ = (α_ V _ _).inv ≫ (fieldGoal V X ≫ F.ι X ▷ V) ▷ ((Yᘁ : C) ⊗ Y) ≫ (α_ F.X V _).hom ≫
          F.X ◁ (fieldGoal V Y ≫ F.ι Y ▷ V) ≫ (α_ F.X F.X V).inv ≫ F.mul ▷ V := by
          rw [tensorHom_def]
          simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
          rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
            ← associator_inv_naturality_left_assoc, associator_inv_naturality_middle_assoc]
      _ = _ := by
          rw [← hb V X, ← hb V Y, tensorHom_def]
          simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
          rw [← associator_inv_naturality_middle_assoc, associator_inv_naturality_right_assoc,
            whisker_exchange_assoc, associator_naturality_right_assoc]
  rw [← Iso.eq_comp_inv]
  simp only [Category.assoc, h]
  simp

end

end ComplementaryLemmas.CoendHalfBraiding

end
