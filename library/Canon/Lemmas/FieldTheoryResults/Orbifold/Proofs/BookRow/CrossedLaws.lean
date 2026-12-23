/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.CrossedTurns

/-!
# An action passes a crossed flip

When a coupon sends the action of one sheet at its second input to a sheet at its second output,
the coupon turned about a crossing sends the action at its first line round the coupon to its
first line after it, and the saddle does the same at its second line, on the other side.  Both
times the acting object is twisted once.

## Main results

* `FieldTheoryResults.Orbifold.pairing_twist`: a twist on either side of a pairing.
* `FieldTheoryResults.Orbifold.crossTurnBack_right_dual`, `crossTurnBack_cross`, `saddleTurnBack_cross`: the
  laws of the crossed turns.
-/

open CategoryTheory MonoidalCategory BraidedCategory DefectTQFT

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)

include hθ in
/-- **A twist on either side of a pairing.** -/
theorem pairing_twist {X Y : C} (K : X ⊗ Y ⟶ 𝟙_ C) :
    θ.hom.app X ▷ Y ≫ K = X ◁ θ.hom.app Y ≫ K := by
  let f : X ⟶ (Yᘁ : C) :=
    (ρ_ X).inv ≫ X ◁ η_ Y (Yᘁ : C) ≫ (α_ X Y (Yᘁ : C)).inv ≫ K ▷ (Yᘁ : C) ≫ (λ_ (Yᘁ : C)).hom
  have hK : K = f ▷ Y ≫ ε_ Y (Yᘁ : C) := by
    symm
    calc
      _ = 𝟙 _ ⊗≫ X ◁ η_ Y (Yᘁ : C) ▷ Y ⊗≫ (K ▷ ((Yᘁ : C) ⊗ Y) ≫ 𝟙_ C ◁ ε_ Y (Yᘁ : C)) ⊗≫ 𝟙 _ := by
        simp only [f]; monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (η_ Y (Yᘁ : C) ▷ Y ≫ (α_ Y (Yᘁ : C) Y).hom ≫ Y ◁ ε_ Y (Yᘁ : C)) ⊗≫ K ⊗≫
          𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by rw [ExactPairing.evaluation_coevaluation]; monoidal
  have h : θ.hom.app X ≫ f = f ≫ θ.hom.app (Yᘁ : C) := (θ.hom.naturality f).symm
  dsimp only [Functor.id_obj] at h ⊢
  rw [hK, ← comp_whiskerRight_assoc, h, comp_whiskerRight_assoc, whisker_exchange_assoc]
  refine congrArg (f ▷ Y ≫ ·) ?_
  have h2 : (θ.hom.app Y)ᘁ = θ.hom.app (Yᘁ : C) := hθ.2 Y
  rw [← h2]
  exact rightAdjointMate_comp_evaluation _

include hθ in
/-- The evaluation pairs a dual right action with the action after a twisted crossing back. -/
theorem dualActRight_evaluation_behind {A X : C} (r : X ⊗ A ⟶ X) :
    dualActRight θ r ▷ X ≫ ε_ X (Xᘁ : C) =
      (α_ A (Xᘁ : C) X).hom ≫ θ.inv.app A ▷ ((Xᘁ : C) ⊗ X) ≫
        (β_ ((Xᘁ : C) ⊗ X) A).inv ≫ (α_ (Xᘁ : C) X A).hom ≫
          (Xᘁ : C) ◁ r ≫ ε_ X (Xᘁ : C) := by
  rw [dualActRight_evaluation hθ]
  refine congrArg ((α_ A (Xᘁ : C) X).hom ≫ ·) ?_
  let P := (Xᘁ : C) ⊗ X
  let K : P ⊗ A ⟶ 𝟙_ C := (α_ (Xᘁ : C) X A).hom ≫ (Xᘁ : C) ◁ r ≫ ε_ X (Xᘁ : C)
  show θ.hom.app A ▷ P ≫ (β_ A P).hom ≫ K = θ.inv.app A ▷ P ≫ (β_ P A).inv ≫ K
  have full : θ.hom.app (P ⊗ A) ≫ K = K := by
    have h := θ.hom.naturality K
    have h1 : θ.hom.app (𝟙_ C) = 𝟙 _ := hθ.1.app_tensorUnit
    simp only [Functor.id_map] at h
    rw [← h, h1, Category.comp_id]
  rw [hθ.1 P A] at full
  simp only [MonoidalCategory.tensorHom_def, Category.assoc] at full
  dsimp only [Functor.id_obj] at full
  rw [pairing_twist hθ] at full
  conv_rhs => rw [← full]
  simp only [Iso.inv_hom_id_assoc]
  rw [← braiding_naturality_left_assoc, ← braiding_naturality_left_assoc, ← comp_whiskerRight_assoc,
    θ.inv_hom_id_app]
  simp

variable {T : C}

/-- A coupon turned twice about a crossing, with the twist in front. -/
theorem crossTurnBack_eq (t : T ⊗ T ⟶ T ⊗ T) :
    crossTurnBack θ T t = θ.hom.app T ▷ (Tᘁ : C) ≫ (β_ T (Tᘁ : C)).hom ≫
      transpose T (Tᘁ : C) ((β_ T T).hom ≫ t) := by
  obtain ⟨th, hth⟩ : ∃ f : T ⟶ T, f = θ.hom.app T := ⟨_, rfl⟩
  rw [crossTurnBack_eq_transpose]
  dsimp only [Functor.id_obj]
  erw [← hth]
  rw [← braiding_naturality_left_assoc th, transpose_whiskerRight, ← braiding_naturality_left_assoc]

include hθ in
/-- The saddle, with the twist of the dual in front. -/
theorem saddleTurnBack_eq (t : T ⊗ T ⟶ T ⊗ T) :
    saddleTurnBack θ T t = T ◁ θ.hom.app (Tᘁ : C) ≫ (β_ T (Tᘁ : C)).hom ≫
      transpose T (Tᘁ : C) (t ≫ (β_ T T).hom) := by
  obtain ⟨th, hth⟩ : ∃ f : T ⟶ T, f = θ.hom.app T := ⟨_, rfl⟩
  obtain ⟨td, htd⟩ : ∃ f : (Tᘁ : C) ⟶ (Tᘁ : C), f = θ.hom.app (Tᘁ : C) := ⟨_, rfl⟩
  have key : ∀ f : T ⊗ T ⟶ T ⊗ T, transpose T (Tᘁ : C) (f ≫ th ▷ T) =
      td ▷ T ≫ transpose T (Tᘁ : C) f := by
    intro f
    refine transpose_hom_ext (X := T) ?_
    have e : td ▷ T ≫ ε_ T (Tᘁ : C) = (Tᘁ : C) ◁ th ≫ ε_ T (Tᘁ : C) := by
      have := pairing_twist hθ (ε_ T (Tᘁ : C))
      rw [hth, htd]; exact this
    rw [comp_whiskerRight, Category.assoc, transpose_evaluation, transpose_evaluation]
    calc
      _ = 𝟙 _ ⊗≫ (Tᘁ : C) ◁ f ⊗≫ ((Tᘁ : C) ◁ th ≫ ε_ T (Tᘁ : C)) ▷ T ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ ((Tᘁ : C) ◁ f ≫ td ▷ (T ⊗ T)) ⊗≫ ε_ T (Tᘁ : C) ▷ T ⊗≫ 𝟙 _ := by
        rw [← e]; monoidal
      _ = _ := by rw [whisker_exchange]; monoidal
  rw [saddleTurnBack_eq_crossedCap, crossedCap_eq_transpose]
  dsimp only [Functor.id_obj]
  erw [← hth, ← htd]
  rw [braiding_naturality_right, ← Category.assoc t, key, ← braiding_naturality_right_assoc]

variable {A : C} {r₀ r₁ : T ⊗ A ⟶ T} {l : A ⊗ T ⟶ T} {t : T ⊗ T ⟶ T ⊗ T}

/-- A right action beside a transpose passes its turned output. -/
theorem transpose_cross_right
    (ht : actSecondRight r₀ T ≫ t = t ▷ A ≫ actSecondRight r₁ T) :
    (Tᘁ : C) ◁ r₀ ≫ transpose T (Tᘁ : C) ((β_ T T).hom ≫ t) = (α_ (Tᘁ : C) T A).inv ≫
      transpose T (Tᘁ : C) ((β_ T T).hom ≫ t) ▷ A ≫ actFirstRight true r₁ (Tᘁ : C) := by
  refine transpose_hom_ext (X := T) ?_
  let u := transpose T (Tᘁ : C) ((β_ T T).hom ≫ t)
  have e := transpose_evaluation (X := T) (S := (Tᘁ : C)) ((β_ T T).hom ≫ t)
  have hu : (u ▷ T ≫ (α_ T (Tᘁ : C) T).hom ≫ T ◁ ε_ T (Tᘁ : C) ≫ (ρ_ T).hom) =
      (α_ (Tᘁ : C) T T).hom ≫ (Tᘁ : C) ◁ ((β_ T T).hom ≫ t) ≫ (α_ (Tᘁ : C) T T).inv ≫
        ε_ T (Tᘁ : C) ▷ T ≫ (λ_ T).hom := by
    rw [reassoc_of% e]; simp
  have ht' : t ▷ A ≫ (α_ T T A).hom ≫ T ◁ r₁ = (α_ T T A).hom ≫ T ◁ r₀ ≫ t := by
    simpa [actSecondRight] using ht.symm
  have hA : (β_ A (Tᘁ : C)).inv ▷ T ≫ (α_ A (Tᘁ : C) T).hom ≫ A ◁ ε_ T (Tᘁ : C) =
      (α_ (Tᘁ : C) A T).hom ≫ (Tᘁ : C) ◁ (β_ A T).hom ≫ (α_ (Tᘁ : C) T A).inv ≫
        ε_ T (Tᘁ : C) ▷ A ≫ (λ_ A).hom ≫ (ρ_ A).inv := by
    have n := braiding_naturality_right A (ε_ T (Tᘁ : C))
    rw [braiding_tensorUnit_right, BraidedCategory.braiding_tensor_right_hom] at n
    rw [← cancel_epi ((α_ A (Tᘁ : C) T).inv ≫ (β_ A (Tᘁ : C)).hom ▷ T)]
    have n' := congrArg (fun x => x ≫ (λ_ A).hom ≫ (ρ_ A).inv) n
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] at n' ⊢
    rw [← n', ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp,
      Iso.inv_hom_id_assoc]
  rw [← cancel_mono (ρ_ T).hom]
  simp only [Category.assoc, comp_whiskerRight, u] at hu ⊢
  rw [hu]
  symm
  calc
    _ = 𝟙 _ ⊗≫ u ▷ A ▷ T ⊗≫ T ◁ ((β_ A (Tᘁ : C)).inv ▷ T ≫ (α_ A (Tᘁ : C) T).hom ≫
        A ◁ ε_ T (Tᘁ : C)) ⊗≫ r₁ ⊗≫ 𝟙 _ := by
      have x : r₁ ▷ ((Tᘁ : C) ⊗ T) ≫ T ◁ ε_ T (Tᘁ : C) =
          (T ⊗ A) ◁ ε_ T (Tᘁ : C) ≫ r₁ ▷ 𝟙_ C := (whisker_exchange _ _).symm
      calc
        _ = 𝟙 _ ⊗≫ u ▷ A ▷ T ⊗≫ T ◁ (β_ A (Tᘁ : C)).inv ▷ T ⊗≫
            (r₁ ▷ ((Tᘁ : C) ⊗ T) ≫ T ◁ ε_ T (Tᘁ : C)) ⊗≫ 𝟙 _ := by
          simp only [actFirstRight, crossLeftwards, Iso.symm_hom, u]
          monoidal
        _ = _ := by rw [x]; monoidal
    _ = 𝟙 _ ⊗≫ (u ▷ (A ⊗ T) ≫ (T ⊗ (Tᘁ : C)) ◁ (β_ A T).hom) ⊗≫
        T ◁ ε_ T (Tᘁ : C) ▷ A ⊗≫ r₁ ⊗≫ 𝟙 _ := by
      rw [hA]; monoidal
    _ = 𝟙 _ ⊗≫ ((Tᘁ : C) ⊗ T) ◁ (β_ A T).hom ⊗≫
        (u ▷ T ≫ (α_ T (Tᘁ : C) T).hom ≫ T ◁ ε_ T (Tᘁ : C) ≫ (ρ_ T).hom) ▷ A ⊗≫ r₁ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ ((Tᘁ : C) ⊗ T) ◁ (β_ A T).hom ⊗≫ (Tᘁ : C) ◁ ((β_ T T).hom ▷ A) ⊗≫
        (Tᘁ : C) ◁ t ▷ A ⊗≫ (ε_ T (Tᘁ : C) ▷ (T ⊗ A) ≫ 𝟙_ C ◁ r₁) ⊗≫ 𝟙 _ := by
      rw [show u ▷ T ≫ (α_ T (Tᘁ : C) T).hom ≫ T ◁ ε_ T (Tᘁ : C) ≫ (ρ_ T).hom = _ from hu]
      monoidal
    _ = 𝟙 _ ⊗≫ ((Tᘁ : C) ⊗ T) ◁ (β_ A T).hom ⊗≫ (Tᘁ : C) ◁ ((β_ T T).hom ▷ A) ⊗≫
        (Tᘁ : C) ◁ (t ▷ A ≫ (α_ T T A).hom ≫ T ◁ r₁) ⊗≫ ε_ T (Tᘁ : C) ▷ T ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (Tᘁ : C) ◁ ((β_ (T ⊗ A) T).hom ≫ T ◁ r₀) ⊗≫ (Tᘁ : C) ◁ t ⊗≫
        ε_ T (Tᘁ : C) ▷ T ⊗≫ 𝟙 _ := by
      rw [ht', BraidedCategory.braiding_tensor_left_hom]; monoidal
    _ = _ := by rw [← braiding_naturality_left]; monoidal

/-- A dual action passes a transpose. -/
theorem transpose_cross_dual (ht : actFirstLeft l T ≫ t = A ◁ t ≫ actFirstLeft l T) :
    dualActLeft l ▷ T ≫ transpose T (Tᘁ : C) ((β_ T T).hom ≫ t) =
      (α_ (Tᘁ : C) A T).hom ≫ (Tᘁ : C) ◁ (β_ T A).inv ≫ (α_ (Tᘁ : C) T A).inv ≫
        transpose T (Tᘁ : C) ((β_ T T).hom ≫ t) ▷ A ≫ actSecondRight (dualActLeft l) T := by
  refine transpose_hom_ext (X := T) ?_
  have e := transpose_evaluation (X := T) (S := (Tᘁ : C)) ((β_ T T).hom ≫ t)
  have dl : dualActLeft l ▷ T ≫ ε_ T (Tᘁ : C) =
      (α_ (Tᘁ : C) A T).hom ≫ (Tᘁ : C) ◁ l ≫ ε_ T (Tᘁ : C) := dualActLeft_evaluation l
  let u := transpose T (Tᘁ : C) ((β_ T T).hom ≫ t)
  have ht' : A ◁ t ≫ (α_ A T T).inv ≫ l ▷ T = (α_ A T T).inv ≫ l ▷ T ≫ t := by
    simpa [actFirstLeft] using ht.symm
  have hb : A ◁ (β_ T T).hom ≫ (α_ A T T).inv ≫ l ▷ T =
      (α_ A T T).inv ≫ (β_ T A).inv ▷ T ≫ (α_ T A T).hom ≫ T ◁ l ≫ (β_ T T).hom := by
    rw [braiding_naturality_right, BraidedCategory.braiding_tensor_right_hom]
    simp
  calc
    _ = 𝟙 _ ⊗≫ dualActLeft l ▷ (T ⊗ T) ⊗≫
        (transpose T (Tᘁ : C) ((β_ T T).hom ≫ t) ▷ T ≫ (α_ T (Tᘁ : C) T).hom ≫
          T ◁ ε_ T (Tᘁ : C)) := by monoidal
    _ = 𝟙 _ ⊗≫ (dualActLeft l ▷ (T ⊗ T) ≫ (Tᘁ : C) ◁ ((β_ T T).hom ≫ t)) ⊗≫
        ε_ T (Tᘁ : C) ▷ T ⊗≫ 𝟙 _ := by
      rw [e]; monoidal
    _ = 𝟙 _ ⊗≫ ((Tᘁ : C) ⊗ A) ◁ ((β_ T T).hom ≫ t) ⊗≫
        (dualActLeft l ▷ T ≫ ε_ T (Tᘁ : C)) ▷ T ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (Tᘁ : C) ◁ A ◁ (β_ T T).hom ⊗≫
        (Tᘁ : C) ◁ (A ◁ t ≫ (α_ A T T).inv ≫ l ▷ T) ⊗≫ ε_ T (Tᘁ : C) ▷ T ⊗≫ 𝟙 _ := by
      rw [dl]; monoidal
    _ = 𝟙 _ ⊗≫ (Tᘁ : C) ◁ (A ◁ (β_ T T).hom ≫ (α_ A T T).inv ≫ l ▷ T) ⊗≫
        (Tᘁ : C) ◁ t ⊗≫ ε_ T (Tᘁ : C) ▷ T ⊗≫ 𝟙 _ := by
      rw [ht']; monoidal
    _ = 𝟙 _ ⊗≫ (Tᘁ : C) ◁ (β_ T A).inv ▷ T ⊗≫ ((Tᘁ : C) ⊗ T) ◁ l ⊗≫
        ((α_ (Tᘁ : C) T T).hom ≫ (Tᘁ : C) ◁ ((β_ T T).hom ≫ t) ≫ (α_ (Tᘁ : C) T T).inv ≫
          ε_ T (Tᘁ : C) ▷ T ≫ (λ_ T).hom ≫ (ρ_ T).inv) := by
      rw [hb]; monoidal
    _ = 𝟙 _ ⊗≫ (Tᘁ : C) ◁ (β_ T A).inv ▷ T ⊗≫ (((Tᘁ : C) ⊗ T) ◁ l ≫ u ▷ T) ⊗≫
        T ◁ ε_ T (Tᘁ : C) := by
      rw [← e]; simp only [u]; monoidal
    _ = 𝟙 _ ⊗≫ (Tᘁ : C) ◁ (β_ T A).inv ▷ T ⊗≫ u ▷ A ▷ T ⊗≫
        T ◁ ((α_ (Tᘁ : C) A T).hom ≫ (Tᘁ : C) ◁ l ≫ ε_ T (Tᘁ : C)) := by
      rw [whisker_exchange]; monoidal
    _ = _ := by
      rw [← dl]; simp only [u, actSecondRight]; monoidal

include hθ in
/-- A dual left action passes the first output of a transpose. -/
theorem transpose_cross_left
    (ht : actSecondRight r₀ T ≫ t = t ▷ A ≫ actSecondRight r₁ T) :
    dualActRight θ r₁ ▷ T ≫ transpose T (Tᘁ : C) (t ≫ (β_ T T).hom) =
      (α_ A (Tᘁ : C) T).hom ≫ A ◁ transpose T (Tᘁ : C) (t ≫ (β_ T T).hom) ≫
        (α_ A T (Tᘁ : C)).inv ≫ (β_ T A).inv ▷ (Tᘁ : C) ≫ (α_ T A (Tᘁ : C)).hom ≫
          T ◁ dualActRight θ r₀ := by
  refine transpose_hom_ext (X := T) ?_
  have e := transpose_evaluation (X := T) (S := (Tᘁ : C)) (t ≫ (β_ T T).hom)
  let w := transpose T (Tᘁ : C) (t ≫ (β_ T T).hom)
  let P := (Tᘁ : C) ⊗ T
  let a : A ⟶ A := θ.inv.app A
  have hd : ∀ r : T ⊗ A ⟶ T, dualActRight θ r ▷ T ≫ ε_ T (Tᘁ : C) =
      (α_ A (Tᘁ : C) T).hom ≫ (β_ P A).inv ≫ (α_ (Tᘁ : C) T A).hom ≫
        (Tᘁ : C) ◁ (T ◁ a ≫ r) ≫ ε_ T (Tᘁ : C) := by
    intro r
    rw [dualActRight_evaluation_behind hθ]
    refine congrArg ((α_ A (Tᘁ : C) T).hom ≫ ·) ?_
    have n : a ▷ P ≫ (β_ P A).inv = (β_ P A).inv ≫ P ◁ a := braiding_inv_naturality_left _ _
    simp only [a, Functor.id_obj, P, MonoidalCategory.whiskerLeft_comp, Category.assoc] at n ⊢
    rw [reassoc_of% n]
    simp
  have ht' : t ▷ A ≫ (α_ T T A).hom ≫ T ◁ (T ◁ a ≫ r₁) =
      (α_ T T A).hom ≫ T ◁ (T ◁ a ≫ r₀) ≫ t := by
    have h : t ▷ A ≫ (α_ T T A).hom ≫ T ◁ r₁ = (α_ T T A).hom ≫ T ◁ r₀ ≫ t := by
      simpa [actSecondRight] using ht.symm
    calc
      _ = ((T ⊗ T) ◁ a) ≫ (t ▷ A ≫ (α_ T T A).hom ≫ T ◁ r₁) := by
        rw [whisker_exchange_assoc]; monoidal
      _ = _ := by rw [h]; monoidal
  let r₀' := T ◁ a ≫ r₀
  let r₁' := T ◁ a ≫ r₁
  let S : P ⊗ T ⟶ P ⊗ T :=
    (α_ (Tᘁ : C) T T).hom ≫ (Tᘁ : C) ◁ (t ≫ (β_ T T).hom) ≫ (α_ (Tᘁ : C) T T).inv
  have hs : S ▷ A ≫ (α_ P T A).hom ≫ P ◁ (β_ T A).hom ≫ (α_ P A T).inv ≫
      ((α_ (Tᘁ : C) T A).hom ≫ (Tᘁ : C) ◁ r₁') ▷ T =
      (α_ P T A).hom ≫ P ◁ r₀' ≫ S := by
    calc
      _ = 𝟙 _ ⊗≫ (Tᘁ : C) ◁ (t ▷ A ⊗≫ ((β_ T T).hom ▷ A ≫ (α_ T T A).hom ≫
          T ◁ (β_ T A).hom ≫ (α_ T A T).inv) ≫ r₁' ▷ T) ⊗≫ 𝟙 _ := by
        simp only [S, P, r₁']; monoidal
      _ = 𝟙 _ ⊗≫ (Tᘁ : C) ◁ (t ▷ A ≫ (α_ T T A).hom ≫
          ((β_ T (T ⊗ A)).hom ≫ r₁' ▷ T)) ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_tensor_right_hom]; monoidal
      _ = 𝟙 _ ⊗≫ (Tᘁ : C) ◁ ((t ▷ A ≫ (α_ T T A).hom ≫ T ◁ r₁') ≫ (β_ T T).hom) ⊗≫ 𝟙 _ := by
        rw [← braiding_naturality_right]; monoidal
      _ = _ := by rw [ht']; simp only [S, P, r₀']; monoidal
  have hi : (β_ P A).inv ▷ T = (α_ A P T).hom ≫ (β_ (P ⊗ T) A).inv ≫ (α_ P T A).hom ≫
      P ◁ (β_ T A).hom ≫ (α_ P A T).inv := by
    rw [BraidedCategory.braiding_tensor_left_inv P T A]; simp
  have hT : ∀ X : C, (β_ (T ⊗ X) A).inv = (α_ A T X).inv ≫ (β_ T A).inv ▷ X ≫ (α_ T A X).hom ≫
      T ◁ (β_ X A).inv ≫ (α_ T X A).inv := fun X => by
    rw [BraidedCategory.braiding_tensor_left_inv]
  let Wt : P ⊗ T ⟶ T ⊗ P := w ▷ T ≫ (α_ T (Tᘁ : C) T).hom
  have hW : Wt ≫ T ◁ ε_ T (Tᘁ : C) = S ≫ ε_ T (Tᘁ : C) ▷ T ≫ (λ_ T).hom ≫ (ρ_ T).inv := by
    simp only [Wt, Category.assoc, w, e, S]
  calc
    _ = 𝟙 _ ⊗≫ dualActRight θ r₁ ▷ (T ⊗ T) ⊗≫
        (w ▷ T ≫ (α_ T (Tᘁ : C) T).hom ≫ T ◁ ε_ T (Tᘁ : C)) := by
      simp only [w]; monoidal
    _ = 𝟙 _ ⊗≫ (dualActRight θ r₁ ▷ (T ⊗ T) ≫ (Tᘁ : C) ◁ (t ≫ (β_ T T).hom)) ⊗≫
        ε_ T (Tᘁ : C) ▷ T ⊗≫ 𝟙 _ := by
      rw [e]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ S ⊗≫ (dualActRight θ r₁ ▷ T ≫ ε_ T (Tᘁ : C)) ▷ T ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; simp only [S, P]; monoidal
    _ = 𝟙 _ ⊗≫ (A ◁ S ≫ (α_ A P T).inv ≫ (β_ P A).inv ▷ T) ⊗≫
        ((α_ (Tᘁ : C) T A).hom ≫ (Tᘁ : C) ◁ r₁') ▷ T ⊗≫ ε_ T (Tᘁ : C) ▷ T ⊗≫ 𝟙 _ := by
      rw [hd]; simp only [r₁', P]; monoidal
    _ = 𝟙 _ ⊗≫ (A ◁ S ≫ (β_ (P ⊗ T) A).inv) ⊗≫ (P ◁ (β_ T A).hom ≫ (α_ P A T).inv ≫
        ((α_ (Tᘁ : C) T A).hom ≫ (Tᘁ : C) ◁ r₁') ▷ T) ⊗≫ ε_ T (Tᘁ : C) ▷ T ⊗≫ 𝟙 _ := by
      rw [hi]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ (P ⊗ T) A).inv ⊗≫ (S ▷ A ≫ (α_ P T A).hom ≫ P ◁ (β_ T A).hom ≫
        (α_ P A T).inv ≫ ((α_ (Tᘁ : C) T A).hom ≫ (Tᘁ : C) ◁ r₁') ▷ T) ⊗≫
          ε_ T (Tᘁ : C) ▷ T ⊗≫ 𝟙 _ := by
      rw [braiding_inv_naturality_right]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ (P ⊗ T) A).inv ⊗≫ P ◁ r₀' ⊗≫
        (S ≫ ε_ T (Tᘁ : C) ▷ T ≫ (λ_ T).hom ≫ (ρ_ T).inv) ⊗≫ 𝟙 _ := by
      rw [hs]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ (P ⊗ T) A).inv ⊗≫ (((Tᘁ : C) ⊗ T) ◁ r₀' ≫ w ▷ T) ⊗≫
        T ◁ ε_ T (Tᘁ : C) ⊗≫ 𝟙 _ := by
      rw [← hW]; simp only [Wt, P]; monoidal
    _ = 𝟙 _ ⊗≫ ((β_ (P ⊗ T) A).inv ≫ Wt ▷ A) ⊗≫
        T ◁ (Tᘁ : C) ◁ r₀' ⊗≫ T ◁ ε_ T (Tᘁ : C) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; simp only [Wt, P]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ Wt ⊗≫ (β_ T A).inv ▷ P ⊗≫
        T ◁ ((α_ A (Tᘁ : C) T).hom ≫ (β_ P A).inv ≫ (α_ (Tᘁ : C) T A).hom ≫
          (Tᘁ : C) ◁ r₀' ≫ ε_ T (Tᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [← braiding_inv_naturality_right, hT]; simp only [P]; monoidal
    _ = _ := by
      rw [← hd]; simp only [Wt, w, P]; monoidal

/-- **The dual action at the last line stays at the last line of the crossed turn.** -/
theorem crossTurnBack_right_dual (ht : actFirstLeft l T ≫ t = A ◁ t ≫ actFirstLeft l T) :
    actSecondRight (dualActLeft l) T ≫ crossTurnBack θ T t =
      crossTurnBack θ T t ▷ A ≫ actSecondRight (dualActLeft l) T := by
  rw [crossTurnBack_eq]
  obtain ⟨th, hth⟩ : ∃ f : T ⟶ T, f = θ.hom.app T := ⟨_, rfl⟩
  dsimp only [Functor.id_obj]
  erw [← hth]
  calc
    _ = 𝟙 _ ⊗≫ (T ◁ dualActLeft l ≫ th ▷ (Tᘁ : C)) ⊗≫ (β_ T (Tᘁ : C)).hom ≫
        transpose T (Tᘁ : C) ((β_ T T).hom ≫ t) := by
      simp only [actSecondRight]; monoidal
    _ = 𝟙 _ ⊗≫ th ▷ ((Tᘁ : C) ⊗ A) ⊗≫ ((β_ T ((Tᘁ : C) ⊗ A)).hom ≫ dualActLeft l ▷ T) ≫
        transpose T (Tᘁ : C) ((β_ T T).hom ≫ t) := by
      rw [← braiding_naturality_right, whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ th ▷ ((Tᘁ : C) ⊗ A) ⊗≫ (β_ T (Tᘁ : C)).hom ▷ A ⊗≫
        (Tᘁ : C) ◁ ((β_ T A).hom ≫ (β_ T A).inv) ⊗≫
          transpose T (Tᘁ : C) ((β_ T T).hom ≫ t) ▷ A ≫ actSecondRight (dualActLeft l) T := by
      rw [Category.assoc, transpose_cross_dual ht, BraidedCategory.braiding_tensor_right_hom]
      monoidal
    _ = _ := by rw [Iso.hom_inv_id]; simp only [actSecondRight]; monoidal

include hθ in
/-- **The action at the first line of the crossed turn goes round it**, twisted. -/
theorem crossTurnBack_cross (ht : actSecondRight r₀ T ≫ t = t ▷ A ≫ actSecondRight r₁ T) :
    let n : T ⊗ (Tᘁ : C) ⟶ T ⊗ (Tᘁ : C) := crossTurnBack θ T t
    let a : A ⟶ A := θ.hom.app A
    r₀ ▷ (Tᘁ : C) ≫ n = (T ◁ a) ▷ (Tᘁ : C) ≫ (𝟙 _ ⊗≫
      (β_ T A).hom ▷ (Tᘁ : C) ⊗≫ A ◁ n ⊗≫ (β_ A T).hom ▷ (Tᘁ : C) ⊗≫ r₁ ▷ (Tᘁ : C)) := by
  intro n a
  simp only [n, a]
  rw [crossTurnBack_eq]
  obtain ⟨th, hth⟩ : ∃ f : T ⟶ T, f = θ.hom.app T := ⟨_, rfl⟩
  obtain ⟨ta, hta⟩ : ∃ f : A ⟶ A, f = θ.hom.app A := ⟨_, rfl⟩
  have hr : r₀ ≫ th = T ◁ ta ≫ th ▷ A ≫ (β_ T A).hom ≫ (β_ A T).hom ≫ r₀ := by
    have e : θ.hom.app (T ⊗ A) = T ◁ ta ≫ th ▷ A ≫ (β_ T A).hom ≫ (β_ A T).hom := by
      rw [hθ.1 T A, hth, hta]
      simp only [Functor.id_obj, MonoidalCategory.tensorHom_def]
      rw [← braiding_naturality_right_assoc, ← braiding_naturality_left_assoc,
        ← braiding_naturality_left, ← braiding_naturality_right_assoc, whisker_exchange_assoc]
    rw [hth]
    exact ((θ.hom.naturality r₀).trans (by rw [e, hth]; simp))
  dsimp only [Functor.id_obj]
  erw [← hth, ← hta]
  let u := transpose T (Tᘁ : C) ((β_ T T).hom ≫ t)
  have hu : (Tᘁ : C) ◁ r₀ ≫ u =
      (α_ (Tᘁ : C) T A).inv ≫ u ▷ A ≫ actFirstRight true r₁ (Tᘁ : C) :=
    transpose_cross_right ht
  calc
    _ = 𝟙 _ ⊗≫ (r₀ ≫ th) ▷ (Tᘁ : C) ⊗≫ (β_ T (Tᘁ : C)).hom ≫ u := by
      simp only [u]; monoidal
    _ = 𝟙 _ ⊗≫ (T ◁ ta ≫ th ▷ A ≫ (β_ T A).hom ≫ (β_ A T).hom) ▷ (Tᘁ : C) ⊗≫
        ((β_ (T ⊗ A) (Tᘁ : C)).hom ≫ (Tᘁ : C) ◁ r₀) ≫ u := by
      rw [← braiding_naturality_left, hr]; monoidal
    _ = 𝟙 _ ⊗≫ (T ◁ ta ≫ th ▷ A ≫ (β_ T A).hom) ▷ (Tᘁ : C) ⊗≫
        ((β_ A T).hom ▷ (Tᘁ : C) ≫ (β_ (T ⊗ A) (Tᘁ : C)).hom) ⊗≫ u ▷ A ⊗≫
          T ◁ (β_ A (Tᘁ : C)).inv ⊗≫ r₁ ▷ (Tᘁ : C) := by
      rw [Category.assoc, hu]
      simp only [actFirstRight, crossLeftwards, Iso.symm_hom]; monoidal
    _ = 𝟙 _ ⊗≫ (T ◁ ta ≫ th ▷ A ≫ (β_ T A).hom) ▷ (Tᘁ : C) ⊗≫
        A ◁ (β_ T (Tᘁ : C)).hom ⊗≫ ((β_ A ((Tᘁ : C) ⊗ T)).hom ≫ u ▷ A) ⊗≫
          T ◁ (β_ A (Tᘁ : C)).inv ⊗≫ r₁ ▷ (Tᘁ : C) := by
      rw [show (β_ A T).hom ▷ (Tᘁ : C) ≫ (β_ (T ⊗ A) (Tᘁ : C)).hom =
        (α_ A T (Tᘁ : C)).hom ≫ A ◁ (β_ T (Tᘁ : C)).hom ≫ (β_ A ((Tᘁ : C) ⊗ T)).hom ≫
          (α_ (Tᘁ : C) T A).hom by
        rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom,
          ← cancel_epi (α_ A T (Tᘁ : C)).inv]
        simpa using yang_baxter A T (Tᘁ : C)]
      monoidal
    _ = 𝟙 _ ⊗≫ (T ◁ ta ≫ th ▷ A ≫ (β_ T A).hom) ▷ (Tᘁ : C) ⊗≫
        A ◁ ((β_ T (Tᘁ : C)).hom ≫ u) ⊗≫ (β_ A T).hom ▷ (Tᘁ : C) ⊗≫
          T ◁ ((β_ A (Tᘁ : C)).hom ≫ (β_ A (Tᘁ : C)).inv) ⊗≫ r₁ ▷ (Tᘁ : C) := by
      rw [← braiding_naturality_right, BraidedCategory.braiding_tensor_right_hom]; monoidal
    _ = 𝟙 _ ⊗≫ (T ◁ ta ≫ (β_ T A).hom) ▷ (Tᘁ : C) ⊗≫
        A ◁ (th ▷ (Tᘁ : C) ≫ (β_ T (Tᘁ : C)).hom ≫ u) ⊗≫ (β_ A T).hom ▷ (Tᘁ : C) ⊗≫
          r₁ ▷ (Tᘁ : C) := by
      rw [Iso.hom_inv_id, braiding_naturality_left]; monoidal
    _ = _ := by simp only [u]; monoidal

include hθ in
/-- **The action at the second line of the saddle goes round it**, twisted. -/
theorem saddleTurnBack_cross (ht : actSecondRight r₀ T ≫ t = t ▷ A ≫ actSecondRight r₁ T) :
    let n : T ⊗ (Tᘁ : C) ⟶ T ⊗ (Tᘁ : C) := saddleTurnBack θ T t
    let a : A ⟶ A := θ.hom.app A
    T ◁ dualActRight θ r₁ ≫ n = T ◁ a ▷ (Tᘁ : C) ≫ (𝟙 _ ⊗≫
      T ◁ (β_ A (Tᘁ : C)).hom ⊗≫ n ▷ A ⊗≫ T ◁ (β_ (Tᘁ : C) A).hom ⊗≫
        T ◁ dualActRight θ r₀) := by
  intro n a
  simp only [n, a]
  rw [saddleTurnBack_eq hθ]
  obtain ⟨th, hth⟩ : ∃ f : (Tᘁ : C) ⟶ (Tᘁ : C), f = θ.hom.app (Tᘁ : C) := ⟨_, rfl⟩
  obtain ⟨ta, hta⟩ : ∃ f : A ⟶ A, f = θ.hom.app A := ⟨_, rfl⟩
  let d := dualActRight θ r₁
  have hr : d ≫ th = ta ▷ (Tᘁ : C) ≫ A ◁ th ≫ (β_ A (Tᘁ : C)).hom ≫
      (β_ (Tᘁ : C) A).hom ≫ d := by
    have e : θ.hom.app (A ⊗ (Tᘁ : C)) = ta ▷ (Tᘁ : C) ≫ A ◁ th ≫
        (β_ A (Tᘁ : C)).hom ≫ (β_ (Tᘁ : C) A).hom := by
      rw [hθ.1 A (Tᘁ : C), hth, hta]
      simp only [Functor.id_obj, MonoidalCategory.tensorHom_def]
      simp only [← braiding_naturality_left, ← braiding_naturality_left_assoc,
        ← braiding_naturality_right_assoc, ← whisker_exchange_assoc]
    rw [hth]
    exact ((θ.hom.naturality d).trans (by rw [e, hth]; simp))
  dsimp only [Functor.id_obj]
  erw [← hth, ← hta]
  let w := transpose T (Tᘁ : C) (t ≫ (β_ T T).hom)
  have hw : d ▷ T ≫ w = (α_ A (Tᘁ : C) T).hom ≫ A ◁ w ≫ (α_ A T (Tᘁ : C)).inv ≫
      (β_ T A).inv ▷ (Tᘁ : C) ≫ (α_ T A (Tᘁ : C)).hom ≫ T ◁ dualActRight θ r₀ :=
    transpose_cross_left hθ ht
  let x := T ◁ (ta ▷ (Tᘁ : C) ≫ A ◁ th ≫ (β_ A (Tᘁ : C)).hom)
  have hcross : T ◁ (β_ (Tᘁ : C) A).hom ≫ (β_ T (A ⊗ (Tᘁ : C))).hom ≫
      (α_ A (Tᘁ : C) T).hom =
      (α_ T (Tᘁ : C) A).inv ≫ (β_ T (Tᘁ : C)).hom ▷ A ≫
        (β_ ((Tᘁ : C) ⊗ T) A).hom := by
    rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]
    simpa using (yang_baxter T (Tᘁ : C) A).symm
  calc
    _ = 𝟙 _ ⊗≫ T ◁ (d ≫ th) ⊗≫ (β_ T (Tᘁ : C)).hom ≫ w := by
      simp only [w, d]; monoidal
    _ = 𝟙 _ ⊗≫ x ⊗≫ T ◁ (β_ (Tᘁ : C) A).hom ⊗≫
        ((β_ T (A ⊗ (Tᘁ : C))).hom ≫ d ▷ T) ≫ w := by
      rw [hr, ← braiding_naturality_right]; simp only [x]; monoidal
    _ = 𝟙 _ ⊗≫ x ⊗≫ (T ◁ (β_ (Tᘁ : C) A).hom ≫ (β_ T (A ⊗ (Tᘁ : C))).hom ≫
          (α_ A (Tᘁ : C) T).hom) ⊗≫ A ◁ w ⊗≫ (β_ T A).inv ▷ (Tᘁ : C) ⊗≫
            T ◁ dualActRight θ r₀ := by
      rw [Category.assoc, hw]; monoidal
    _ = 𝟙 _ ⊗≫ x ⊗≫ (β_ T (Tᘁ : C)).hom ▷ A ⊗≫ ((β_ ((Tᘁ : C) ⊗ T) A).hom ≫ A ◁ w) ⊗≫
        (β_ T A).inv ▷ (Tᘁ : C) ⊗≫ T ◁ dualActRight θ r₀ := by
      rw [hcross]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ (ta ▷ (Tᘁ : C) ≫ (β_ A (Tᘁ : C)).hom ≫ th ▷ A) ⊗≫
        ((β_ T (Tᘁ : C)).hom ≫ w) ▷ A ⊗≫ T ◁ (β_ (Tᘁ : C) A).hom ⊗≫
          ((β_ T A).hom ≫ (β_ T A).inv) ▷ (Tᘁ : C) ⊗≫ T ◁ dualActRight θ r₀ := by
      rw [← braiding_naturality_left, BraidedCategory.braiding_tensor_left_hom,
        ← braiding_naturality_right]
      simp only [x]; monoidal
    _ = _ := by rw [Iso.hom_inv_id]; simp only [w]; monoidal

end FieldTheoryResults.Orbifold

end
