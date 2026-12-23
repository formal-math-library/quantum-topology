/-
Calculus of mates with respect to arbitrary exact pairings.
-/
import Canon.Lemmas.Pivotal.Mates
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Calculus of mates

`Pivotal.rightMate X X' Y Y' f : Y' ⟶ X'` is the mate of `f : X ⟶ Y` for exact pairings
`(X, X')` and `(Y, Y')`. This file proves that the mate is characterised by either of its two
sliding identities, and derives its behaviour under composition, sums, scalars, whiskering
(for Mathlib's tensor pairings), associators and unitors.

The same is done for `Pivotal.leftMate`, the mate for pairings `(X', X)` and `(Y', Y)` on the
other side, and for the condition `Pivotal.MatesAgree` that the two mates of a morphism between
objects with two-sided duals coincide: it is stable under composition and whiskering
(`matesAgree_comp`, `matesAgree_whiskerRight`, `matesAgree_whiskerLeft`, `matesAgree_tensorHom`),
and for an identity it is a symmetric relation between two two-sided duals of one object
(`matesAgree_id_symm`). If the mates of the evaluation `A' ⊗ A ⟶ 𝟙` agree, then `A` is
compatible, as a two-sided dual of `A'`, with any two-sided dual `A''` of `A'` used for the
tensor pairing (`matesAgree_id_of_matesAgree_evaluation`).
-/

open CategoryTheory MonoidalCategory Pivotal

universe v u

namespace CenterInduction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Basic

variable (X X' Y Y' : C) [ExactPairing X X'] [ExactPairing Y Y']

/-- A morphism `g : Y' ⟶ X'` which slides through the coevaluations like the mate of `f`
is the mate of `f`. -/
theorem eq_rightMate_of_coevaluation (f : X ⟶ Y) (g : Y' ⟶ X')
    (h : η_ Y Y' ≫ Y ◁ g = η_ X X' ≫ f ▷ X') : g = rightMate X X' Y Y' f := by
  have h' := coevaluation_rightMate X X' Y Y' f
  have key : ∀ u : Y' ⟶ X', u = (ρ_ Y').inv ≫ Y' ◁ (η_ Y Y' ≫ Y ◁ u) ≫ (α_ Y' Y X').inv ≫
      ε_ Y Y' ▷ X' ≫ (λ_ X').hom := by
    intro u
    calc u = 𝟙 _ ⊗≫ (Y' ◁ η_ Y Y' ⊗≫ ε_ Y Y' ▷ Y') ⊗≫ u := by
          rw [ExactPairing.coevaluation_evaluation'']; monoidal
      _ = 𝟙 _ ⊗≫ Y' ◁ η_ Y Y' ⊗≫ (ε_ Y Y' ▷ Y' ≫ 𝟙_ C ◁ u) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ Y' ◁ η_ Y Y' ⊗≫ ((Y' ⊗ Y) ◁ u ≫ ε_ Y Y' ▷ X') ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
      _ = _ := by monoidal
  rw [key g, key (rightMate X X' Y Y' f), h, h']

/-- A morphism `g : Y' ⟶ X'` which slides through the evaluations like the mate of `f`
is the mate of `f`. -/
theorem eq_rightMate_of_evaluation (f : X ⟶ Y) (g : Y' ⟶ X')
    (h : g ▷ X ≫ ε_ X X' = Y' ◁ f ≫ ε_ Y Y') : g = rightMate X X' Y Y' f := by
  have h' := rightMate_evaluation X X' Y Y' f
  have key : ∀ u : Y' ⟶ X', u = (ρ_ Y').inv ≫ Y' ◁ η_ X X' ≫ (α_ Y' X X').inv ≫
      (u ▷ X ≫ ε_ X X') ▷ X' ≫ (λ_ X').hom := by
    intro u
    calc u = u ⊗≫ (X' ◁ η_ X X' ⊗≫ ε_ X X' ▷ X') ⊗≫ 𝟙 _ := by
          rw [ExactPairing.coevaluation_evaluation'']; monoidal
      _ = 𝟙 _ ⊗≫ (u ▷ 𝟙_ C ≫ X' ◁ η_ X X') ⊗≫ ε_ X X' ▷ X' ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (Y' ◁ η_ X X' ≫ u ▷ (X ⊗ X')) ⊗≫ ε_ X X' ▷ X' ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
      _ = _ := by monoidal
  rw [key g, key (rightMate X X' Y Y' f), h, h']

/-- The mate of an identity, for one and the same pairing, is the identity. -/
theorem rightMate_id : rightMate X X' X X' (𝟙 X) = 𝟙 X' :=
  (eq_rightMate_of_coevaluation X X' X X' (𝟙 X) (𝟙 X') (by simp)).symm

variable {X X' Y Y'}

/-- The mate of a composite is the composite of the mates in the opposite order. -/
theorem rightMate_comp {Z Z' : C} [ExactPairing Z Z'] (f : X ⟶ Y) (g : Y ⟶ Z) :
    rightMate X X' Z Z' (f ≫ g) = rightMate Y Y' Z Z' g ≫ rightMate X X' Y Y' f := by
  symm
  apply eq_rightMate_of_coevaluation
  rw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc, coevaluation_rightMate,
    Category.assoc, ← whisker_exchange, ← Category.assoc, coevaluation_rightMate]
  simp

end Basic

section Additive

variable [Preadditive C] [MonoidalPreadditive C]
variable {X X' Y Y' : C} [ExactPairing X X'] [ExactPairing Y Y']

/-- The mate of a zero morphism is zero. -/
theorem rightMate_zero : rightMate X X' Y Y' (0 : X ⟶ Y) = 0 :=
  (eq_rightMate_of_coevaluation X X' Y Y' 0 0 (by simp)).symm

/-- Taking mates is additive. -/
theorem rightMate_add (f g : X ⟶ Y) :
    rightMate X X' Y Y' (f + g) = rightMate X X' Y Y' f + rightMate X X' Y Y' g := by
  symm
  apply eq_rightMate_of_coevaluation
  simp [coevaluation_rightMate]

/-- Taking mates commutes with finite sums. -/
theorem rightMate_sum {J : Type*} (s : Finset J) (f : J → (X ⟶ Y)) :
    rightMate X X' Y Y' (∑ j ∈ s, f j) = ∑ j ∈ s, rightMate X X' Y Y' (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rightMate_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, rightMate_add, ih]

variable {k : Type*} [Semiring k] [Linear k C] [MonoidalLinear k C]

/-- Taking mates commutes with scalars. -/
theorem rightMate_smul (c : k) (f : X ⟶ Y) :
    rightMate X X' Y Y' (c • f) = c • rightMate X X' Y Y' f := by
  symm
  apply eq_rightMate_of_coevaluation
  simp [coevaluation_rightMate]

end Additive

section Tensor

variable {X X' Y Y' : C} [ExactPairing X X'] [ExactPairing Y Y']

/-- For the tensor pairings, the mate of `f ▷ U` is `U' ◁` the mate of `f`. -/
theorem rightMate_whiskerRight (f : X ⟶ Y) (U U' : C) [ExactPairing U U'] :
    rightMate (X ⊗ U) (U' ⊗ X') (Y ⊗ U) (U' ⊗ Y') (f ▷ U) = U' ◁ rightMate X X' Y Y' f := by
  symm
  apply eq_rightMate_of_coevaluation
  rw [ExactPairing.tensor_coevaluation, ExactPairing.tensor_coevaluation]
  calc
    _ = η_ Y Y' ⊗≫ Y ◁ (η_ U U' ▷ Y' ≫ (U ⊗ U') ◁ rightMate X X' Y Y' f) ⊗≫ 𝟙 _ := by
      monoidal
    _ = (η_ Y Y' ≫ Y ◁ rightMate X X' Y Y' f) ⊗≫ Y ◁ η_ U U' ▷ X' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = η_ X X' ⊗≫ (f ▷ 𝟙_ C ≫ Y ◁ η_ U U') ▷ X' ⊗≫ 𝟙 _ := by
      rw [coevaluation_rightMate]; monoidal
    _ = _ := by
      rw [← whisker_exchange]; monoidal

/-- For the tensor pairings, the mate of `Z ◁ g` is the mate of `g` whiskered by `Z'`. -/
theorem rightMate_whiskerLeft (Z Z' : C) [ExactPairing Z Z'] (g : X ⟶ Y) :
    rightMate (Z ⊗ X) (X' ⊗ Z') (Z ⊗ Y) (Y' ⊗ Z') (Z ◁ g) = rightMate X X' Y Y' g ▷ Z' := by
  symm
  apply eq_rightMate_of_coevaluation
  rw [ExactPairing.tensor_coevaluation, ExactPairing.tensor_coevaluation]
  calc
    _ = η_ Z Z' ⊗≫ Z ◁ (η_ Y Y' ≫ Y ◁ rightMate X X' Y Y' g) ▷ Z' ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [coevaluation_rightMate]; monoidal

variable (X X')

/-- For the tensor pairings, the mate of an associator is an associator. -/
theorem rightMate_associator_hom (U U' W W' : C) [ExactPairing U U'] [ExactPairing W W'] :
    rightMate ((X ⊗ U) ⊗ W) (W' ⊗ (U' ⊗ X')) (X ⊗ (U ⊗ W)) ((W' ⊗ U') ⊗ X')
      (α_ X U W).hom = (α_ W' U' X').hom := by
  symm
  apply eq_rightMate_of_coevaluation
  simp only [ExactPairing.tensor_coevaluation]
  monoidal

/-- For the tensor pairings, the mate of an inverse associator is an inverse associator. -/
theorem rightMate_associator_inv (U U' W W' : C) [ExactPairing U U'] [ExactPairing W W'] :
    rightMate (X ⊗ (U ⊗ W)) ((W' ⊗ U') ⊗ X') ((X ⊗ U) ⊗ W) (W' ⊗ (U' ⊗ X'))
      (α_ X U W).inv = (α_ W' U' X').inv := by
  symm
  apply eq_rightMate_of_coevaluation
  simp only [ExactPairing.tensor_coevaluation]
  monoidal

/-- The mate of a right unitor is an inverse left unitor. -/
theorem rightMate_rightUnitor_hom :
    rightMate (X ⊗ 𝟙_ C) (𝟙_ C ⊗ X') X X' (ρ_ X).hom = (λ_ X').inv := by
  symm
  apply eq_rightMate_of_coevaluation
  simp only [ExactPairing.tensor_coevaluation]
  have : η_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv := rfl
  rw [this]
  monoidal

/-- The mate of an inverse right unitor is a left unitor. -/
theorem rightMate_rightUnitor_inv :
    rightMate X X' (X ⊗ 𝟙_ C) (𝟙_ C ⊗ X') (ρ_ X).inv = (λ_ X').hom := by
  symm
  apply eq_rightMate_of_coevaluation
  simp only [ExactPairing.tensor_coevaluation]
  have : η_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv := rfl
  rw [this]
  monoidal

/-- The mate of a left unitor is an inverse right unitor. -/
theorem rightMate_leftUnitor_hom :
    rightMate (𝟙_ C ⊗ X) (X' ⊗ 𝟙_ C) X X' (λ_ X).hom = (ρ_ X').inv := by
  symm
  apply eq_rightMate_of_coevaluation
  simp only [ExactPairing.tensor_coevaluation]
  have : η_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv := rfl
  rw [this]
  monoidal

/-- The mate of an inverse left unitor is a right unitor. -/
theorem rightMate_leftUnitor_inv :
    rightMate X X' (𝟙_ C ⊗ X) (X' ⊗ 𝟙_ C) (λ_ X).inv = (ρ_ X').hom := by
  symm
  apply eq_rightMate_of_coevaluation
  simp only [ExactPairing.tensor_coevaluation]
  have : η_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv := rfl
  rw [this]
  monoidal

end Tensor

section LeftBasic

variable (X X' Y Y' : C) [ExactPairing X' X] [ExactPairing Y' Y]

/-- A morphism `g : Y' ⟶ X'` which slides through the coevaluations `𝟙 ⟶ X' ⊗ X`,
`𝟙 ⟶ Y' ⊗ Y` like the left mate of `f` is the left mate of `f`. -/
theorem eq_leftMate_of_coevaluation (f : X ⟶ Y) (g : Y' ⟶ X')
    (h : η_ Y' Y ≫ g ▷ Y = η_ X' X ≫ X' ◁ f) : g = leftMate X X' Y Y' f := by
  have h' := coevaluation_leftMate X X' Y Y' f
  have key : ∀ u : Y' ⟶ X', u = (λ_ Y').inv ≫ (η_ Y' Y ≫ u ▷ Y) ▷ Y' ≫ (α_ X' Y Y').hom ≫
      X' ◁ ε_ Y' Y ≫ (ρ_ X').hom := by
    intro u
    calc u = 𝟙 _ ⊗≫ (η_ Y' Y ▷ Y' ⊗≫ Y' ◁ ε_ Y' Y) ⊗≫ u := by
          rw [ExactPairing.evaluation_coevaluation'']; monoidal
      _ = 𝟙 _ ⊗≫ η_ Y' Y ▷ Y' ⊗≫ (Y' ◁ ε_ Y' Y ≫ u ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ η_ Y' Y ▷ Y' ⊗≫ (u ▷ (Y ⊗ Y') ≫ X' ◁ ε_ Y' Y) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
      _ = _ := by monoidal
  rw [key g, key (leftMate X X' Y Y' f), h, h']

/-- A morphism `g : Y' ⟶ X'` which slides through the evaluations `X ⊗ X' ⟶ 𝟙`,
`Y ⊗ Y' ⟶ 𝟙` like the left mate of `f` is the left mate of `f`. -/
theorem eq_leftMate_of_evaluation (f : X ⟶ Y) (g : Y' ⟶ X')
    (h : X ◁ g ≫ ε_ X' X = f ▷ Y' ≫ ε_ Y' Y) : g = leftMate X X' Y Y' f := by
  have h' := leftMate_evaluation X X' Y Y' f
  have key : ∀ u : Y' ⟶ X', u = (λ_ Y').inv ≫ η_ X' X ▷ Y' ≫ (α_ X' X Y').hom ≫
      X' ◁ (X ◁ u ≫ ε_ X' X) ≫ (ρ_ X').hom := by
    intro u
    symm
    calc
      _ = 𝟙 _ ⊗≫ (η_ X' X ▷ Y' ≫ (X' ⊗ X) ◁ u) ⊗≫ X' ◁ ε_ X' X ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ u ⊗≫ (η_ X' X ▷ X' ⊗≫ X' ◁ ε_ X' X) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = u := by rw [ExactPairing.evaluation_coevaluation'']; monoidal
  rw [key g, key (leftMate X X' Y Y' f), h, h']

/-- The left mate of an identity, for one and the same pairing, is the identity. -/
theorem leftMate_id : leftMate X X' X X' (𝟙 X) = 𝟙 X' :=
  (eq_leftMate_of_coevaluation X X' X X' (𝟙 X) (𝟙 X') (by simp)).symm

variable {X X' Y Y'}

/-- The left mate of a composite is the composite of the left mates in the opposite order. -/
theorem leftMate_comp {Z Z' : C} [ExactPairing Z' Z] (f : X ⟶ Y) (g : Y ⟶ Z) :
    leftMate X X' Z Z' (f ≫ g) = leftMate Y Y' Z Z' g ≫ leftMate X X' Y Y' f := by
  symm
  apply eq_leftMate_of_coevaluation
  rw [comp_whiskerRight, ← Category.assoc, coevaluation_leftMate,
    Category.assoc, whisker_exchange, ← Category.assoc, coevaluation_leftMate]
  simp

/-- For the tensor pairings, the left mate of `f ▷ U` is `U' ◁` the left mate of `f`. -/
theorem leftMate_whiskerRight (f : X ⟶ Y) (U U' : C) [ExactPairing U' U] :
    leftMate (X ⊗ U) (U' ⊗ X') (Y ⊗ U) (U' ⊗ Y') (f ▷ U) = U' ◁ leftMate X X' Y Y' f := by
  symm
  apply eq_leftMate_of_coevaluation
  rw [ExactPairing.tensor_coevaluation, ExactPairing.tensor_coevaluation]
  calc
    _ = η_ U' U ⊗≫ U' ◁ (η_ Y' Y ≫ leftMate X X' Y Y' f ▷ Y) ▷ U ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [coevaluation_leftMate]; monoidal

/-- For the tensor pairings, the left mate of `Z ◁ g` is the left mate of `g` whiskered by
`Z'`. -/
theorem leftMate_whiskerLeft (Z Z' : C) [ExactPairing Z' Z] (g : X ⟶ Y) :
    leftMate (Z ⊗ X) (X' ⊗ Z') (Z ⊗ Y) (Y' ⊗ Z') (Z ◁ g) = leftMate X X' Y Y' g ▷ Z' := by
  symm
  apply eq_leftMate_of_coevaluation
  rw [ExactPairing.tensor_coevaluation, ExactPairing.tensor_coevaluation]
  calc
    _ = η_ Y' Y ⊗≫ (Y' ◁ η_ Z' Z ≫ leftMate X X' Y Y' g ▷ (Z' ⊗ Z)) ▷ Y ⊗≫ 𝟙 _ := by
      monoidal
    _ = (η_ Y' Y ≫ leftMate X X' Y Y' g ▷ Y) ⊗≫ (X' ◁ η_ Z' Z) ▷ Y ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = η_ X' X ⊗≫ X' ◁ (𝟙_ C ◁ g ≫ η_ Z' Z ▷ Y) ⊗≫ 𝟙 _ := by
      rw [coevaluation_leftMate]; monoidal
    _ = _ := by
      rw [whisker_exchange]; monoidal

end LeftBasic

section Agree

variable {X X' Y Y' : C} [ExactPairing X X'] [ExactPairing X' X] [ExactPairing Y Y']
  [ExactPairing Y' Y]

variable (X X') in
/-- For one and the same two-sided dual, the two mates of an identity agree. -/
theorem matesAgree_id : MatesAgree X X' X X' (𝟙 X) := by
  dsimp only [MatesAgree]
  rw [rightMate_id, leftMate_id]

/-- If the two mates of `f` agree and the two mates of `g` agree, so do those of `f ≫ g`. -/
theorem matesAgree_comp {Z Z' : C} [ExactPairing Z Z'] [ExactPairing Z' Z] {f : X ⟶ Y}
    {g : Y ⟶ Z} (hf : MatesAgree X X' Y Y' f) (hg : MatesAgree Y Y' Z Z' g) :
    MatesAgree X X' Z Z' (f ≫ g) := by
  dsimp only [MatesAgree] at hf hg ⊢
  rw [rightMate_comp (Y' := Y'), leftMate_comp (Y' := Y'), hf, hg]

/-- If the two mates of `f` agree, so do those of `f ▷ U`, for the tensor pairings. -/
theorem matesAgree_whiskerRight {f : X ⟶ Y} (hf : MatesAgree X X' Y Y' f) (U U' : C)
    [ExactPairing U U'] [ExactPairing U' U] :
    MatesAgree (X ⊗ U) (U' ⊗ X') (Y ⊗ U) (U' ⊗ Y') (f ▷ U) := by
  dsimp only [MatesAgree] at hf ⊢
  rw [rightMate_whiskerRight, leftMate_whiskerRight, hf]

/-- If the two mates of `g` agree, so do those of `Z ◁ g`, for the tensor pairings. -/
theorem matesAgree_whiskerLeft (Z Z' : C) [ExactPairing Z Z'] [ExactPairing Z' Z] {g : X ⟶ Y}
    (hg : MatesAgree X X' Y Y' g) :
    MatesAgree (Z ⊗ X) (X' ⊗ Z') (Z ⊗ Y) (Y' ⊗ Z') (Z ◁ g) := by
  dsimp only [MatesAgree] at hg ⊢
  rw [rightMate_whiskerLeft, leftMate_whiskerLeft, hg]

/-- If the two mates of `f` and of `g` agree, so do those of `f ⊗ₘ g`, for the tensor
pairings. -/
theorem matesAgree_tensorHom {U U' W W' : C} [ExactPairing U U'] [ExactPairing U' U]
    [ExactPairing W W'] [ExactPairing W' W] {f : X ⟶ Y} {g : U ⟶ W}
    (hf : MatesAgree X X' Y Y' f) (hg : MatesAgree U U' W W' g) :
    MatesAgree (X ⊗ U) (U' ⊗ X') (Y ⊗ W) (W' ⊗ Y') (f ⊗ₘ g) := by
  rw [tensorHom_def]
  exact matesAgree_comp (matesAgree_whiskerRight hf U U') (matesAgree_whiskerLeft Y Y' hg)

/-- Agreement of the mates of an identity, between two two-sided duals of one object, is
symmetric in the two duals. -/
theorem matesAgree_id_symm {X'' : C} [ExactPairing X X''] [ExactPairing X'' X]
    (h : MatesAgree X X' X X'' (𝟙 X)) : MatesAgree X X'' X X' (𝟙 X) := by
  dsimp only [MatesAgree] at h ⊢
  have hr : rightMate X X'' X X' (𝟙 X) ≫ rightMate X X' X X'' (𝟙 X) = 𝟙 X' := by
    rw [← rightMate_comp, Category.comp_id, rightMate_id]
  have hl : leftMate X X' X X'' (𝟙 X) ≫ leftMate X X'' X X' (𝟙 X) = 𝟙 X'' := by
    rw [← leftMate_comp, Category.comp_id, leftMate_id]
  calc rightMate X X'' X X' (𝟙 X)
      = rightMate X X'' X X' (𝟙 X) ≫ leftMate X X' X X'' (𝟙 X) ≫ leftMate X X'' X X' (𝟙 X) := by
        rw [hl, Category.comp_id]
    _ = leftMate X X'' X X' (𝟙 X) := by
        rw [← h, ← Category.assoc, hr, Category.id_comp]

end Agree

section Flip

variable (A A' A'' : C) [ExactPairing A A'] [ExactPairing A' A] [ExactPairing A' A'']
  [ExactPairing A'' A']

/-- Let `A'` be a two-sided dual of `A`, and `A''` a two-sided dual of `A'`. If the two mates of
the evaluation `A' ⊗ A ⟶ 𝟙` agree, for the tensor pairings of `A' ⊗ A` with `A' ⊗ A''`, then
`A` and `A''` are compatible two-sided duals of `A'`: the two mates of the identity of `A'`
agree. -/
theorem matesAgree_id_of_matesAgree_evaluation
    (h : MatesAgree (A' ⊗ A) (A' ⊗ A'') (𝟙_ C) (𝟙_ C) (ε_ A A')) :
    MatesAgree A' A'' A' A (𝟙 A') := by
  have hu : η_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv := rfl
  have hr : η_ A' A'' = rightMate (A' ⊗ A) (A' ⊗ A'') (𝟙_ C) (𝟙_ C) (ε_ A A') := by
    apply eq_rightMate_of_coevaluation
    rw [ExactPairing.tensor_coevaluation, hu]
    symm
    calc
      _ = η_ A' A'' ⊗≫ (A' ◁ η_ A A' ⊗≫ ε_ A A' ▷ A') ▷ A'' ⊗≫ 𝟙 _ := by
        monoidal
      _ = _ := by
        rw [ExactPairing.coevaluation_evaluation'']; monoidal
  have hl : η_ A' A ≫ A' ◁ leftMate A' A'' A' A (𝟙 A') =
      leftMate (A' ⊗ A) (A' ⊗ A'') (𝟙_ C) (𝟙_ C) (ε_ A A') := by
    apply eq_leftMate_of_coevaluation
    rw [ExactPairing.tensor_coevaluation, hu]
    dsimp only [leftMate]
    monoidal
  dsimp only [MatesAgree] at h ⊢
  symm
  apply eq_rightMate_of_coevaluation
  rw [hl, ← h, ← hr, id_whiskerRight, Category.comp_id]

end Flip

end CenterInduction
