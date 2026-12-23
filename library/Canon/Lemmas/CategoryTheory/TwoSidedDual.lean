import Canon.Lemmas.CategoryTheory.ExactPairingBiproduct
import Canon.Lemmas.TensorCat.PivotalOfDuals
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Two-sided duals and balanced morphisms

A two-sided dual of an object `Z` is an object `W` with an exact pairing that makes `W` a right
dual of `Z` and an exact pairing that makes `W` a left dual of `Z`.  A morphism `f : Z₁ ⟶ Z₂`
between objects with two-sided duals `W₁` and `W₂` is balanced by `g : W₂ ⟶ W₁` when `g` is both
the right mate and the left mate of `f`.  Balanced morphisms are closed under composition, sums,
scalar multiples and whiskering, and the structure morphisms of a direct sum of two-sided duals
are balanced.  In a right rigid category with left-duality pairings on the chosen right duals
in which every morphism is balanced, and the identity of every tensor product is balanced
towards the tensor product of the duals, the pairings give a pivotal structure.
-/

namespace CategoryTheory

open MonoidalCategory

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A two-sided dual `W` of an object `Z`: an exact pairing making `W` a right dual of `Z`
(evaluation `W ⊗ Z ⟶ 𝟙`) and an exact pairing making `W` a left dual of `Z`
(evaluation `Z ⊗ W ⟶ 𝟙`). -/
structure TwoSidedDualB (Z W : C) where
  /-- The pairing that makes `W` a right dual of `Z`. -/
  right : ExactPairing Z W
  /-- The pairing that makes `W` a left dual of `Z`. -/
  left : ExactPairing W Z

namespace TwoSidedDualB

variable {Z W Z₁ W₁ Z₂ W₂ Z₃ W₃ : C}

/-- The morphism `f : Z₁ ⟶ Z₂` between objects with two-sided duals is balanced by
`g : W₂ ⟶ W₁`: sliding `f` through the evaluation `W₂ ⊗ Z₂ ⟶ 𝟙` gives `g` (so `g` is the right
mate of `f`), and sliding `g` through the evaluation `Z₁ ⊗ W₁ ⟶ 𝟙` gives `f` (so `g` is the
left mate of `f` as well). -/
def Balanced (D₁ : TwoSidedDualB Z₁ W₁) (D₂ : TwoSidedDualB Z₂ W₂) (f : Z₁ ⟶ Z₂) (g : W₂ ⟶ W₁) :
    Prop :=
  g ▷ Z₁ ≫ D₁.right.evaluation' = W₂ ◁ f ≫ D₂.right.evaluation' ∧
    f ▷ W₂ ≫ D₂.left.evaluation' = Z₁ ◁ g ≫ D₁.left.evaluation'

variable {D₁ : TwoSidedDualB Z₁ W₁} {D₂ : TwoSidedDualB Z₂ W₂} {D₃ : TwoSidedDualB Z₃ W₃}

/-- The identity is balanced by the identity. -/
theorem Balanced.id (D : TwoSidedDualB Z W) : D.Balanced D (𝟙 Z) (𝟙 W) := by
  constructor <;> simp

/-- A composite of balanced morphisms is balanced by the composite in the other order. -/
theorem Balanced.comp {f : Z₁ ⟶ Z₂} {g : W₂ ⟶ W₁} {f' : Z₂ ⟶ Z₃} {g' : W₃ ⟶ W₂}
    (h : D₁.Balanced D₂ f g) (h' : D₂.Balanced D₃ f' g') :
    D₁.Balanced D₃ (f ≫ f') (g' ≫ g) := by
  constructor
  · rw [comp_whiskerRight, Category.assoc, h.1, ← whisker_exchange_assoc, h'.1,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]
  · rw [comp_whiskerRight, Category.assoc, h'.2, ← whisker_exchange_assoc, h.2,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- When the identity of an object is balanced by `g` between two of its two-sided duals, `g`
carries the coevaluation of the second left-duality pairing to that of the first. -/
theorem Balanced.left_coevaluation'_eq {E₁ : TwoSidedDualB Z W₁} {E₂ : TwoSidedDualB Z W₂}
    {g : W₂ ⟶ W₁} (h : E₁.Balanced E₂ (𝟙 Z) g) :
    E₂.left.coevaluation' ≫ g ▷ Z = E₁.left.coevaluation' := by
  have he : E₂.left.evaluation' = Z ◁ g ≫ E₁.left.evaluation' := by
    have := h.2
    rwa [id_whiskerRight, Category.id_comp] at this
  have hB : E₁.left.coevaluation' ▷ W₁ ⊗≫ W₁ ◁ E₁.left.evaluation' =
      (λ_ W₁).hom ≫ (ρ_ W₁).inv := by
    rw [← E₁.left.evaluation_coevaluation']
    monoidal
  have hA : Z ◁ E₂.left.coevaluation' ⊗≫ E₂.left.evaluation' ▷ Z =
      (ρ_ Z).hom ≫ (λ_ Z).inv := by
    rw [← E₂.left.coevaluation_evaluation']
    monoidal
  calc
    _ = E₂.left.coevaluation' ≫ g ▷ Z ⊗≫
          (E₁.left.coevaluation' ▷ W₁ ⊗≫ W₁ ◁ E₁.left.evaluation') ▷ Z ⊗≫ 𝟙 _ := by
      rw [hB]
      monoidal
    _ = E₂.left.coevaluation' ⊗≫
          (𝟙_ C ◁ (g ▷ Z) ≫ E₁.left.coevaluation' ▷ (W₁ ⊗ Z)) ⊗≫
          W₁ ◁ (E₁.left.evaluation' ▷ Z) ⊗≫ 𝟙 _ := by
      monoidal
    _ = E₂.left.coevaluation' ⊗≫
          (E₁.left.coevaluation' ▷ (W₂ ⊗ Z) ≫ (W₁ ⊗ Z) ◁ (g ▷ Z)) ⊗≫
          W₁ ◁ (E₁.left.evaluation' ▷ Z) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ E₂.left.coevaluation' ≫ E₁.left.coevaluation' ▷ (W₂ ⊗ Z)) ⊗≫
          (W₁ ⊗ Z) ◁ (g ▷ Z) ⊗≫ W₁ ◁ (E₁.left.evaluation' ▷ Z) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (E₁.left.coevaluation' ▷ 𝟙_ C ≫ (W₁ ⊗ Z) ◁ E₂.left.coevaluation') ⊗≫
          (W₁ ⊗ Z) ◁ (g ▷ Z) ⊗≫ W₁ ◁ (E₁.left.evaluation' ▷ Z) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = E₁.left.coevaluation' ⊗≫
          W₁ ◁ (Z ◁ E₂.left.coevaluation' ⊗≫ (Z ◁ g ≫ E₁.left.evaluation') ▷ Z) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [← he, hA]
      monoidal

/-- When the identity of an object is balanced between two of its two-sided duals, the loops
of an endomorphism closed with the left coevaluation and the right evaluation of either dual
agree. -/
theorem Balanced.left_coevaluation'_comp_right_evaluation' {E₁ : TwoSidedDualB Z W₁}
    {E₂ : TwoSidedDualB Z W₂} {g : W₂ ⟶ W₁} (h : E₁.Balanced E₂ (𝟙 Z) g) (f : Z ⟶ Z) :
    E₁.left.coevaluation' ≫ W₁ ◁ f ≫ E₁.right.evaluation' =
      E₂.left.coevaluation' ≫ W₂ ◁ f ≫ E₂.right.evaluation' := by
  have hr := h.1
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp] at hr
  rw [← h.left_coevaluation'_eq, Category.assoc, ← whisker_exchange_assoc, hr]

section Preadditive

variable [Preadditive C] [MonoidalPreadditive C]

/-- The zero morphism is balanced by zero. -/
theorem Balanced.zero (D₁ : TwoSidedDualB Z₁ W₁) (D₂ : TwoSidedDualB Z₂ W₂) :
    D₁.Balanced D₂ 0 0 := by
  constructor <;> simp

/-- A sum of balanced morphisms is balanced by the sum. -/
theorem Balanced.add {f f' : Z₁ ⟶ Z₂} {g g' : W₂ ⟶ W₁} (h : D₁.Balanced D₂ f g)
    (h' : D₁.Balanced D₂ f' g') : D₁.Balanced D₂ (f + f') (g + g') := by
  constructor
  · rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp,
      MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, h.1, h'.1]
  · rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp,
      MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, h.2, h'.2]

/-- A finite sum of balanced morphisms is balanced by the sum. -/
theorem Balanced.sum {J : Type*} (s : Finset J) {f : J → (Z₁ ⟶ Z₂)} {g : J → (W₂ ⟶ W₁)}
    (h : ∀ j ∈ s, D₁.Balanced D₂ (f j) (g j)) :
    D₁.Balanced D₂ (∑ j ∈ s, f j) (∑ j ∈ s, g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Balanced.zero D₁ D₂
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A scalar multiple of a balanced morphism is balanced by the multiple. -/
theorem Balanced.smul {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C] (a : k)
    {f : Z₁ ⟶ Z₂} {g : W₂ ⟶ W₁} (h : D₁.Balanced D₂ f g) : D₁.Balanced D₂ (a • f) (a • g) := by
  constructor
  · rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, h.1]
  · rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, h.2]

end Preadditive

section Tensor

/-- The tensor product of two-sided duals: the object `W₂ ⊗ W₁` is a two-sided dual of
`Z₁ ⊗ Z₂`, by the tensor products of the pairings on either side. -/
def tensor (D₁ : TwoSidedDualB Z₁ W₁) (D₂ : TwoSidedDualB Z₂ W₂) :
    TwoSidedDualB (Z₁ ⊗ Z₂) (W₂ ⊗ W₁) where
  right := @ExactPairing.tensor _ _ _ Z₁ Z₂ W₁ W₂ D₁.right D₂.right
  left := @ExactPairing.tensor _ _ _ W₂ W₁ Z₂ Z₁ D₂.left D₁.left

/-- The right evaluation of a tensor product of two-sided duals evaluates the inner pair and
then the outer pair. -/
theorem tensor_right_evaluation' (D₁ : TwoSidedDualB Z₁ W₁) (D₂ : TwoSidedDualB Z₂ W₂) :
    (D₁.tensor D₂).right.evaluation' =
      𝟙 _ ⊗≫ W₂ ◁ (D₁.right.evaluation' ▷ Z₂) ⊗≫ D₂.right.evaluation' :=
  rfl

/-- The left evaluation of a tensor product of two-sided duals evaluates the inner pair and
then the outer pair. -/
theorem tensor_left_evaluation' (D₁ : TwoSidedDualB Z₁ W₁) (D₂ : TwoSidedDualB Z₂ W₂) :
    (D₁.tensor D₂).left.evaluation' =
      𝟙 _ ⊗≫ Z₁ ◁ (D₂.left.evaluation' ▷ W₁) ⊗≫ D₁.left.evaluation' :=
  rfl

/-- Whiskering a balanced morphism on the right is balanced for the tensor duals. -/
theorem Balanced.whiskerRight {f : Z₁ ⟶ Z₂} {g : W₂ ⟶ W₁} (h : D₁.Balanced D₂ f g)
    (D : TwoSidedDualB Z W) : (D₁.tensor D).Balanced (D₂.tensor D) (f ▷ Z) (W ◁ g) := by
  constructor
  · rw [tensor_right_evaluation', tensor_right_evaluation']
    calc
      _ = 𝟙 _ ⊗≫ W ◁ ((g ▷ Z₁ ≫ D₁.right.evaluation') ▷ Z) ⊗≫ D.right.evaluation' := by
        monoidal
      _ = 𝟙 _ ⊗≫ W ◁ ((W₂ ◁ f ≫ D₂.right.evaluation') ▷ Z) ⊗≫ D.right.evaluation' := by
        rw [h.1]
      _ = _ := by monoidal
  · rw [tensor_left_evaluation', tensor_left_evaluation']
    calc
      _ = 𝟙 _ ⊗≫ (f ▷ ((Z ⊗ W) ⊗ W₂) ≫ Z₂ ◁ (D.left.evaluation' ▷ W₂)) ⊗≫
            D₂.left.evaluation' := by
        monoidal
      _ = 𝟙 _ ⊗≫ (Z₁ ◁ (D.left.evaluation' ▷ W₂) ≫ f ▷ (𝟙_ C ⊗ W₂)) ⊗≫
            D₂.left.evaluation' := by
        rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ Z₁ ◁ (D.left.evaluation' ▷ W₂) ⊗≫ (f ▷ W₂ ≫ D₂.left.evaluation') := by
        monoidal
      _ = 𝟙 _ ⊗≫ Z₁ ◁ (D.left.evaluation' ▷ W₂) ⊗≫ (Z₁ ◁ g ≫ D₁.left.evaluation') := by
        rw [h.2]
      _ = 𝟙 _ ⊗≫ Z₁ ◁ (D.left.evaluation' ▷ W₂ ≫ 𝟙_ C ◁ g) ⊗≫ D₁.left.evaluation' := by
        monoidal
      _ = 𝟙 _ ⊗≫ Z₁ ◁ ((Z ⊗ W) ◁ g ≫ D.left.evaluation' ▷ W₁) ⊗≫ D₁.left.evaluation' := by
        rw [whisker_exchange]
      _ = _ := by monoidal

/-- Whiskering a balanced morphism on the left is balanced for the tensor duals. -/
theorem Balanced.whiskerLeft (D : TwoSidedDualB Z W) {f : Z₁ ⟶ Z₂} {g : W₂ ⟶ W₁}
    (h : D₁.Balanced D₂ f g) : (D.tensor D₁).Balanced (D.tensor D₂) (Z ◁ f) (g ▷ W) := by
  constructor
  · rw [tensor_right_evaluation', tensor_right_evaluation']
    calc
      _ = 𝟙 _ ⊗≫ (g ▷ ((W ⊗ Z) ⊗ Z₁) ≫ W₁ ◁ (D.right.evaluation' ▷ Z₁)) ⊗≫
            D₁.right.evaluation' := by
        monoidal
      _ = 𝟙 _ ⊗≫ (W₂ ◁ (D.right.evaluation' ▷ Z₁) ≫ g ▷ (𝟙_ C ⊗ Z₁)) ⊗≫
            D₁.right.evaluation' := by
        rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ W₂ ◁ (D.right.evaluation' ▷ Z₁) ⊗≫ (g ▷ Z₁ ≫ D₁.right.evaluation') := by
        monoidal
      _ = 𝟙 _ ⊗≫ W₂ ◁ (D.right.evaluation' ▷ Z₁) ⊗≫ (W₂ ◁ f ≫ D₂.right.evaluation') := by
        rw [h.1]
      _ = 𝟙 _ ⊗≫ W₂ ◁ (D.right.evaluation' ▷ Z₁ ≫ 𝟙_ C ◁ f) ⊗≫ D₂.right.evaluation' := by
        monoidal
      _ = 𝟙 _ ⊗≫ W₂ ◁ ((W ⊗ Z) ◁ f ≫ D.right.evaluation' ▷ Z₂) ⊗≫ D₂.right.evaluation' := by
        rw [whisker_exchange]
      _ = _ := by monoidal
  · rw [tensor_left_evaluation', tensor_left_evaluation']
    calc
      _ = 𝟙 _ ⊗≫ Z ◁ ((f ▷ W₂ ≫ D₂.left.evaluation') ▷ W) ⊗≫ D.left.evaluation' := by
        monoidal
      _ = 𝟙 _ ⊗≫ Z ◁ ((Z₁ ◁ g ≫ D₁.left.evaluation') ▷ W) ⊗≫ D.left.evaluation' := by
        rw [h.2]
      _ = _ := by monoidal

end Tensor

section Decomposition

variable [Preadditive C] [MonoidalPreadditive C] {J : Type*} [Fintype J] {Zc Wc : J → C}
  (d : ∀ i, TwoSidedDualB (Zc i) (Wc i)) (ι : ∀ i, Zc i ⟶ Z) (π : ∀ i, Z ⟶ Zc i)
  (ι' : ∀ i, Wc i ⟶ W) (π' : ∀ i, W ⟶ Wc i) (h₁ : ∀ i, ι i ≫ π i = 𝟙 (Zc i))
  (h₂ : ∀ i j, i ≠ j → ι i ≫ π j = 0) (h₃ : ∑ i, π i ≫ ι i = 𝟙 Z)
  (h₁' : ∀ i, ι' i ≫ π' i = 𝟙 (Wc i)) (h₂' : ∀ i j, i ≠ j → ι' i ≫ π' j = 0)
  (h₃' : ∑ i, π' i ≫ ι' i = 𝟙 W)

/-- The direct sum of two-sided duals: if `Z` is the direct sum of the objects `Zc i` and `W`
is the direct sum of the objects `Wc i`, and `Wc i` is a two-sided dual of `Zc i` for every `i`,
then `W` is a two-sided dual of `Z`. -/
def ofDecomposition : TwoSidedDualB Z W where
  right := @exactPairingOfDecomposition C _ _ _ _ J _ Zc Wc (fun i => (d i).right) Z W ι π ι' π'
    h₁ h₂ h₃ h₁' h₂' h₃'
  left := @exactPairingOfDecomposition C _ _ _ _ J _ Wc Zc (fun i => (d i).left) W Z ι' π' ι π
    h₁' h₂' h₃' h₁ h₂ h₃

/-- The right evaluation of a direct sum of two-sided duals is the sum of the evaluations of
the summands, after the projections. -/
theorem ofDecomposition_right_evaluation' :
    (ofDecomposition d ι π ι' π' h₁ h₂ h₃ h₁' h₂' h₃').right.evaluation' =
      ∑ i, π' i ▷ Z ≫ Wc i ◁ π i ≫ (d i).right.evaluation' :=
  rfl

/-- The left evaluation of a direct sum of two-sided duals is the sum of the evaluations of
the summands, after the projections. -/
theorem ofDecomposition_left_evaluation' :
    (ofDecomposition d ι π ι' π' h₁ h₂ h₃ h₁' h₂' h₃').left.evaluation' =
      ∑ i, π i ▷ W ≫ Zc i ◁ π' i ≫ (d i).left.evaluation' :=
  rfl

/-- The right coevaluation of a direct sum of two-sided duals is the sum of the coevaluations
of the summands, followed by the inclusions. -/
theorem ofDecomposition_right_coevaluation' :
    (ofDecomposition d ι π ι' π' h₁ h₂ h₃ h₁' h₂' h₃').right.coevaluation' =
      ∑ i, (d i).right.coevaluation' ≫ ι i ▷ Wc i ≫ Z ◁ ι' i :=
  rfl

/-- The left coevaluation of a direct sum of two-sided duals is the sum of the coevaluations
of the summands, followed by the inclusions. -/
theorem ofDecomposition_left_coevaluation' :
    (ofDecomposition d ι π ι' π' h₁ h₂ h₃ h₁' h₂' h₃').left.coevaluation' =
      ∑ i, (d i).left.coevaluation' ≫ ι' i ▷ Zc i ≫ W ◁ ι i :=
  rfl

/-- The inclusion of a summand into a direct sum of two-sided duals is balanced by the
projection of the duals. -/
theorem balanced_ι (m : J) :
    (d m).Balanced (ofDecomposition d ι π ι' π' h₁ h₂ h₃ h₁' h₂' h₃') (ι m) (π' m) := by
  constructor
  · rw [ofDecomposition_right_evaluation', Preadditive.comp_sum, Finset.sum_eq_single m]
    · rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, h₁ m,
        MonoidalCategory.whiskerLeft_id, Category.id_comp]
    · intro i _ hi
      rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, h₂ m i (Ne.symm hi)]
      simp
    · intro hm
      exact absurd (Finset.mem_univ m) hm
  · rw [ofDecomposition_left_evaluation', Preadditive.comp_sum, Finset.sum_eq_single m]
    · rw [← comp_whiskerRight_assoc, h₁ m, id_whiskerRight, Category.id_comp]
    · intro i _ hi
      rw [← comp_whiskerRight_assoc, h₂ m i (Ne.symm hi)]
      simp
    · intro hm
      exact absurd (Finset.mem_univ m) hm

/-- The projection of a direct sum of two-sided duals onto a summand is balanced by the
inclusion of the duals. -/
theorem balanced_π (m : J) :
    (ofDecomposition d ι π ι' π' h₁ h₂ h₃ h₁' h₂' h₃').Balanced (d m) (π m) (ι' m) := by
  constructor
  · rw [ofDecomposition_right_evaluation', Preadditive.comp_sum, Finset.sum_eq_single m]
    · rw [← comp_whiskerRight_assoc, h₁' m, id_whiskerRight, Category.id_comp]
    · intro i _ hi
      rw [← comp_whiskerRight_assoc, h₂' m i (Ne.symm hi)]
      simp
    · intro hm
      exact absurd (Finset.mem_univ m) hm
  · rw [ofDecomposition_left_evaluation', Preadditive.comp_sum, Finset.sum_eq_single m]
    · rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, h₁' m,
        MonoidalCategory.whiskerLeft_id, Category.id_comp]
    · intro i _ hi
      rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
        h₂' m i (Ne.symm hi)]
      simp
    · intro hm
      exact absurd (Finset.mem_univ m) hm

/-- Every morphism out of a direct sum of two-sided duals is balanced as soon as every morphism
out of a summand is. -/
theorem exists_balanced_of_decomposition_left (D₂ : TwoSidedDualB Z₂ W₂)
    (hs : ∀ i (φ : Zc i ⟶ Z₂), ∃ ψ, (d i).Balanced D₂ φ ψ) (f : Z ⟶ Z₂) :
    ∃ g, (ofDecomposition d ι π ι' π' h₁ h₂ h₃ h₁' h₂' h₃').Balanced D₂ f g := by
  have hf : f = ∑ i, π i ≫ ι i ≫ f := by
    simp only [← Category.assoc, ← Preadditive.sum_comp, h₃, Category.id_comp]
  choose ψ hψ using fun i => hs i (ι i ≫ f)
  refine ⟨∑ i, ψ i ≫ ι' i, ?_⟩
  rw [hf]
  exact Balanced.sum _ fun i _ => (balanced_π d ι π ι' π' h₁ h₂ h₃ h₁' h₂' h₃' i).comp (hψ i)

/-- Every morphism into a direct sum of two-sided duals is balanced as soon as every morphism
into a summand is. -/
theorem exists_balanced_of_decomposition_right (D₁ : TwoSidedDualB Z₁ W₁)
    (hs : ∀ i (φ : Z₁ ⟶ Zc i), ∃ ψ, D₁.Balanced (d i) φ ψ) (f : Z₁ ⟶ Z) :
    ∃ g, D₁.Balanced (ofDecomposition d ι π ι' π' h₁ h₂ h₃ h₁' h₂' h₃') f g := by
  have hf : f = ∑ i, (f ≫ π i) ≫ ι i := by
    simp only [Category.assoc, ← Preadditive.comp_sum, h₃, Category.comp_id]
  choose ψ hψ using fun i => hs i (f ≫ π i)
  refine ⟨∑ i, π' i ≫ ψ i, ?_⟩
  rw [hf]
  exact Balanced.sum _ fun i _ => (hψ i).comp (balanced_ι d ι π ι' π' h₁ h₂ h₃ h₁' h₂' h₃' i)

/-- The loop of a direct sum of two-sided duals that is closed with the coevaluation of the
right pairing and the evaluation of the left pairing is the sum of the loops of the
summands. -/
theorem ofDecomposition_right_coevaluation_comp_left_evaluation (f : Z ⟶ Z) :
    (ofDecomposition d ι π ι' π' h₁ h₂ h₃ h₁' h₂' h₃').right.coevaluation' ≫ f ▷ W ≫
        (ofDecomposition d ι π ι' π' h₁ h₂ h₃ h₁' h₂' h₃').left.evaluation' =
      ∑ i, (d i).right.coevaluation' ≫ (ι i ≫ f ≫ π i) ▷ Wc i ≫ (d i).left.evaluation' := by
  rw [ofDecomposition_right_coevaluation', ofDecomposition_left_evaluation',
    Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.comp_sum, Preadditive.comp_sum, Finset.sum_eq_single i]
  · simp only [Category.assoc, comp_whiskerRight]
    rw [whisker_exchange_assoc f (ι' i), whisker_exchange_assoc (π i) (ι' i),
      ← MonoidalCategory.whiskerLeft_comp_assoc, h₁' i, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
  · intro j _ hj
    simp only [Category.assoc]
    rw [whisker_exchange_assoc f (ι' i), whisker_exchange_assoc (π j) (ι' i),
      ← MonoidalCategory.whiskerLeft_comp_assoc, h₂' i j (Ne.symm hj)]
    simp
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- The loop of a direct sum of two-sided duals that is closed with the coevaluation of the
left pairing and the evaluation of the right pairing is the sum of the loops of the
summands. -/
theorem ofDecomposition_left_coevaluation_comp_right_evaluation (f : Z ⟶ Z) :
    (ofDecomposition d ι π ι' π' h₁ h₂ h₃ h₁' h₂' h₃').left.coevaluation' ≫ W ◁ f ≫
        (ofDecomposition d ι π ι' π' h₁ h₂ h₃ h₁' h₂' h₃').right.evaluation' =
      ∑ i, (d i).left.coevaluation' ≫ Wc i ◁ (ι i ≫ f ≫ π i) ≫ (d i).right.evaluation' := by
  rw [ofDecomposition_left_coevaluation', ofDecomposition_right_evaluation',
    Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.comp_sum, Preadditive.comp_sum, Finset.sum_eq_single i]
  · simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
    rw [whisker_exchange_assoc (π' i) f, whisker_exchange_assoc (π' i) (ι i),
      ← comp_whiskerRight_assoc, h₁' i, id_whiskerRight, Category.id_comp]
  · intro j _ hj
    simp only [Category.assoc]
    rw [whisker_exchange_assoc (π' j) f, whisker_exchange_assoc (π' j) (ι i),
      ← comp_whiskerRight_assoc, h₂' i j (Ne.symm hj)]
    simp
  · intro hi
    exact absurd (Finset.mem_univ i) hi

end Decomposition

section Pivotal

variable [RightRigidCategory C] (p : ∀ X : C, ExactPairing (Xᘁ : C) X)

/-- The chosen right dual of an object of a right rigid category as a two-sided dual, for a
pairing `p X` that makes it a left dual as well. -/
def ofRightDual (X : C) : TwoSidedDualB X (Xᘁ : C) :=
  ⟨HasRightDual.exact, p X⟩

/-- A morphism that balances `f` for the chosen right duals is the right mate of `f`. -/
theorem Balanced.eq_rightAdjointMate {X Y : C} {f : X ⟶ Y} {g : (Yᘁ : C) ⟶ (Xᘁ : C)}
    (h : (ofRightDual p X).Balanced (ofRightDual p Y) f g) : g = fᘁ :=
  PivotalCategoryB.eq_of_whiskerRight_comp_evaluation_eq (B := X) (B' := (Xᘁ : C))
    (h.1.trans (rightAdjointMate_comp_evaluation f).symm)

/-- When every morphism is balanced for left-duality pairings on the chosen right duals, every
morphism slides through the evaluations of the pairings as its right mate. -/
theorem whiskerRight_comp_evaluation_of_balanced
    (hb : ∀ {X Y : C} (f : X ⟶ Y), ∃ g, (ofRightDual p X).Balanced (ofRightDual p Y) f g)
    {X Y : C} (f : X ⟶ Y) :
    f ▷ (Yᘁ : C) ≫ @ExactPairing.evaluation _ _ _ (Yᘁ : C) Y (p Y) =
      X ◁ fᘁ ≫ @ExactPairing.evaluation _ _ _ (Xᘁ : C) X (p X) := by
  obtain ⟨g, hg⟩ := hb f
  have hgf := hg.eq_rightAdjointMate
  subst hgf
  exact hg.2

/-- When the identity of `X ⊗ Y` is balanced from the chosen dual of `X ⊗ Y` to the tensor
product of the chosen duals, the left-duality pairing of `X ⊗ Y` is the tensor product of the
pairings of `Y` and `X` under the canonical isomorphism `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ`. -/
theorem whiskerLeft_rightDualTensorIso_inv_comp_evaluation_of_balanced (X Y : C)
    (ht : ∃ g, (ofRightDual p (X ⊗ Y)).Balanced
      ((ofRightDual p X).tensor (ofRightDual p Y)) (𝟙 (X ⊗ Y)) g) :
    (X ⊗ Y) ◁ (rightDualTensorIso X Y).inv ≫
        @ExactPairing.evaluation _ _ _ ((X ⊗ Y)ᘁ : C) (X ⊗ Y) (p (X ⊗ Y)) =
      @ExactPairing.evaluation _ _ _ ((Yᘁ : C) ⊗ (Xᘁ : C)) (X ⊗ Y)
        (@ExactPairing.tensor _ _ _ (Yᘁ : C) (Xᘁ : C) Y X (p Y) (p X)) := by
  obtain ⟨g, hg⟩ := ht
  have e1 : (rightDualTensorIso X Y).inv ▷ (X ⊗ Y) ≫ ε_ (X ⊗ Y) ((X ⊗ Y)ᘁ : C) =
      ((ofRightDual p X).tensor (ofRightDual p Y)).right.evaluation' :=
    PivotalCategoryB.rightDualIso_hom_whiskerRight_evaluation
      ((ofRightDual p X).tensor (ofRightDual p Y)).right HasRightDual.exact
  have e2 : g ▷ (X ⊗ Y) ≫ ε_ (X ⊗ Y) ((X ⊗ Y)ᘁ : C) =
      ((ofRightDual p X).tensor (ofRightDual p Y)).right.evaluation' := by
    have := hg.1
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp] at this
    exact this
  have hgT : g = (rightDualTensorIso X Y).inv :=
    PivotalCategoryB.eq_of_whiskerRight_comp_evaluation_eq (B := X ⊗ Y)
      (B' := ((X ⊗ Y)ᘁ : C)) (e2.trans e1.symm)
  subst hgT
  have := hg.2
  rw [id_whiskerRight, Category.id_comp] at this
  exact this.symm

variable (hb : ∀ {X Y : C} (f : X ⟶ Y), ∃ g, (ofRightDual p X).Balanced (ofRightDual p Y) f g)
  (ht : ∀ X Y : C, ∃ g, (ofRightDual p (X ⊗ Y)).Balanced
    ((ofRightDual p X).tensor (ofRightDual p Y)) (𝟙 (X ⊗ Y)) g)

/-- Left-duality pairings on the chosen right duals of a right rigid category form a pivotal
structure when every morphism is balanced for them and the identity of every tensor product
`X ⊗ Y` is balanced from the chosen dual of `X ⊗ Y` to the tensor product of the chosen duals
of `Y` and `X`. -/
@[instance_reducible]
def pivotalCategoryOfBalanced : PivotalCategoryB C :=
  PivotalCategoryB.ofLeftDualPairings p (whiskerRight_comp_evaluation_of_balanced p hb)
    (fun X Y => whiskerLeft_rightDualTensorIso_inv_comp_evaluation_of_balanced p X Y (ht X Y))

/-- The right trace for the pivotal structure of balanced left-duality pairings closes the
loop with the coevaluation of the right dual and the evaluation of the given pairing. -/
theorem rightTrace_pivotalCategoryOfBalanced {X : C} (f : X ⟶ X) :
    @PivotalCategoryB.rightTrace C _ _ _ (pivotalCategoryOfBalanced p hb ht) X f =
      (ofRightDual p X).right.coevaluation' ≫ f ▷ (Xᘁ : C) ≫
        (ofRightDual p X).left.evaluation' :=
  PivotalCategoryB.rightTrace_ofLeftDualPairings p (whiskerRight_comp_evaluation_of_balanced p hb)
    (fun X Y => whiskerLeft_rightDualTensorIso_inv_comp_evaluation_of_balanced p X Y (ht X Y)) f

/-- The left trace for the pivotal structure of balanced left-duality pairings closes the
loop with the coevaluation of the given pairing and the evaluation of the right dual. -/
theorem leftTrace_pivotalCategoryOfBalanced {X : C} (f : X ⟶ X) :
    @PivotalCategoryB.leftTrace C _ _ _ (pivotalCategoryOfBalanced p hb ht) X f =
      (ofRightDual p X).left.coevaluation' ≫ (Xᘁ : C) ◁ f ≫
        (ofRightDual p X).right.evaluation' :=
  PivotalCategoryB.leftTrace_ofLeftDualPairings p (whiskerRight_comp_evaluation_of_balanced p hb)
    (fun X Y => whiskerLeft_rightDualTensorIso_inv_comp_evaluation_of_balanced p X Y (ht X Y)) f

end Pivotal

end TwoSidedDualB

end CategoryTheory
