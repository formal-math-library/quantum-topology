import Canon.CategoryTheory.Dagger.Pivotal
import Canon.CategoryTheory.Monoidal.Spherical.Basic
import Mathlib.Data.Complex.Basic


noncomputable section

namespace CategoryTheory

open MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

structure TwoSidedDual (X : C) where
  obj : C
  leftPairing : ExactPairing obj X
  rightPairing : ExactPairing X obj

section Dagger

variable [DaggerCategory C]

def ConjugateEquations {X Xbar : C} (r : 𝟙_ C ⟶ Xbar ⊗ X) (rbar : 𝟙_ C ⟶ X ⊗ Xbar) : Prop :=
  X ◁ r ≫ (α_ X Xbar X).inv ≫ rbar† ▷ X = (ρ_ X).hom ≫ (λ_ X).inv ∧
    Xbar ◁ rbar ≫ (α_ Xbar X Xbar).inv ≫ r† ▷ Xbar = (ρ_ Xbar).hom ≫ (λ_ Xbar).inv

def IsConjugate (X Xbar : C) : Prop :=
  ∃ (r : 𝟙_ C ⟶ Xbar ⊗ X) (rbar : 𝟙_ C ⟶ X ⊗ Xbar), ConjugateEquations r rbar

structure ConjugateSolution (X : C) where
  conj : C
  r : 𝟙_ C ⟶ conj ⊗ X
  rbar : 𝟙_ C ⟶ X ⊗ conj
  conjugateEquations : ConjugateEquations r rbar

variable (C) in
class HasConjugates : Prop where
  nonempty_conjugateSolution : ∀ X : C, Nonempty (ConjugateSolution X)

def ConjugateSolution.IsNormalized {X : C} (s : ConjugateSolution X) : Prop :=
  s.r ≫ s.r† = s.rbar ≫ s.rbar†

end Dagger

section Star

variable (C) [Preadditive C] [Linear ℂ C] [DaggerCategory C]

/-- The dagger of a dagger category over `ℂ` is additive and conjugate-homogeneous on each space
of morphisms. No compatibility with a tensor product is asked; the star operations that also
respect one are `TensorCat.StarOperation`. -/
class IsStarCategory : Prop where
  dagger_add : ∀ {X Y : C} (f g : X ⟶ Y), (f + g)† = f† + g†
  dagger_smul : ∀ {X Y : C} (c : ℂ) (f : X ⟶ Y), (c • f)† = star c • f†

class IsPositiveStar : Prop extends IsStarCategory C where
  eq_zero_of_comp_dagger_eq_zero : ∀ {X Y : C} (f : X ⟶ Y), f ≫ f† = 0 → f = 0

variable {C}

def IsIsometricDecomposition {X : C} {n : ℕ} {Y : Fin n → C} (w : ∀ i, Y i ⟶ X) : Prop :=
  (∀ i, w i ≫ (w i)† = 𝟙 (Y i)) ∧ (∀ i j, i ≠ j → w i ≫ (w j)† = 0) ∧
    ∑ i, (w i)† ≫ w i = 𝟙 X

def ConjugateSolution.IsStandard {X : C} (s : ConjugateSolution X) : Prop :=
  ∃ (n : ℕ) (Xi : Fin n → C) (sol : ∀ i, ConjugateSolution (Xi i)) (w : ∀ i, Xi i ⟶ X)
    (wbar : ∀ i, (sol i).conj ⟶ s.conj),
    (∀ i, Function.Bijective fun c : ℂ => c • 𝟙 (Xi i)) ∧ (∀ i, (sol i).IsNormalized) ∧
      IsIsometricDecomposition w ∧ IsIsometricDecomposition wbar ∧
        s.r = ∑ i, (sol i).r ≫ (wbar i ⊗ₘ w i)

end Star

section Pivotal

variable (C) [LeftRigidCategory C] [PivotalCategory C] (k : Type*) [Field k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

class IsNondegeneratePivotal : Prop where
  nondegenerate (X Y : C) : (PivotalCategory.tracePairing k X Y).Nondegenerate

end Pivotal

end CategoryTheory
