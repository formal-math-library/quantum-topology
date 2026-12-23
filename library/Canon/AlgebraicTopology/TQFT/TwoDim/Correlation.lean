import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.LinearAlgebra.Matrix.Rank

open CategoryTheory MonoidalCategory

noncomputable section

universe u₁ v₁

namespace CategoryTheory.MonoidalCategory.ConnectedSurface

variable {V : Type u₁} [Category.{v₁} V] [MonoidalCategory V]

def circles (X : V) : ℕ → V
  | 0 => 𝟙_ V
  | k + 1 => circles X k ⊗ X

variable {X : V}

def IsMergeComb (mul : X ⊗ X ⟶ X) : (k : ℕ) → (circles X (k + 1) ⟶ X) → Prop
  | 0, f => f = (λ_ X).hom
  | k + 1, f => ∃ g, IsMergeComb mul k g ∧ f = (g ▷ X) ≫ mul

def IsSplitComb (comul : X ⟶ X ⊗ X) : (k : ℕ) → (X ⟶ circles X (k + 1)) → Prop
  | 0, f => f = (λ_ X).inv
  | k + 1, f => ∃ g, IsSplitComb comul k g ∧ f = comul ≫ (g ▷ X)

def IsInPart (mul : X ⊗ X ⟶ X) (birth : 𝟙_ V ⟶ X) : (m : ℕ) → (circles X m ⟶ X) → Prop
  | 0, f => f = birth
  | m + 1, f => IsMergeComb mul m f

def IsOutPart (comul : X ⟶ X ⊗ X) (death : X ⟶ 𝟙_ V) : (n : ℕ) → (X ⟶ circles X n) → Prop
  | 0, f => f = death
  | n + 1, f => IsSplitComb comul n f

def IsHandles (mul : X ⊗ X ⟶ X) (comul : X ⟶ X ⊗ X) : ℕ → (X ⟶ X) → Prop
  | 0, f => f = 𝟙 X
  | g + 1, f => ∃ h : X ⟶ X, IsHandles mul comul g h ∧ f = h ≫ comul ≫ mul

def IsNormalForm (mul : X ⊗ X ⟶ X) (comul : X ⟶ X ⊗ X) (birth : 𝟙_ V ⟶ X) (death : X ⟶ 𝟙_ V)
    (m g n : ℕ) (f : circles X m ⟶ circles X n) : Prop :=
  ∃ a b c, IsInPart mul birth m a ∧ IsHandles mul comul g b ∧ IsOutPart comul death n c ∧
    f = a ≫ b ≫ c

end CategoryTheory.MonoidalCategory.ConnectedSurface

namespace Matrix

variable {K : Type*} [Field K] {n : Type*} [Fintype n]

def corank (B : Matrix n n K) : ℕ := Fintype.card n - B.rank

end Matrix
