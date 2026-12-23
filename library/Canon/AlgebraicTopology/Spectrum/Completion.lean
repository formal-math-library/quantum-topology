import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Triangulated.Pretriangulated


universe v u

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory.Pretriangulated

variable (C : Type u) [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]

structure MooreSpectrum (p : ℕ) [Fact p.Prime] (n : ℕ) where
  obj : C
  incl : 𝟙_ C ⟶ obj
  bdry : obj ⟶ (𝟙_ C)⟦(1 : ℤ)⟧
  distinguished : Triangle.mk (((p : ℤ) ^ n) • 𝟙 (𝟙_ C)) incl bdry ∈ distTriang C

variable {C}

abbrev MooreSpectrum.reduction {p : ℕ} [Fact p.Prime] {n : ℕ} (M : MooreSpectrum C p n) (X : C) :
    C :=
  X ⊗ M.obj

def FiniteTypeModP (p : ℕ) [Fact p.Prime] (X : C) : Prop :=
  ∀ (M : MooreSpectrum C p 1) (k : ℤ), Finite ((𝟙_ C)⟦k⟧ ⟶ M.reduction X)

variable (C) in
structure MooreTower (p : ℕ) [Fact p.Prime] where
  moore (n : ℕ) : MooreSpectrum C p n
  tower (n : ℕ) : (moore (n + 1)).obj ⟶ (moore n).obj
  incl_tower (n : ℕ) : (moore (n + 1)).incl ≫ tower n = (moore n).incl
  tower_bdry (n : ℕ) :
    tower n ≫ (moore n).bdry = (moore (n + 1)).bdry ≫ ((p : ℤ) • 𝟙 (𝟙_ C))⟦(1 : ℤ)⟧'

variable [HasProductsOfShape ℕ C]

noncomputable def MooreTower.towerShift {p : ℕ} [Fact p.Prime] (T : MooreTower C p) (X : C) :
    ∏ᶜ (fun n => X ⊗ (T.moore n).obj) ⟶ ∏ᶜ (fun n => X ⊗ (T.moore n).obj) :=
  Pi.lift fun n => Pi.π (fun n => X ⊗ (T.moore n).obj) (n + 1) ≫ X ◁ T.tower n

structure PCompletion {p : ℕ} [Fact p.Prime] (T : MooreTower C p) (X : C) where
  obj : C
  toProd : obj ⟶ ∏ᶜ fun n => X ⊗ (T.moore n).obj
  δ : (∏ᶜ fun n => X ⊗ (T.moore n).obj) ⟶ obj⟦(1 : ℤ)⟧
  distinguished : Triangle.mk toProd (𝟙 _ - T.towerShift X) δ ∈ distTriang C
  η : X ⟶ obj
  η_toProd : η ≫ toProd = Pi.lift fun n => (ρ_ X).inv ≫ X ◁ (T.moore n).incl

end CategoryTheory.Pretriangulated
