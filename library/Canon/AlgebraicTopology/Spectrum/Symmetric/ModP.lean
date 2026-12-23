import Canon.AlgebraicTopology.Spectrum.Completion
import Mathlib.CategoryTheory.Shift.CommShift


universe v u

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory.Pretriangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  {p : ℕ} [Fact p.Prime]

namespace MooreSpectrum

def adamsPeriod (p : ℕ) : ℕ :=
  if p = 2 then 8 else 2 * p - 2

abbrev modPHomotopy (M : MooreSpectrum C p 1) (X : C) (k : ℤ) : Type v :=
  (𝟙_ C)⟦k⟧ ⟶ M.obj ⊗ X

def v1Mul (M : MooreSpectrum C p 1) (X : C) [(tensorRight X).CommShift ℤ] {q : ℤ}
    (v : M.obj⟦q⟧ ⟶ M.obj) (k l : ℤ) (h : k + q = l) :
    ((𝟙_ C)⟦k⟧ ⟶ M.obj ⊗ X) →+ ((𝟙_ C)⟦l⟧ ⟶ M.obj ⊗ X) where
  toFun a := (shiftFunctorAdd' C k q l h).hom.app (𝟙_ C) ≫ a⟦q⟧' ≫
    ((tensorRight X).commShiftIso q).inv.app M.obj ≫ v ▷ X
  map_zero' := by simp
  map_add' a b := by simp [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]

end MooreSpectrum

variable (C) in
structure AdamsSelfMap (p : ℕ) [Fact p.Prime] (E : C) where
  moore : MooreSpectrum C p 1
  v : moore.obj⟦(MooreSpectrum.adamsPeriod p : ℤ)⟧ ⟶ moore.obj
  homology_bijective (n : ℤ) :
    Function.Bijective fun a : (𝟙_ C)⟦n⟧ ⟶ E ⊗ moore.obj⟦(MooreSpectrum.adamsPeriod p : ℤ)⟧ =>
      a ≫ E ◁ v

def AdamsSelfMap.IsV1Periodic {E : C} (A : AdamsSelfMap C p E) (X : C)
    [(tensorRight X).CommShift ℤ] : Prop :=
  ∀ k : ℤ, Function.Bijective
    (A.moore.v1Mul X A.v k (k + MooreSpectrum.adamsPeriod p) rfl)

end CategoryTheory.Pretriangulated
