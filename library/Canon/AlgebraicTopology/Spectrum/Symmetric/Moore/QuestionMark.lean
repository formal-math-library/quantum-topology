import Canon.AlgebraicTopology.Spectrum.Symmetric.Moore


universe w w₀ w₁ v u

open CategoryTheory Limits MonoidalCategory Opposite

namespace CategoryTheory.Pretriangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]

variable {HZ : C} {A : Type w} [AddCommGroup A]

structure QuestionMarkComplex (η : (𝟙_ C)⟦(1 : ℤ)⟧ ⟶ 𝟙_ C) (C₂ : MooreSpectrum C 2 1) where
  lift : (𝟙_ C)⟦(2 : ℤ)⟧ ⟶ C₂.obj
  lift_bdry : lift ≫ C₂.bdry = (shiftFunctorAdd' C 1 1 2 (by omega)).hom.app (𝟙_ C) ≫ η⟦(1 : ℤ)⟧'
  obj : C
  incl : C₂.obj ⟶ obj
  bdry : obj ⟶ ((𝟙_ C)⟦(2 : ℤ)⟧)⟦(1 : ℤ)⟧
  distinguished : Triangle.mk lift incl bdry ∈ distTriang C

structure HopfQuestionMarkComplex (η : (𝟙_ C)⟦(1 : ℤ)⟧ ⟶ 𝟙_ C) (C₂ : MooreSpectrum C 2 1)
    extends QuestionMarkComplex η C₂ where
  eta_ne_zero : η ≠ 0
  eta_generates : ∀ f : (𝟙_ C)⟦(1 : ℤ)⟧ ⟶ 𝟙_ C, ∃ n : ℤ, f = n • η

abbrev QuestionMarkComplex.dual [MonoidalClosed C] {η : (𝟙_ C)⟦(1 : ℤ)⟧ ⟶ 𝟙_ C}
    {C₂ : MooreSpectrum C 2 1} (Q : QuestionMarkComplex η C₂) : C :=
  (ihom Q.obj).obj ((𝟙_ C)⟦(3 : ℤ)⟧)

end CategoryTheory.Pretriangulated
