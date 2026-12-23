import Canon.AlgebraicTopology.Spectrum.Completion
import Mathlib.Algebra.Module.Presentation.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.GroupTheory.Torsion

universe w w₀ w₁ v u

open CategoryTheory Limits MonoidalCategory Opposite

namespace CategoryTheory.Pretriangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]

def IsMooreSpectrum (HZ X : C) : Prop :=
  (∀ k : ℤ, k < 0 → Subsingleton ((𝟙_ C)⟦k⟧ ⟶ X)) ∧
    ∀ k : ℤ, k ≠ 0 → Subsingleton ((𝟙_ C)⟦k⟧ ⟶ HZ ⊗ X)

structure MooreSpectrumFor (HZ : C) (A : Type w) [AddCommGroup A] where
  obj : C
  isMooreSpectrum : IsMooreSpectrum HZ obj
  homologyZero : (𝟙_ C ⟶ HZ ⊗ obj) ≃+ A

structure FreePresentationMooreSpectrum {A : Type w} [AddCommGroup A]
    (P : Module.Presentation.{w₀, w₁} ℤ A) (hP : Function.Injective P.map)
    [HasCoproduct fun _ : P.R => 𝟙_ C] [HasCoproduct fun _ : P.G => 𝟙_ C] where
  realization : ∐ (fun _ : P.R => 𝟙_ C) ⟶ ∐ (fun _ : P.G => 𝟙_ C)
  ι_realization (r : P.R) : Sigma.ι (fun _ : P.R => 𝟙_ C) r ≫ realization =
    (P.relation r).sum fun g n => n • Sigma.ι (fun _ : P.G => 𝟙_ C) g
  obj : C
  incl : ∐ (fun _ : P.G => 𝟙_ C) ⟶ obj
  bdry : obj ⟶ (∐ fun _ : P.R => 𝟙_ C)⟦(1 : ℤ)⟧
  distinguished : Triangle.mk realization incl bdry ∈ distTriang C

variable {HZ : C} {A : Type w} [AddCommGroup A]

noncomputable def homologyWithCoefficients (E : C) (M : MooreSpectrumFor HZ A) (k : ℤ) :
    C ⥤ AddCommGrpCat.{v} :=
  tensorLeft (E ⊗ M.obj) ⋙ preadditiveCoyoneda.obj (op ((𝟙_ C)⟦k⟧))

noncomputable def cohomologyWithCoefficients (E : C) (M : MooreSpectrumFor HZ A) (k : ℤ) :
    Cᵒᵖ ⥤ AddCommGrpCat.{v} :=
  preadditiveYoneda.obj ((E ⊗ M.obj)⟦k⟧)

variable (HZ) in
abbrev PrueferMooreSpectrum (p : ℕ) [Fact p.Prime] : Type _ :=
  MooreSpectrumFor HZ (AddCommGroup.primaryComponent (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) p)

end CategoryTheory.Pretriangulated
