import Canon.AlgebraicTopology.AdamsSpectralSequence.Basic
import Canon.AlgebraicTopology.EllipticCohomology.TMF.AdamsSpectralSequence
import Canon.AlgebraicTopology.Spectrum.Completion


universe u v

open CategoryTheory Opposite MonoidalCategory Limits Pretriangulated
open scoped MonObj

noncomputable section

namespace SteenrodAlgebra.DualOdd

variable (p : ℕ) [Fact p.Prime]

inductive ProfileRel (h : ℕ → ℕ) (T : Set ℕ) : DualOdd p ℕ → DualOdd p ℕ → Prop
  | xi (i : ℕ) : ProfileRel h T (algebraMap (MvPolynomial ℕ (ZMod p)) _ (.X i ^ p ^ h i)) 0
  | tau (j : ℕ) : j ∉ T → ProfileRel h T (SteenrodAlgebra.DualOdd.tau p j) 0

abbrev ProfileQuotient (h : ℕ → ℕ) (T : Set ℕ) : Type := RingQuot (ProfileRel p h T)

abbrev reducedPowerQuotient (n : ℕ) : Type := ProfileQuotient p (fun i => n + 1 - i) ∅

abbrev exteriorQuotient (n : ℕ) : Type := ProfileQuotient p (fun _ => 0) {j | j ≤ n}

abbrev finiteQuotient (n : ℕ) : Type := ProfileQuotient p (fun i => n - i) {j | j ≤ n}

end SteenrodAlgebra.DualOdd

namespace CategoryTheory.Pretriangulated

variable (p : ℕ) [Fact p.Prime] (C : Type u) [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [MonoidalCategory C] [BraidedCategory C]

structure EilenbergMacLaneAlgebra [MonoidalPreadditive C] where
  obj : C
  [monObj : MonObj obj]
  [isCommMonObj : IsCommMonObj obj]
  homotopy_eq_zero : ∀ k : ℤ, k ≠ 0 → ∀ f : (𝟙_ C)⟦k⟧ ⟶ obj, f = 0
  homotopy_zero : ∀ f : 𝟙_ C ⟶ obj, ∃ m : ℕ, f = m • η[obj]
  p_smul_one : p • η[obj] = 0
  one_ne_zero : η[obj] ≠ 0

attribute [instance] EilenbergMacLaneAlgebra.monObj EilenbergMacLaneAlgebra.isCommMonObj

variable {p C} [MonoidalPreadditive C]

def EilenbergMacLaneAlgebra.moduleHomology (H : EilenbergMacLaneAlgebra p C) (X : C) (n : ℤ) :
    AddCommGrpCat.{v} :=
  AddCommGrpCat.of ((𝟙_ C)⟦n⟧ ⟶ H.obj ⊗ X)

def EilenbergMacLaneAlgebra.dualSteenrod (H : EilenbergMacLaneAlgebra p C) (n : ℤ) :
    AddCommGrpCat.{v} :=
  H.moduleHomology H.obj n

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

structure EilenbergMacLaneAlgebra.ModuleAdamsResolution (H : EilenbergMacLaneAlgebra p C) (X : C)
    extends AdamsResolution p H.obj X where
  unitH_eq : unitH = η[H.obj]

def EilenbergMacLaneAlgebra.ModuleAdamsResolution.page {H : EilenbergMacLaneAlgebra p C} {X : C}
    (A : H.ModuleAdamsResolution X) (r : ℕ+) (s t : ℤ) : AddCommGrpCat.{v} :=
  A.toAdamsResolution.page r s t

end CategoryTheory.Pretriangulated

namespace SteenrodAlgebra

scoped notation "Γ_*[" H "]" =>
  CategoryTheory.Pretriangulated.EilenbergMacLaneAlgebra.dualSteenrod H

scoped notation "Λ_*" => SteenrodAlgebra.DualOdd.reducedPowerQuotient 3 0

def exteriorOneGrading : ℤ → AddSubgroup (exteriorSubalgebra 3 1) :=
  cohomologicalGrading fun n => (homogeneous 3 n).comap (exteriorSubalgebra 3 1).val.toLinearMap

namespace SpectrumCohomology

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]

structure SmithTodaVOne (S : SpectrumCohomology.{u, v} 3 C) extends
    S.Realization (exteriorSubalgebra 3 1) (exteriorSubalgebra 3 1) exteriorOneGrading where
  moore : MooreSpectrum C 3 1
  v₁ : moore.obj⟦(4 : ℤ)⟧ ⟶ moore.obj
  incl : moore.obj ⟶ obj
  bdry : obj ⟶ moore.obj⟦(4 : ℤ)⟧⟦(1 : ℤ)⟧
  distinguished : Triangle.mk v₁ incl bdry ∈ distTriang C

end SpectrumCohomology

end SteenrodAlgebra

end
