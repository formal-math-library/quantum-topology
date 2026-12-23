import Canon.Lemmas.Algebra.Homology.Totalisation
import Mathlib.Algebra.Homology.TotalComplexShift

/-!
# Totalisations and shifts of the values

Shifting the values of a complex-valued functor shifts its totalisation. So criteria for
functors with values having homology in degree `0` apply to any one degree.

## Main results

* `HomologicalComplex₂.totalisationShiftIso`
-/

noncomputable section

open CategoryTheory Limits ComplexShape

universe v u v' u'

namespace HomologicalComplex₂

variable {A : Type u'} [Category.{v'} A] [Preadditive A] {B : Type u} [Category.{v} B]
  [Preadditive B] [∀ K : HomologicalComplex₂ B (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  (Φ : A ⥤ CochainComplex B ℤ) [Φ.PreservesZeroMorphisms] (n : ℤ)
  [(Φ ⋙ shiftFunctor (CochainComplex B ℤ) n).PreservesZeroMorphisms]

/-- Shifting the values shifts the totalisation. -/
def totalisationShiftIso :
    totalisation (Φ ⋙ shiftFunctor (CochainComplex B ℤ) n) ≅
      totalisation Φ ⋙ shiftFunctor (CochainComplex B ℤ) n :=
  NatIso.ofComponents (fun K => totalShift₂Iso ((Φ.mapHomologicalComplex _).obj K) n)
    fun φ => totalShift₂Iso_hom_naturality ((Φ.mapHomologicalComplex _).map φ) n

end HomologicalComplex₂
