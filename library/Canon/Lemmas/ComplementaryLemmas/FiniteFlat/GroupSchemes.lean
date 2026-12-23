import Canon.Lemmas.ComplementaryLemmas.FiniteFlat.BaseChange
import Canon.Lemmas.ComplementaryLemmas.FiniteFlat.Ordinary
import Canon.Lemmas.ComplementaryLemmas.Spectral.Pi0Localization
import Canon.Lemmas.ComplementaryLemmas.Spectral.SchemesOver
import Canon.Lemmas.InfinityCat.LocalizationDescent
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.NerveFullSubcategory
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.NerveGroups
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.StrictGroup
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Spectra of finitely generated projective algebras over a commutative ring

## Main definitions

* `ComplementaryLemmas.FiniteFlat.projectiveSpectra`: spectra of finitely generated projective algebras.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet ComplementaryLemmas.Spectral
open ComplementaryLemmas.NerveMonoids

noncomputable section

namespace ComplementaryLemmas.FiniteFlat

section Products

variable (R : CommRingCat.{u})

/-- The spectra of the finitely generated projective algebras over a commutative ring. -/
def projectiveSpectra : ObjectProperty (Over (AlgebraicGeometry.Spec R)) := fun X ↦
  ∃ S : CommAlgCat.{u} R, Module.Finite R S ∧ Module.Projective R S ∧
    Nonempty ((AlgebraicGeometry.algSpec R).obj (op S) ≅ X)

instance : (projectiveSpectra R).IsClosedUnderLimitsOfShape (Discrete.{0} PEmpty) where
  limitsOfShape_le := fun X ⟨p⟩ ↦ by
    have h : IsTerminal ((AlgebraicGeometry.algSpec R).obj (op (CommAlgCat.of R R))) :=
      CommAlgCat.isInitialSelf.op.isTerminalObj (AlgebraicGeometry.algSpec R) _
    exact ⟨.of R R, inferInstance, inferInstance,
      ⟨IsLimit.conePointsIsoOfNatIso h p.isLimit (Discrete.natIso fun i ↦ i.as.elim)⟩⟩

instance : (projectiveSpectra R).IsClosedUnderBinaryProducts where
  limitsOfShape_le := fun X ⟨p⟩ ↦ by
    obtain ⟨S, _, _, ⟨e⟩⟩ := p.prop_diag_obj ⟨.left⟩
    obtain ⟨T, _, _, ⟨f⟩⟩ := p.prop_diag_obj ⟨.right⟩
    have h := mapIsLimitOfPreservesOfIsLimit (AlgebraicGeometry.algSpec R) _ _
      (BinaryCofan.IsColimit.op (CommAlgCat.binaryCofanIsColimit S T))
    exact ⟨.of R (TensorProduct R S T), inferInstance, inferInstance,
      ⟨IsLimit.conePointsIsoOfNatIso h p.isLimit (mapPairIso e f)⟩⟩

instance : (projectiveSpectra R).IsClosedUnderFiniteProducts :=
  .mk'

end Products

end ComplementaryLemmas.FiniteFlat
