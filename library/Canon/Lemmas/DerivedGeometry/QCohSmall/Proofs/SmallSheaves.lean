import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.DerivedGeometry.QCohSmall.BasicCoverDescent
import Canon.Lemmas.DerivedGeometry.QCohSmall.Proofs.QCohSmall
import Canon.Lemmas.FurtherNotions.LocallyFiniteScheme.Proofs.AffineOpens

/-!
# Smallness of quasi-coherent sheaves

The dg algebras model the animated algebras and modules descend along covers by basic opens, so
quasi-coherent sheaves on a scheme almost of finite type have essentially small mapping spaces.

## Main results

* `DerivedGeometry.Prestack.hasSmallFillers_qcoh_of_isSchemeAlmostFiniteType`
-/

universe u

open CategoryTheory InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [Algebra ℚ k] {Z : Prestack k}

/-- **Quasi-coherent sheaves on a scheme almost of finite type have small fillers.** -/
theorem hasSmallFillers_qcoh_of_isSchemeAlmostFiniteType (hZ : IsSchemeAlmostFiniteType Z) :
    HasSmallFillers.{u} (QCoh Z : SSet.{u + 1}) :=
  have := algebraRat.charZero k
  hasSmallFillers_qcoh_of_sectionsOver (hasSmallFillers_sectionsOver_dgPoints
    (isEquivalence_toAnimated k) descends_unitArrows_toAnimated hZ.1.2 hZ.isAlmostFiniteType)

end DerivedGeometry.Prestack

end
