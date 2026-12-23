import Canon.Lemmas.ComplementaryLemmas.DeformationTheory.AffineCotangent
import Canon.Lemmas.ComplementaryLemmas.DeformationTheory.BaseChange
import Canon.Lemmas.FurtherNotions.AffineLine.SpecLaft

/-!
# The deformation theory of affine prestacks

An affine prestack has a connective cotangent complex and is infinitesimally cohesive, so it has a
corepresentable connective deformation theory exactly when it is convergent.  The affine line is
convergent over every ring.

## Main results

* `ComplementaryLemmas.DeformationTheory.hasCorepresentableDeformationTheory_iff_isConvergent`
* `ComplementaryLemmas.DeformationTheory.hasCorepresentableDeformationTheory_affineLine`
* `ComplementaryLemmas.DeformationTheory.hasCorepresentableDeformationTheory_spec_polynomials`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat DerivedGeometry

noncomputable section

namespace ComplementaryLemmas.DeformationTheory

variable {k : Type u} [CommRing k] {Y : Prestack k} {a : Y.points _⦋0⦌}

/-- **An affine prestack has a corepresentable connective deformation theory** exactly when it is
convergent. -/
theorem hasCorepresentableDeformationTheory_iff_isConvergent (ha : IsStronglyInitial a) :
    HasCorepresentableDeformationTheory Y 0 ↔ Y.IsConvergent :=
  ⟨And.left, fun h => ⟨h, ⟨hasCotangentSpaces_of_isStronglyInitial ha,
    hasBaseChange_of_isStronglyInitial ha⟩, isInfinitesimallyCohesive_of_isStronglyInitial ha⟩⟩

variable (k)

/-- **The affine line has a corepresentable connective deformation theory**, over every ring. -/
theorem hasCorepresentableDeformationTheory_affineLine :
    HasCorepresentableDeformationTheory (FurtherNotions.affineLine k) 0 :=
  let ⟨_, hy⟩ := exists_isStronglyInitial_affineLine k
  (hasCorepresentableDeformationTheory_iff_isConvergent hy).2 (FurtherNotions.isConvergent_affineLine k)

/-- The spectrum of the polynomials in one variable has a corepresentable connective deformation
theory. -/
theorem hasCorepresentableDeformationTheory_spec_polynomials :
    HasCorepresentableDeformationTheory
      (Prestack.Spec (animatedAlgebras.ofAlgebra (k := k) (MvPolynomial (Fin 1) k))) 0 :=
  (hasCorepresentableDeformationTheory_iff_isConvergent (HomInitial.isStronglyInitial_identity _)).2
    (FurtherNotions.isLocallyAlmostOfFiniteType_spec_polynomials k).1

end ComplementaryLemmas.DeformationTheory

end
