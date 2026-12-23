import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.Existence
import Canon.DerivedGeometry.PerfectStack
import Canon.Lemmas.DerivedGeometry.IntegralTransform.MonoidalPullback
import Canon.Lemmas.InfinityCat.ForgetConservative

/-!
# The exterior product of sheaves on a fibre product

Pullbacks of sheaves along the two projections of a fibre product, the second taken to the path
replacement, are monoidal functors that agree on the base.  So they have an exterior product,
unique up to natural equivalence.

The module family is assumed to be a coCartesian family.

## Main results

* `DerivedGeometry.Prestack.fibreProduct.exists_isExteriorProduct`
* `DerivedGeometry.Prestack.fibreProduct.areNaturallyEquivalent_of_isExteriorProduct`
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat

namespace DerivedGeometry.Prestack.fibreProduct

variable {k : Type u} [CommRing k] [Algebra ℚ k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k)) {X₁ X₂ Y : Prestack k} (f : X₁ ⟶ Y)
  (g : X₂ ⟶ Y)

include hq

/-- An exterior product of the sheaves on the factors of a fibre product exists. -/
theorem exists_isExteriorProduct :
    ∃ P : functorBar (associativeMonoidal (qcohProj X₁))
          (associativeMonoidal (qcohProj (pathReplacement g)))
          (monoidalPullback f) (monoidalPullback (pathReplacement.proj g)) ⟶
        (deltaUnderlying 1 (associativeMonoidal (qcohProj (fibreProduct f g))) : SSet.{u + 1}),
      InfinityCat.IsExteriorProduct _ _ _ (monoidalPullback f)
        (monoidalPullback (pathReplacement.proj g)) (monoidalPullback (fibreProduct.fst f g))
        (monoidalPullback (fibreProduct.toPathReplacement f g))
        (associativeMonoidal (qcohProj Y)) P := by
  have := isSymmetricMonoidal_qcohProj hq (fibreProduct f g)
  refine InfinityCat.IsExteriorProduct.exists_exteriorProduct
    (isDeltaMonoidal_associativeMonoidal _) (isMonoidalFunctor_monoidalPullback hq f)
    (isMonoidalFunctor_monoidalPullback hq _) (isMonoidalFunctor_monoidalPullback hq _)
    (isMonoidalFunctor_monoidalPullback hq _) ?_
  rw [← monoidalPullback_comp, ← monoidalPullback_comp, toPathReplacement_proj]

/-- Any two exterior products are naturally equivalent. -/
theorem areNaturallyEquivalent_of_isExteriorProduct
    {P P' : functorBar (associativeMonoidal (qcohProj X₁))
          (associativeMonoidal (qcohProj (pathReplacement g)))
          (monoidalPullback f) (monoidalPullback (pathReplacement.proj g)) ⟶
        (deltaUnderlying 1 (associativeMonoidal (qcohProj (fibreProduct f g))) : SSet.{u + 1})}
    (hP : InfinityCat.IsExteriorProduct _ _ _ (monoidalPullback f)
        (monoidalPullback (pathReplacement.proj g)) (monoidalPullback (fibreProduct.fst f g))
        (monoidalPullback (fibreProduct.toPathReplacement f g))
        (associativeMonoidal (qcohProj Y)) P)
    (hP' : InfinityCat.IsExteriorProduct _ _ _ (monoidalPullback f)
        (monoidalPullback (pathReplacement.proj g)) (monoidalPullback (fibreProduct.fst f g))
        (monoidalPullback (fibreProduct.toPathReplacement f g))
        (associativeMonoidal (qcohProj Y)) P') : AreNaturallyEquivalent P P' :=
  have := isSymmetricMonoidal_qcohProj hq (fibreProduct f g)
  InfinityCat.IsExteriorProduct.areNaturallyEquivalent (isDeltaMonoidal_associativeMonoidal _)
    hP hP'

end DerivedGeometry.Prestack.fibreProduct
