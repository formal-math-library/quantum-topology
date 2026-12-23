import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.Existence
import Canon.DerivedGeometry.FibreProductMap
import Canon.DerivedGeometry.IntegralTransform
import Canon.Lemmas.DerivedGeometry.SimplicialModules.MonoidalPullback
import Canon.Lemmas.InfinityCat.ForgetConservative

/-!
# The exterior product of sheaves on a fibre product, over any commutative ring

Pullbacks of sheaves along the two projections of a fibre product, the second taken to the path
replacement, are monoidal functors that agree on the base.  So they have an exterior product,
unique up to natural equivalence.

The family of modules over simplicial algebras is assumed to be a coCartesian family.

## Main results

* `DerivedGeometry.Prestack.exists_isExteriorProduct_qc`
* `DerivedGeometry.Prestack.areNaturallyEquivalent_of_isExteriorProduct`
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k))
  {X U Y : Prestack k} (f : X ⟶ Y) (g : U ⟶ Y)

include hq

/-- An exterior product of the sheaves on the factors of a fibre product exists. -/
theorem exists_isExteriorProduct_qc :
    ∃ P, InfinityCat.IsExteriorProduct (associativeMonoidal (qcProj X))
      (associativeMonoidal (qcProj (pathReplacement g)))
      (associativeMonoidal (qcProj (fibreProduct f g))) (qcMonoidalPullback f)
      (qcMonoidalPullback (pathReplacement.proj g)) (qcMonoidalPullback (fibreProduct.fst f g))
      (qcMonoidalPullback (fibreProduct.toPathReplacement f g))
      (associativeMonoidal (qcProj Y)) P := by
  have := isSymmetricMonoidal_qcProj hq (fibreProduct f g)
  refine InfinityCat.IsExteriorProduct.exists_exteriorProduct
    (isDeltaMonoidal_associativeMonoidal _) (isMonoidalFunctor_qcMonoidalPullback hq f)
    (isMonoidalFunctor_qcMonoidalPullback hq _) (isMonoidalFunctor_qcMonoidalPullback hq _)
    (isMonoidalFunctor_qcMonoidalPullback hq _) ?_
  rw [← qcMonoidalPullback_comp, ← qcMonoidalPullback_comp, fibreProduct.toPathReplacement_proj]

/-- Any two exterior products of the sheaves on the factors are naturally equivalent. -/
theorem areNaturallyEquivalent_of_isExteriorProduct
    {P P' : functorBar (associativeMonoidal (qcProj X))
        (associativeMonoidal (qcProj (pathReplacement g))) (qcMonoidalPullback f)
        (qcMonoidalPullback (pathReplacement.proj g)) ⟶
      (deltaUnderlying 1 (associativeMonoidal (qcProj (fibreProduct f g))) : SSet.{u + 1})}
    (hP : InfinityCat.IsExteriorProduct (associativeMonoidal (qcProj X))
      (associativeMonoidal (qcProj (pathReplacement g)))
      (associativeMonoidal (qcProj (fibreProduct f g))) (qcMonoidalPullback f)
      (qcMonoidalPullback (pathReplacement.proj g)) (qcMonoidalPullback (fibreProduct.fst f g))
      (qcMonoidalPullback (fibreProduct.toPathReplacement f g))
      (associativeMonoidal (qcProj Y)) P)
    (hP' : InfinityCat.IsExteriorProduct (associativeMonoidal (qcProj X))
      (associativeMonoidal (qcProj (pathReplacement g)))
      (associativeMonoidal (qcProj (fibreProduct f g))) (qcMonoidalPullback f)
      (qcMonoidalPullback (pathReplacement.proj g)) (qcMonoidalPullback (fibreProduct.fst f g))
      (qcMonoidalPullback (fibreProduct.toPathReplacement f g))
      (associativeMonoidal (qcProj Y)) P') :
    AreNaturallyEquivalent P P' :=
  have := isSymmetricMonoidal_qcProj hq (fibreProduct f g)
  InfinityCat.IsExteriorProduct.areNaturallyEquivalent (isDeltaMonoidal_associativeMonoidal _)
    hP hP'

end DerivedGeometry.Prestack
