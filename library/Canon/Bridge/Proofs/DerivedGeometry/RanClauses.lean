import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.RanColimitQCoh
import Canon.Bridge.Proofs.DerivedGeometry.RanToDeRham
import Canon.InfinityCat.FullyFaithful
import Canon.Lemmas.DerivedGeometry.DeRhamPointEvaluation

/-!
# The clauses of the contractibility of the Ran space

The colimit presentation of the Ran space, its passage to quasi-coherent sheaves, the map to its
de Rham prestack and the D-modules on the point need nothing from the geometry of the scheme.
What remains is that pullback from the point to the Ran space is fully faithful.

## Main results

* `DerivedGeometry.ran_space_clauses`: all the clauses from the last one.
-/

universe u

open CategoryTheory Simplicial Opposite SSet AlgebraicGeometry

namespace DerivedGeometry

/-- The clauses of the contractibility of the Ran space, given that pullback from the point is
fully faithful. -/
theorem ran_space_clauses (k : Type u) [Field k] [CharZero k]
    (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
    (hff : InfinityCat.IsFullyFaithful
      (Prestack.underlyingPullback
        (Prestack.deRhamMap (Prestack.toPoint (Prestack.ranSpace X))))) :
    InfinityCat.IsColimitCocone (Prestack.ranCocone X) (Prestack.ranVertex X) ∧
    (∃ h : ∀ Y : Prestack k, Quasicategory (Prestack.QCoh Y : SSet.{u + 1}),
      InfinityCat.IsColimitCocone
        (Prestack.ranCocone X ≫ opFunctorCompOpFunctorIso.inv.app (prestacks k) ≫
          opFunctor.map (qcohFunctor h))
        ((opFunctorCompOpFunctorIso.inv.app (prestacks k) ≫
          opFunctor.map (qcohFunctor h)).app _ (Prestack.ranVertex X))) ∧
    (∃ η : Prestack.ranSpace X ⟶ Prestack.deRham (Prestack.ranSpace X),
      Prestack.IsToDeRham η ∧ IsIso η ∧
        InfinityCat.IsEquivalence (Prestack.underlyingPullback η)) ∧
    (∃ y : (Prestack.dgPoints (Prestack.deRham (Prestack.point k)) : SSet.{u + 1}) _⦋0⦌,
      (Prestack.dgPoints.algebra (Prestack.deRham (Prestack.point k))).app _ y = groundVertex k ∧
        InfinityCat.IsEquivalence
          (Prestack.underlyingEvaluation (Prestack.deRham (Prestack.point k)) y)) ∧
    InfinityCat.IsFullyFaithful
      (Prestack.underlyingPullback
        (Prestack.deRhamMap (Prestack.toPoint (Prestack.ranSpace X)))) :=
  ⟨Prestack.isColimitCocone_ranCocone X,
    Prestack.exists_isColimitCocone_ranCocone_qcohFunctor (isEquivalence_toAnimated k) X,
    Prestack.exists_isToDeRham_ranSpace_isEquivalence X,
    Prestack.exists_isEquivalence_underlyingEvaluation_point k, hff⟩

end DerivedGeometry
