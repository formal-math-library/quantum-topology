import Canon.Bridge.Proofs.DerivedGeometry.RanClauses
import Canon.Bridge.Proofs.DerivedGeometry.RanFullyFaithful
import Canon.Bridge.Proofs.DerivedGeometry.ReducedPoints.SliceCofinal
import Canon.DerivedGeometry.Ran.Statements

/-!
# The Ran space is homologically contractible

The Ran space is the colimit of the de Rham prestacks of the powers of the scheme and its
D-modules are the limit of those on the powers.  Pullback from the point is fully faithful: on
points in reduced algebras the Ran space is the functor of nonempty finite subsets, whose spaces
over the indices of each reduced algebra are contractible, and the indices of the slices of the
resolutions of a dg algebra are cofinal among them.

## Main results

* `DerivedGeometry.ran_space_isContractible_proved`
-/

universe u

open CategoryTheory Simplicial Opposite SSet AlgebraicGeometry

namespace DerivedGeometry

/-- **Homological contractibility of the Ran space.**

Route: the colimit presentation is computed fibrewise, where each finite set of points is the set
of entries of an injective tuple, unique up to a bijection (`Prestack.isColimitCocone_ranCocone`),
and carried to a limit by `QCoh`, which takes colimits of prestacks to limits
(`Prestack.exists_isColimitCocone_ranCocone_qcohFunctor`, with `isEquivalence_toAnimated`); the
map to the de Rham prestack is an isomorphism, bijective on points
(`Prestack.exists_isToDeRham_ranSpace_isEquivalence`), and the modules on the point are those
over `k` (`Prestack.exists_isEquivalence_underlyingEvaluation_point`).  For the contractibility
itself the outline refers to section 6 of Gaitsgory's *Contractibility of the space of rational
maps*, where the homology of the Ran space is computed from the Künneth formula, the diagonal and
the union map; this is replaced.  The points on resolutions of finitely generated algebras detect
left fibrations over the points in reduced quotients
(`RanContractible.exists_resolutionElements`, from `ReducedPoints.isCofinal_sliceToIndex` and
`ReducedPoints.isContractible_conePoints_finiteSubsets`), so full faithfulness is restriction of
coCartesian sections to them
(`RanContractible.isFullyFaithful_restriction_familyAlgebras`): natural families there are
constant because `X` is geometrically connected (`RanContractible.hasConstantFamilies_ranPoints`),
and the higher derived limits vanish by the idempotent union map, with no Künneth formula and no
de Rham cohomology of `X` (`RanContractible.subsingleton_cohomology_ranPoints`). -/
theorem ran_space_isContractible_proved (k : Type u) [Field k] [CharZero k]
    (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) [IsSeparated X.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [GeometricallyConnected X.hom] :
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
  have ⟨_, _, _, hη⟩ := Prestack.exists_isToDeRham_ranSpace_isEquivalence X
  ran_space_clauses k X
    (RanContractible.isFullyFaithful_underlyingPullback_toPoint X
      ReducedPoints.isCofinal_sliceToIndex hη)

end DerivedGeometry
