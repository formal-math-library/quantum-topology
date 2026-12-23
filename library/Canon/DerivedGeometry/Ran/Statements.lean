import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.DerivedGeometry.PointPrestack
import Canon.DerivedGeometry.QCohFunctor
import Canon.DerivedGeometry.Ran
import Canon.InfinityCat.Colimit
import Canon.InfinityCat.Equivalence
import Canon.InfinityCat.FullyFaithful
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicTopology.SimplicialSet.Op

/-!
# Contractibility of the Ran space

The Ran space is the colimit of the de Rham prestacks of the powers of the scheme, and its
category of D-modules contains `Vect` by pullback from the point.
-/

universe u

open CategoryTheory Simplicial Opposite SSet AlgebraicGeometry

namespace DerivedGeometry

/-- Homological contractibility of the Ran space.  Let `k` be a field of characteristic zero and
`X` a separated geometrically connected scheme of finite type over `k`.  The Ran space is the
colimit in prestacks of the `(X^I)_dR` over the diagonals; hence, carried to quasi-coherent
sheaves, the cocone is a limit cone: `QCoh(Ran X)` is the limit of the `D-mod(X^I)` along the
diagonal pullbacks.  The natural map `Ran X ⟶ (Ran X)_dR` exists and is an isomorphism, and
pullback along it is an equivalence `D-mod(Ran X) ≃ QCoh(Ran X)`.  D-modules on the point are
the modules over `k`, and pullback along `Ran X ⟶ Spec k` from them to `D-mod(Ran X)` is fully faithful.

First proved or stated (we believe): Beilinson, Drinfeld (2004), Chiral Algebras.
See more: gaitsgory-outline-gl2 p.31
Catalogue: qt-thm-w-gl-ran-space-is-contractible
Convention: a limit cone of infinity-categories is a colimit cocone in their opposite. -/
theorem ran_space_isContractible (k : Type u) [Field k] [CharZero k]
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
        (Prestack.deRhamMap (Prestack.toPoint (Prestack.ranSpace X)))) := sorry

end DerivedGeometry
