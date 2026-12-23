import Canon.Lemmas.DerivedGeometry.ClosedSupport.Points
import Canon.Lemmas.DerivedGeometry.FunctorDeRham
import Canon.Lemmas.DerivedGeometry.IndProper.PointwiseEquivalences
import Canon.Lemmas.DerivedGeometry.SchemeStacks.OrdinaryPoints
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.Unique
import Canon.Lemmas.InfinityCat.LocalAlongExistence

/-!
# The de Rham prestack sees only the underlying scheme

A point of `Y_dR` over an animated algebra `A` is a point of `Y` over the ordinary algebra
`(π₀ A)_red`.  So when a scheme `Y₀` underlies `Y`, the de Rham prestack of `Y` is pointwise
equivalent to that of the functor of points of `Y₀`, and so is that of any prestack to which the
points of `Y₀` map by an equivalence on ordinary algebras, such as the derived stack of `Y₀`.

## Main results

* `DerivedGeometry.Prestack.exists_isPointwiseEquivalence_deRham_functorDeRham`.
* `DerivedGeometry.Prestack.exists_isPointwiseEquivalence_functorDeRham_deRham`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits SSet
  AlgebraicGeometry InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {Y : Prestack k}
  {Y₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}

/-- The points of the de Rham prestack of a scheme are its points over reduced quotients. -/
theorem isPullback_functorDeRham_points (G : CommAlgCat.{u} k ⥤ Type u) :
    IsPullback ((DerivedGeometry.fibreProduct (ClassicalPrestack.ofFunctor G).pointsProjection
        (animatedAlgebras.reducedPiZero k)).ι ≫ CartesianMonoidalCategory.fst _ _)
      ((functorDeRham k).obj G).proj (ClassicalPrestack.ofFunctor G).pointsProjection
      (animatedAlgebras.reducedPiZero k) :=
  isPullback_fibreProduct _ _

/-- **The de Rham prestack of a prestack with underlying scheme** is pointwise equivalent to that
of the functor of points of the scheme. -/
theorem exists_isPointwiseEquivalence_deRham_functorDeRham
    {e : (classicalPoints Y.obj).left ⟶ schemePointsNerve Y₀}
    (he : IsUnderlyingScheme Y.obj Y₀ e) :
    ∃ φ : deRham Y ⟶ (functorDeRham k).obj ((Scheme.schemePoints (CommRingCat.of k)).obj Y₀),
      IsPointwiseEquivalence φ := by
  have hY := ClosedSupport.isPullback_deRhamClassicalPoint Y
  have hX := isPullback_functorDeRham_points ((Scheme.schemePoints (CommRingCat.of k)).obj Y₀)
  let f := hX.lift (ClosedSupport.deRhamClassicalPoint Y ≫ e) (deRham Y).proj
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) he.1).trans hY.w))
  refine ⟨ObjectProperty.homMk (Over.homMk f (hX.lift_snd _ _ _)),
    isPointwiseEquivalence_of_rlp ?_⟩
  refine MorphismProperty.of_isPullback (f' := ClosedSupport.deRhamClassicalPoint Y)
    (IsPullback.of_bot ?_ (hX.lift_fst _ _ _).symm hX) he.rlp_monomorphisms
  exact (congrArg₂ (fun a b => IsPullback (ClosedSupport.deRhamClassicalPoint Y) a b
    (animatedAlgebras.reducedPiZero k)) (hX.lift_snd _ _ _) he.1).mpr hY

/-- **The de Rham prestack of the derived stack of a scheme**: if the points of a scheme map to
those of `Y` by an equivalence on ordinary algebras, the de Rham prestack of its functor of
points is pointwise equivalent to that of `Y`. -/
theorem exists_isPointwiseEquivalence_functorDeRham_deRham
    (η : (schemeOrdinaryPoints k).obj Y₀ ⟶ Y.obj)
    (hη : InfinityCat.IsEquivalence (schemeOnClassicalPoints η)) :
    ∃ ψ : (functorDeRham k).obj ((Scheme.schemePoints (CommRingCat.of k)).obj Y₀) ⟶ deRham Y,
      IsPointwiseEquivalence ψ := by
  have hY := ClosedSupport.isPullback_deRhamClassicalPoint Y
  let N := ClassicalPrestack.ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj Y₀)
  have hp : leftFibrations N.pointsProjection := N.leftFibrations_pointsProjection
  have hq := ClosedSupport.leftFibrations_classicalPointsAlgebra Y
  have := hp.innerFibration
  have := hq.innerFibration
  have he : IsEquivalenceOver N.pointsProjection (classicalPointsAlgebra Y.obj)
      (schemeOnClassicalPoints η) :=
    hη.isEquivalenceOver hp.isCoCartesianFibration hq.isCoCartesianFibration rfl
  have hX := isPullback_functorDeRham_points ((Scheme.schemePoints (CommRingCat.of k)).obj Y₀)
  refine ⟨ObjectProperty.homMk (Over.homMk
    (hY.lift (_ ≫ schemeOnClassicalPoints η)
      ((functorDeRham k).obj ((Scheme.schemePoints (CommRingCat.of k)).obj Y₀)).proj
      ((Category.assoc _ _ _).trans hX.w))
    (hY.lift_snd _ _ _)), fun A => InfinityCat.IsEquivalence.isWeakEquivalence ?_⟩
  have : Quasicategory (Δ[0] : SSet.{u + 1}) := HomInitial.quasicategory_point
  refine he.isEquivalence_baseChange
    ((IsPullback.of_hasPullback _ (SSet.const (X := Δ[0]) A)).paste_horiz hX)
    ((IsPullback.of_hasPullback _ (SSet.const (X := Δ[0]) A)).paste_horiz hY) ?_ ?_
  · refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (SSet.pullbackFibreMap_fst _ _ _)).trans
        ((Category.assoc _ _ _).trans ?_))
    exact (congrArg (pullback.fst _ _ ≫ ·) (hY.lift_fst _ _ _)).trans (Category.assoc _ _ _).symm
  · exact SSet.pullbackFibreMap_snd _ _ _

end DerivedGeometry.Prestack

end
