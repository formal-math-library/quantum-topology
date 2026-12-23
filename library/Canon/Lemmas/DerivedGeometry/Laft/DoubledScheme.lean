import Canon.Lemmas.DerivedGeometry.Laft.FunctorDeRham
import Canon.Lemmas.FurtherNotions.DerivedAlgebras.FunctorPrestackLaft
import Canon.Lemmas.FurtherNotions.DerivedAlgebras.LaftInvariance
import Canon.Lemmas.FurtherNotions.DerivedSchemes.DoubledPrestack

/-!
# An affine scheme with a closed part doubled is locally almost of finite type

The prestack of `Spec k` with a closed part doubled is that of a functor on commutative algebras
which preserves filtered colimits.

## Main results

* `FurtherNotions.isLocallyAlmostOfFiniteType_doubledPrestack`
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedGeometry Simplicial InfinityCat SSet

noncomputable section

namespace FurtherNotions

variable {k : Type u} [CommRing k] (U : (Spec (CommRingCat.of k)).Opens)

/-- `Spec k` with a closed part doubled is locally of finite presentation. -/
instance : LocallyOfFinitePresentation (doubledScheme U).hom := by
  have : IsZariskiLocalAtSource @LocallyOfFinitePresentation.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFinitePresentation.{u})
  have h₁ : (firstCopy U).left ≫ (doubledScheme U).hom = 𝟙 _ := Over.w (firstCopy U)
  have h₂ : (secondCopy U).left ≫ (doubledScheme U).hom = 𝟙 _ := Over.w (secondCopy U)
  refine (IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFinitePresentation)
    (Scheme.IsLocallyDirected.openCover (span U.ι U.ι))).2 fun i => ?_
  match i with
  | .none =>
    have h := congrArg (· ≫ (doubledScheme U).hom) (colimit.w (span U.ι U.ι) WalkingSpan.Hom.fst)
    have h' := h.symm.trans ((Category.assoc _ _ _).trans (congrArg (U.ι ≫ ·) h₁))
    exact h'.symm ▸ inferInstanceAs (LocallyOfFinitePresentation (U.ι ≫ 𝟙 _))
  | .some .left => exact h₁.symm ▸ inferInstanceAs (LocallyOfFinitePresentation (𝟙 _))
  | .some .right => exact h₂.symm ▸ inferInstanceAs (LocallyOfFinitePresentation (𝟙 _))

/-- **`Spec k` with a closed part doubled** is locally almost of finite type. -/
theorem isLocallyAlmostOfFiniteType_doubledPrestack :
    (doubledPrestack U).IsLocallyAlmostOfFiniteType := by
  let F := (Scheme.schemePoints (CommRingCat.of k)).obj (doubledScheme U)
  have := preservesFilteredColimits_schemePoints (doubledScheme U)
  let e := DerivedAlgebras.functorPrestackIso F
  refine DerivedAlgebras.isLocallyAlmostOfFiniteType_of_isEquivalence
    (X := functorPrestack F) (Y := doubledPrestack U) ?_ ?_
    (DerivedAlgebras.isLocallyAlmostOfFiniteType_functorPrestack F)
  · exact ObjectProperty.homMk e.inv
  · have : IsIso e.inv.left := inferInstanceAs (IsIso ((Over.forget _).map e.inv))
    have := animatedAlgebras.quasicategory k
    have : Quasicategory (nerveElements (animatedAlgebras.piZero k)
        (DerivedAlgebras.liftValues F)).left :=
      quasicategory_of_leftFibrations (doubledPrestack U).property
    have := quasicategory_of_leftFibrations (functorPrestack F).property
    exact isEquivalence_of_isIso e.inv.left

end FurtherNotions

end
