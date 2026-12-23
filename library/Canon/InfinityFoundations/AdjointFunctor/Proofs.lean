import Canon.Bridge.Proofs.InfinityCat.Representability.Representable
import Canon.InfinityFoundations.AdjointFunctor.Proofs.Adjoints
import Canon.InfinityFoundations.AdjointFunctor.Statements

/-!
# The adjoint functor theorem, proved

Functors between presentable infinity-categories have right adjoints exactly when they preserve
small colimits, and left adjoints exactly when they are accessible and preserve small limits; a
presheaf of spaces on a presentable infinity-category is representable exactly when it preserves
small limits.

## Main results

* `InfinityFoundations.adjointFunctorTheorem_proved`
-/

universe w u

open CategoryTheory Simplicial

namespace InfinityFoundations

/-- **The adjoint functor theorem.**

Route: Higher topos theory, Corollary 5.5.2.9 and Proposition 5.5.2.2. For Proposition 5.2.3.5 see
`InfinityCat.Adjunction.mapsToColimit` and `InfinityCat.Adjunction.preservesSmallLimits`; what is
needed of Proposition 5.4.7.7 is `InfinityCat.isAccessibleFunctor_of_isLeftAdjoint`; in place of
Proposition 5.2.4.2 stand `InfinityCat.exists_isLeftAdjoint_of_overObjects` and
`InfinityCat.exists_isLeftAdjoint_of_underObjects`; Proposition 5.5.2.2 is
`InfinityCat.isRepresentable_iff_preservesSmallLimits`. Departures: the converses use neither
Proposition 5.5.2.2 nor Proposition 5.5.2.7. A cocontinuous functor gives final objects over every
object by `InfinityCat.exists_isStronglyFinal_overObjects`; an accessible one has small solution
sets at compact objects by `InfinityCat.exists_solutionSet_of_isCardinalCompact`, every object being
compact by `InfinityCat.exists_cardinal_isCardinalCompact`, and with continuity these give initial
objects by `InfinityCat.exists_isStronglyInitial_of_isAccessibleFunctor`. Nor does the proof of
Proposition 5.5.2.2 use Lemma 5.5.2.1 and Theorems 5.1.5.6 and 5.5.1.1: a continuous presheaf is
represented by an initial object under the point, by
`InfinityCat.isRepresentable_of_preservesSmallLimits`. -/
theorem adjointFunctorTheorem_proved :
    (∀ (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory],
      InfinityCat.IsPresentable.{w} C → InfinityCat.IsPresentable.{w} D → ∀ F : C ⟶ D,
        ((∃ G : D ⟶ C, InfinityCat.IsLeftAdjoint F G) ↔ SSet.PreservesSmallColimits.{w} F) ∧
        ((∃ L : D ⟶ C, InfinityCat.IsLeftAdjoint L F) ↔
          InfinityCat.PreservesSmallLimits.{w} F ∧ InfinityCat.IsAccessibleFunctor.{w} F)) ∧
    ∀ (C : SSet.{max (w + 1) u}) [C.Quasicategory], InfinityCat.IsPresentable.{w} C →
      ∀ F : RefinedNotions.oppositeInfinityCategory C ⟶
          SSet.uliftFunctor.{u, w + 1}.obj SSet.infinityCategoryOfSpaces.{w},
        InfinityCat.IsRepresentable.{w, u} F ↔ InfinityCat.PreservesSmallLimits.{w} F :=
  ⟨fun _ _ _ _ hC hD F => ⟨exists_rightAdjoint_iff hC hD F, exists_leftAdjoint_iff hC hD F⟩,
    fun _ _ hC F => InfinityCat.isRepresentable_iff_preservesSmallLimits hC F⟩

end InfinityFoundations
