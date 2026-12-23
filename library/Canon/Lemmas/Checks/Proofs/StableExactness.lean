import Canon.Bridge.Proofs.InfinityCat.Dualisable.MappingSpaceExact
import Canon.Lemmas.InfinityCat.Stable.LeftExactLiftEquivalence
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.StableValue

/-!
# Between stable categories right exact and left exact functors are the same

A functor between stable infinity-categories that preserves finite colimits preserves finite limits,
and conversely.  So a functor of several variables between stable infinity-categories is exact in a
variable as soon as it preserves finite colimits in that variable, as for mapping spectra.

See more: Lurie, *Higher algebra*, Proposition 1.1.4.1.

## Main result

* `Checks.StableExactness.isRightExact_iff_isLeftExact`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace Checks.StableExactness

/-- A functor between stable infinity-categories is right exact exactly when it is left exact. -/
theorem isRightExact_iff_isLeftExact {X Y : SSet.{u}} (hX : IsStableCategory X)
    (hY : IsStableCategory Y) (F : X ⟶ Y) : SSet.IsRightExact F ↔ SSet.IsLeftExact F := by
  have := hX.quasicategory
  have := hY.quasicategory
  constructor
  · intro hF
    refine isLeftExact_of_map_pullbackSquares hX F (fun z hz => ?_) fun w hw => ?_
    · obtain ⟨y, hy⟩ := hY.exists_zero
      exact (isZeroVertex_of_isStronglyInitial ⟨y, hy⟩
        (isStronglyInitial_app_of_isRightExact hF (isStronglyInitial_of_isHomInitial hz.1))).2
    · rw [isPullbackSquare_iff_isPushoutSquare_of_stable hY]
      rw [isPullbackSquare_iff_isPushoutSquare_of_stable hX] at hw
      rw [isPushoutSquare_iff_squareSpan] at hw ⊢
      have h := (isRightExact_iff_isColimitCocone F).1 hF _ _ _ hw
      simp only [Category.assoc] at h
      exact h
  · intro hF
    refine isRightExact_of_map_pullbackSquares hX hY F (fun z hz => ?_) fun w hw =>
      isPullbackSquare_comp_of_isLeftExact hF w hw
    exact isStronglyInitial_of_isHomInitial (InfinityFoundations.isZeroVertex_of_isHomTerminal hY
      (isHomTerminal_app_of_isLeftExact hF hz.2)).1

end Checks.StableExactness
