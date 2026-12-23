/-
Disoriented curves in the disc.
-/
import Canon.ClarkMorrisonWalker.Category
import Canon.Lemmas.ClarkMorrisonWalker.DisorientedCurve.Realisation
import Canon.Lemmas.Manifold.OneManifold.Disc

/-!
# Disoriented cobordisms between curves in the disc

The objects of the source are disoriented tangles without crossings, which lie in the disc.  The
surfaces between them are abstract and do not see how.  Every closed disoriented one-manifold lies
in the disc, so the category with these objects is equivalent to that of all types.

## Main definition and result

* `ClarkMorrisonWalker.DiscCurve`: a closed disoriented one-manifold in the disc.
* `ClarkMorrisonWalker.DiscCurve.isEquivalence_type`
-/

open CategoryTheory Manifold
open scoped Manifold ContDiff

namespace ClarkMorrisonWalker

/-- A **disoriented curve in the disc**: a closed disoriented one-manifold, smoothly embedded in the
open unit disc, with the circles, marks and intervals of which it is made. -/
structure DiscCurve where
  /-- The abstract one-manifold. -/
  curve : DisorientedCurve
  /-- Its embedding. -/
  map : curve.carrier → ℂ
  isSmoothEmbedding : IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ map
  range_subset : Set.range map ⊆ Metric.ball 0 1
  /-- Its circles, marks and intervals. -/
  type : DisorientedSmoothing
  hasType : curve.HasType type

/-- Every disoriented smoothing is the type of a curve in the disc. -/
theorem DiscCurve.exists_type_eq (S : DisorientedSmoothing) : ∃ P : DiscCurve, P.type = S := by
  obtain ⟨X, hX⟩ := DisorientedCurve.exists_hasType S
  obtain ⟨f, hf, hr⟩ := exists_isSmoothEmbedding_disc X.carrier
  exact ⟨⟨X, f, hf, hr, S, hX⟩, rfl⟩

/-- **The category of disoriented cobordisms is that of the curves in the disc**: the functor that
forgets how a curve lies there is an equivalence. -/
theorem DiscCurve.isEquivalence_type : (inducedFunctor DiscCurve.type).IsEquivalence where
  essSurj := ⟨fun S => (exists_type_eq S).imp fun _ h => ⟨eqToIso h⟩⟩

end ClarkMorrisonWalker
