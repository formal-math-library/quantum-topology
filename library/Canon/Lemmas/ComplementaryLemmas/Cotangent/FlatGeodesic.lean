/-
The normalized geodesic flow of a Euclidean space.
-/
import Canon.Geometry.Manifold.CotangentBundle.GeodesicFlow
import Canon.Lemmas.ComplementaryLemmas.Cotangent.Flat
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# The normalized geodesic flow of a Euclidean space

The scalar product is a Riemannian metric, and its normalized geodesic flow moves the base points
along straight lines with unit speed.
-/

open Manifold
open MicrolocalSheaf (ofPair toPair)
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The scalar product is a Riemannian metric. -/
theorem isRiemannianMetric_flatMetric : IsRiemannianMetric (flatMetric (E := E)) :=
  ⟨{ riemannianMetricVectorSpace E with
      contMDiff := (riemannianMetricVectorSpace E).contMDiff.of_le le_top }, fun _ _ _ => rfl⟩

/-- The straight lines are the only normalized geodesic flow of a Euclidean space. -/
theorem isNormalizedGeodesicFlow_flatMetric_iff
    {γ : ℝ → CotangentBundle 𝓘(ℝ, E) E → CotangentBundle 𝓘(ℝ, E) E} :
    IsNormalizedGeodesicFlow flatMetric γ ↔ γ = flatGeodesicFlow := by
  have h1 (t : ℝ) (p q : CotangentBundle 𝓘(ℝ, E) E) : (p, q) ∈ hamiltonianFlow 𝓘(ℝ, E)
      (fun r => CotangentSpace.covectorNorm (flatMetric r.proj) r.2) t ↔
        q = flatGeodesicFlow t p := by
    refine (mem_hamiltonianFlow_comp_covectorNorm_iff fun r => r).trans ?_
    rw [deriv_id'', one_div]
    exact ⟨congrArg ofPair, congrArg toPair⟩
  have h2 (t : ℝ) (p : CotangentBundle 𝓘(ℝ, E) E) (hp : p.2 = 0) : flatGeodesicFlow t p = p := by
    have h3 : (toPair p).2 = 0 := hp
    refine congrArg (fun x => ofPair (x, (toPair p).2)) (?_ : _ = (toPair p).1)
    rw [h3, map_zero, smul_zero, smul_zero, add_zero]
  constructor
  · intro h
    refine funext₂ fun t p => ?_
    by_cases hp : p.2 = 0
    · rw [h.eq_self t p hp, h2 t p hp]
    · exact (h1 t p _).1 (h.mem_hamiltonianFlow t p hp)
  · rintro rfl
    exact ⟨isRiemannianMetric_flatMetric, fun t p _ => (h1 t p _).2 rfl, h2⟩

end ComplementaryLemmas
