/-
The framed Kontsevich integral of a framed knot as a limit of integrals of the knot and its
push-offs.
-/
import Canon.Kontsevich.PreliminaryFramed
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# The framed Kontsevich integral as a limit

Let `K` be a framed knot in `ℝ³ = ℂ × ℝ` and `K_ε` its copy at the distance `ε` along the framing.
The integral `Z(K, K_ε)` is the Kontsevich integral whose chords join `K` to `K_ε`, a series of
chord diagrams on one circle modulo the four-term relations only. Its limit for `ε → 0` is the
framed Kontsevich integral of `K`.

## Main definition

* `ComparisonTheorems.FramedIntegral.IsFramedIntegral K Z`: the series `Z` is the limit of `Z(K, K_ε)`.
-/

open Filter Topology

noncomputable section

namespace ComparisonTheorems.FramedIntegral

open ChordDiagram

/-- The series `Z` of chord diagrams on a circle, modulo the four-term relations only, is the
**framed Kontsevich integral** `Z^fr(K)` of the framed knot `K` in `ℝ³ = ℂ × ℝ`: the limit of the
integrals `Z(K, K_ε)` for `ε → 0`, where `K_ε` is the copy of `K` moved by the distance `ε > 0`
along the framing. The limit is taken degree by degree. For every `m` the term of degree `m` of
`Z(K, K_ε)` tends to that of `Z` in the space of chord diagrams with `m` chords, which is a complex
vector space of finite dimension with its usual topology.

The source's values, such as `exp (w Θ / 2)` for the unknot with framing number `w`, belong to
framings that are horizontal near the critical points of the height. For other framings the same
limit can be different: for the round circle with its radial framing it is none of these series.

See more: cdm-vassiliev-book p.260
Convention: a relation between framed knots and series, since the existence of the limit is a theorem; for every framed knot and over all small `ε > 0`, the source's case being that `K` and `K_ε` are in general position for the height. -/
def IsFramedIntegral (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1)
    (Z : Space.Completed ℂ 1) : Prop :=
  ∀ m : ℕ,
    letI : TopologicalSpace (Space.degree ℂ 1 m) := moduleTopology ℂ (Space.degree ℂ 1 m)
    Tendsto (fun ε => Kontsevich.preliminaryFramedIntegral K ε m) (𝓝[>] 0) (𝓝 (Z m))

end ComparisonTheorems.FramedIntegral

end
