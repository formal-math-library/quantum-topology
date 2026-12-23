/-
The framed Kontsevich integral of a framed knot as a limit over its push-offs.
-/
import Canon.Kontsevich.PreliminaryFramed

/-!
# The framed Kontsevich integral as a limit

A framed knot `K` in `ℝ³ = ℂ × ℝ` has a copy `K_ε`, moved by the distance `ε` along the framing.
The integral `Z(K, K_ε)`, whose chords join points of `K` to points of `K_ε`, is a series of chord
diagrams on a circle modulo the four-term relations.  Its limit for `ε → 0`, taken in every degree,
is the framed Kontsevich integral `Z^fr(K)`.

## Main definition

* `FurtherNotions.IsFramedKontsevichIntegral K Z`: the series `Z` is this limit.
-/

open ChordDiagram Filter
open scoped Topology

noncomputable section

namespace FurtherNotions

/-- The series `Z` of chord diagrams *is the framed Kontsevich integral* `Z^fr(K)` of the framed
knot `K` in `ℝ³ = ℂ × ℝ`: it is the limit of the integrals `Z(K, K_ε)` of `K` and its copies
`K_ε`, moved by the distance `ε` along the framing, as `ε` tends to `0`.  The limit is taken degree
by degree: for every `m`, the part of `Z(K, K_ε)` with `m` chords tends to that of `Z` in the space
of chord diagrams modulo the four-term relations, that is, every linear form on this space takes
values on the parts of `Z(K, K_ε)` that tend to its value on the part of `Z`.

If `K` is Morse for the height and its framing is horizontal to first order at the critical points,
the limit exists and is the value `Kontsevich.framedIntegral`; for other framings it need not be.

See more: cdm-vassiliev-book p.260
Convention: `ε` tends to `0` from above; the parts with `m` chords lie in a finite-dimensional space and converge when all linear forms do; a relation, since it is a theorem that the limit exists; for every framed knot, the source's case being that `K` and `K_ε` are in general position for the height. -/
def IsFramedKontsevichIntegral (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1)
    (Z : Space.Completed ℂ 1) : Prop :=
  ∀ (m : ℕ) (f : Space ℂ 1 →ₗ[ℂ] ℂ),
    Tendsto (fun ε : ℝ => f ((Kontsevich.preliminaryFramedIntegral K ε).term m)) (𝓝[>] 0)
      (𝓝 (f (Z.term m)))

end FurtherNotions

end
