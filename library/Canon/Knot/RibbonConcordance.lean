/-
Concordances of links and ribbon concordances.
-/
import Canon.Knot.Cobordism
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.UnitInterval

/-!
# Ribbon concordances of links

A concordance of links is a link cobordism made of annuli, each of which runs from one end to the
other.  It is ribbon when the time is a Morse function on it without local maxima: only births and
saddles occur as the time goes up.

## Main definitions

* `Knot.LinkCobordism.IsConcordance S`: every component of the surface of `S` is an annulus that
  meets both ends.
* `Knot.LinkCobordism.HasRibbonHeight S`: the time is a Morse function on `S` with critical
  points of index `0` and `1` only.
* `Knot.LinkCobordism.IsRibbonConcordance S`: `S` is a concordance with a ribbon height.
-/

open scoped Manifold ContDiff

namespace Knot

namespace LinkCobordism

variable {n₀ n₁ : ℕ} {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- The link cobordism `S` from `L₀` to `L₁` is a **concordance** of the two links: every
connected component of its surface is an annulus, a product of a circle and an interval, with a
point at height `0` and a point at height `1`.  So each component is bounded by one component of
`L₀ × {0}` and one of `L₁ × {1}`.

See more: levine-zemke-khovanov-homology-ribbon p.2
Convention: links of `ℝ³` in place of the 3-sphere, as the source's footnote allows; the orientation of the surface and its collars at both ends are those of `Knot.LinkCobordism`; the empty cobordism of empty links is a concordance. -/
def IsConcordance (S : LinkCobordism L₀ L₁) : Prop :=
  ∀ p ∈ S.surface, Nonempty (connectedComponentIn S.surface p ≃ₜ Circle × unitInterval) ∧
    (∃ q ∈ connectedComponentIn S.surface p, q.2 = 0) ∧
    ∃ q ∈ connectedComponentIn S.surface p, q.2 = 1

/-- The time `(x, t) ↦ t` restricted to the surface of `S` is a Morse function all of whose
critical points have index `0` or `1`: in every parametrized piece, at a point where the
differential of the time vanishes, its second derivative is non-degenerate and is positive on
some vector.  So the time has no local maximum on the surface. -/
def HasRibbonHeight (S : LinkCobordism L₀ L₁) : Prop :=
  ∀ V φ, IsPositiveChart S.carrier S.coframe V φ → ∀ q ∈ V,
    fderiv ℝ (fun r => (φ r).2) q = 0 →
      Function.Injective (fderiv ℝ (fderiv ℝ fun r => (φ r).2) q) ∧
        ∃ v, 0 < fderiv ℝ (fderiv ℝ fun r => (φ r).2) q v v

/-- The link cobordism `S` from `L₀` to `L₁` is a **ribbon concordance**: it is a concordance,
and the time restricts to a Morse function on it with critical points only of index `0` and `1`,
so without local maxima.  The relation is not symmetric: the births of a ribbon concordance from
`L₀` to `L₁` happen on the way from `L₀`.

See more: levine-zemke-khovanov-homology-ribbon p.2
Convention: links of `ℝ³` in place of the 3-sphere, as the source's footnote allows; the index of a critical point is at most 1 when the second derivative is non-degenerate and positive on some vector; critical values may coincide. -/
def IsRibbonConcordance (S : LinkCobordism L₀ L₁) : Prop :=
  S.IsConcordance ∧ S.HasRibbonHeight

end LinkCobordism

end Knot
