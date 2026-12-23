/-
Quasi-Fuchsian groups of isometries of hyperbolic 3-space.
-/
import Canon.Hyperbolic.CuspCompactification
import Canon.Hyperbolic.LimitSet
import Canon.Surface.Curve

/-!
# Quasi-Fuchsian groups

A quasi-Fuchsian group is a discrete group of orientation-preserving isometries of hyperbolic
3-space whose limit set is a Jordan curve and which leaves each of the two sides of that curve
invariant.

## Main definitions

* `Hyperbolic.IsQuasiFuchsian Γ`: the group `Γ` of isometries is quasi-Fuchsian.
-/

open scoped MatrixGroups

namespace Hyperbolic

/-- A group `Γ` of isometries of hyperbolic 3-space is *quasi-Fuchsian* if it is a discrete group
of Möbius transformations, its limit set on the Riemann sphere at infinity is a Jordan curve, and
none of its elements carries a point off that curve into another component of the complement.

See more: purcell-hyperbolic-knot-theory p.260
Convention: a subgroup of `PSL(2, ℂ)` is given as its group of isometries, inside `orientationPreserving`; it is discrete when each closed ball meets only finitely many of its translates. -/
structure IsQuasiFuchsian (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) : Prop where
  /-- Every element is the Poincaré extension of a Möbius transformation. -/
  le_orientationPreserving : Γ ≤ orientationPreserving
  /-- Each closed ball meets only finitely many of its translates. -/
  properlyDiscontinuous : ∀ (c : UpperHalfSpace) (r : ℝ),
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      g ∈ Γ ∧ (g '' Metric.closedBall c r ∩ Metric.closedBall c r).Nonempty}.Finite
  /-- The limit set is a Jordan curve. -/
  isSimpleClosedCurve_limitSet : Surface.IsSimpleClosedCurve (limitSet Γ)
  /-- Each component of the complement of the limit set is invariant. -/
  connectedComponentIn_moebiusAtInfinity : ∀ g : SL(2, ℂ), moebius g ∈ Γ → ∀ p ∈ (limitSet Γ)ᶜ,
    connectedComponentIn (limitSet Γ)ᶜ (moebiusAtInfinity g p) =
      connectedComponentIn (limitSet Γ)ᶜ p

end Hyperbolic
