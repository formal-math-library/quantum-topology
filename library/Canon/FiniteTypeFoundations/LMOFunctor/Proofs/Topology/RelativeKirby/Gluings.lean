/-
Two framed tangles as surgery links glued onto one manifold.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.SphereBox
import Canon.Other.Proofs.Knot.Framed.Basic
import Canon.Tangle.Framed

/-!
# Gluings of two presentations

The closed components of a framed tangle form a framed link of space.  Two gluings of such links
onto one manifold agree along the tangles when their exterior maps agree near the exterior of the
box and a map of the box carries the arcs of the first, with their framings, to those of the second.

## Main definitions

* `FiniteTypeFoundations.RelativeKirby.IsCirclesOf`
* `FiniteTypeFoundations.RelativeKirby.AgreeAlong`
-/

open Set Filter Topology
open Canon (SphereThree SpatialFramedLink)
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

variable {a k k' : ℕ} {M : Type*}

/-- The framed link is the closed components of the tangle, each framing moved by a positive factor
and multiples of the velocity. -/
def IsCirclesOf (S : FramedTangleB a k) (L : SpatialFramedLink) : Prop :=
  ∃ e : Fin L.numComponents ≃ Fin k, ∀ j t, L.curve j t = spaceEquiv (S.circle (e j) t) ∧
    ∃ c d : ℝ, 0 < c ∧ L.framing j t =
      spaceEquiv (c • S.circleFrame (e j) t + d • deriv (S.circle (e j)) t)

/-- The exterior maps agree near the exterior of the box and `θ` carries the arcs of `S` to those
of `S'` with their framings, commuting with the exterior maps near them. -/
def AgreeAlong (S : FramedTangleB a k) (S' : FramedTangleB a k') (L L' : SpatialFramedLink)
    (ψ ψ' : SphereThree → M) (θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Prop :=
  (∀ᶠ q in 𝓝ˢ (boxExterior S.width S.height),
    q ∉ L.toLink.sphereImage ∧ q ∉ L'.toLink.sphereImage ∧ ψ' q = ψ q) ∧
  ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (∀ᶠ p in 𝓝 (S.arc i t), ContDiffAt ℝ ∞ θ p ∧
      ψ' (boxSphere (θ p)) = ψ (boxSphere p)) ∧ θ (S.arc i t) = S'.arc i t ∧
    ∃ c d : ℝ, 0 < c ∧ fderiv ℝ θ (S.arc i t) (S.arcFrame i t) =
      c • S'.arcFrame i t + d • deriv (S'.arc i) t

end FiniteTypeFoundations.RelativeKirby

end
