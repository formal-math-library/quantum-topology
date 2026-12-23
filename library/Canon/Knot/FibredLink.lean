/-
Fibred oriented links of the 3-sphere.
-/
import Canon.Knot.Seifert
import Mathlib.Topology.FiberBundle.Trivialization
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Fibred links

An oriented link of the 3-sphere is fibred when its complement fibres over the circle so that the
closure of each fibre is a connected oriented surface with oriented boundary the link.  With one
component such a link is a fibred knot in the sense of `Knot.IsFibred`; for several components
the directions of the components are part of the condition.

## Main definition

* `Knot.Link.IsFibred L`: the link `L` of the 3-sphere is fibred.

The auxiliary `Knot.Link.IsFibred.IsOrientedSurface L F` says that `F` is a Seifert surface of the
oriented link `L` in the 3-sphere.
-/

open scoped Manifold ContDiff
open Metric

namespace Knot.Link

variable {n : ℕ}

/-- The subset `F` of the unit sphere of `ℝ⁴` is a compact connected oriented surface whose
oriented boundary is the link `L`.  In detail:

* `F` is a connected orientable surface of some genus with one boundary circle for each component
  of `L` and no puncture, smooth off the link and with edge the link along it;
* some smooth vector field `ν` of `ℝ⁴` is, at every point of `F`, a unit vector tangent to the
  sphere and orthogonal to the velocity `w` of every curve `γ` that starts at time `0` and stays in
  `F`;
* when such a curve starts at a point `x = L i t` of the link, `det (x, w, ν, L_i'(t)) ≥ 0`.

The last condition says that one of the two orientations of `F` induces the given direction on
all boundary circles at once.  Replacing `ν` by `-ν` changes the sign of the determinant, so the
choice of an orientation of the sphere does not matter. -/
def IsFibred.IsOrientedSurface (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : Prop :=
  (∃ g, Surface.IsOfType F g n 0) ∧
    (∀ p ∈ F \ L.carrier, IsSurfaceAt F p) ∧
    (∀ p ∈ L.carrier, IsSurfaceWithEdgeAt F L.carrier p) ∧
    ∃ ν : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4),
      ContDiff ℝ ∞ ν ∧
      (∀ x ∈ F, ‖ν x‖ = 1 ∧ inner ℝ (ν x) (x : EuclideanSpace ℝ (Fin 4)) = 0) ∧
      ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (w : EuclideanSpace ℝ (Fin 4)),
        (∀ s, 0 ≤ s → γ s ∈ Subtype.val '' F) → HasDerivWithinAt γ w (Set.Ici 0) 0 →
          inner ℝ (ν (γ 0)) w = 0 ∧
            ∀ i t, γ 0 = L i t →
              0 ≤ (Matrix.of ![(γ 0).ofLp, w.ofLp, (ν (γ 0)).ofLp,
                (deriv (fun s => (L i s : EuclideanSpace ℝ (Fin 4))) t).ofLp]).det

/-- The oriented link `L` of the 3-sphere is **fibred**: there is a locally trivial fibre bundle
`p` from the complement of `L` to the circle such that the closure of every fibre is a Seifert
surface of `L`, a compact connected oriented surface whose oriented boundary is `L`.

See more: ldh-homfly-polynomial-links p.11
See more: standard textbooks
Convention: the bundle is a topological one; that the fibres are surfaces bounded by the link is said through their closures, which are smooth surfaces; the 3-sphere is the unit sphere of `ℝ⁴`. -/
def IsFibred (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : Prop :=
  ∃ p : ↥(L.carrierᶜ) → Circle,
    (∀ z : Circle, ∃ e : Bundle.Trivialization (p ⁻¹' {z}) p, z ∈ e.baseSet) ∧
      ∀ z : Circle, IsFibred.IsOrientedSurface L (closure (Subtype.val '' (p ⁻¹' {z})))

end Knot.Link
