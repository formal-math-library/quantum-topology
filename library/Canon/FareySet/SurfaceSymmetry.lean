/-
Orientation and lifts of homeomorphisms on the Farey set of a surface.
-/
import Canon.Manifold.Orientation
import Canon.Topology.OrientationPreserving
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Real.Basic
import Mathlib.Order.Circular

/-!
# Orientation and lifts on the Farey set

The cyclic order of a Farey set is counterclockwise for one orientation of the surface, the one
for which the drawing of the universal cover in the disc preserves orientation.  A homeomorphism
of the surface lifts to the universal cover, and the lift permutes the cusps.

## Main definitions

* `FareySet.InducesOrientation o p cusp`: the cyclic order of the cusps is counterclockwise for
  the orientation `o` of the surface.
* `FareySet.IsSymmetryOver p cusp φ Φ`: the permutation `Φ` of the cusps is induced by a lift of
  the homeomorphism `φ` to the universal cover.
-/

open Filter Topology
open scoped Manifold

namespace FareySet

variable {S : Type*} [TopologicalSpace S] {C : Type*} {E : Type*} [TopologicalSpace E]

/-- The cyclic order of the cusps is *counterclockwise for the orientation* `o` of the surface:
the universal cover `p : E → S` is drawn in the open unit disc, the cusps running into points of
the circle in their cyclic order taken counterclockwise, by a map which preserves orientation
when `E` is given the orientation of `S`.  At each point of `E` this is tested in a
parametrisation `σ` of a neighbourhood for which `p ∘ σ` carries the standard orientation of `ℂ`
to `o`.

See more: bonahon-liu-quantum-teichmuller-representations p.29
Convention: a relation between the data; orientation-preserving means of local degree one, the disc map being only continuous. -/
def InducesOrientation [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) 1 S] [CircularOrder C]
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) S) (p : E → S) (cusp : C → Filter E) : Prop :=
  ∃ (h : E → ℂ) (θ : C → Real.Angle), Continuous h ∧ Function.Injective h ∧
    (∀ e : E, ‖h e‖ < 1) ∧ (∀ c : C, Tendsto h (cusp c) (𝓝 ((θ c).toCircle : ℂ))) ∧
    (∀ a b c : C, sbtw a b c ↔ sbtw (θ a) (θ b) (θ c)) ∧
    ∀ e : E, ∃ (σ : ℂ → E) (a : ℂ), σ a = e ∧ (∀ᶠ z in 𝓝 a, ContinuousAt σ z) ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) (_root_.Orientation.reindex ℝ ℂ
        (finCongr Complex.finrank_real_complex.symm) Complex.orientation)).PreservesAt o
          (p ∘ σ) a ∧
      IsOrientationPreservingAt (h ∘ σ) a

/-- The permutation `Φ` of the cusps is *induced by a lift* of the homeomorphism `φ` of the
surface: there is a homeomorphism of the universal cover `E` over `φ` which carries the
neighbourhoods of every cusp `c` to those of the cusp `Φ c`.

See more: bonahon-liu-quantum-teichmuller-representations p.33 ; bonahon-liu-quantum-teichmuller-representations p.32
Convention: the cusps are given by their neighbourhood filters in the cover. -/
def IsSymmetryOver (p : E → S) (cusp : C → Filter E) (φ : S ≃ₜ S) (Φ : Equiv.Perm C) : Prop :=
  ∃ ψ : E ≃ₜ E, (∀ e, p (ψ e) = φ (p e)) ∧ ∀ c, map ψ (cusp c) = cusp (Φ c)

end FareySet
