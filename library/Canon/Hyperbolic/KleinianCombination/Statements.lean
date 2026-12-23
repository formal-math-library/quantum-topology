/-
The first combination theorem of Klein and Maskit, for two groups separated by a Jordan curve.
-/
import Canon.Hyperbolic.CuspCompactification
import Canon.Surface.Curve
import Mathlib.GroupTheory.PushoutI
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# The Klein–Maskit combination theorem

A subgroup of `PSL(2, ℂ)` is discrete when its subspace topology is discrete, the group carrying
the quotient topology of `SL(2, ℂ)`.  A matrix moves the Riemann sphere `OnePoint ℂ` as a Möbius
transformation, and two matrices with the same class in `PSL(2, ℂ)` move it in the same way.

## Main statements

* `Hyperbolic.kleinMaskit_combination`: two discrete groups that play ping-pong on the two discs
  cut off by a Jordan curve generate a discrete group, their amalgamated free product.
-/

open Matrix Monoid
open scoped MatrixGroups

namespace Hyperbolic

/-- The combination theorem of Klein and Maskit.  Let `G 0` and `G 1` be discrete subgroups of
`PSL(2, ℂ)` with intersection `⨅ i, G i`.  Let two closed discs `B 0` and `B 1` fill the Riemann
sphere and share exactly a Jordan curve `J`.  Suppose that the intersection leaves both discs
invariant, that every element of `G i` outside it moves `B i` off itself, and that each `G i` has
such an element.  Then the subgroup `⨆ i, G i` that the two groups generate is discrete, and the
amalgam of the two groups over their intersection maps isomorphically onto it, each factor by its
inclusion.

Catalogue: qt-thm-w-step-klein-maskit-combination
-/
theorem kleinMaskit_combination
    (G : Fin 2 → Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ))
    (hdiscrete : ∀ i, DiscreteTopology (G i))
    (J : Set (OnePoint ℂ)) (B : Fin 2 → Set (OnePoint ℂ))
    (hcurve : Surface.IsSimpleClosedCurve J)
    (hdisc : ∀ i, Nonempty (B i ≃ₜ Metric.closedBall (0 : ℂ) 1))
    (hfill : B 0 ∪ B 1 = Set.univ) (hmeet : B 0 ∩ B 1 = J)
    (hinvariant : ∀ g : SL(2, ℂ),
      (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∈ ⨅ i, G i →
        ∀ i, moebiusAtInfinity g '' B i = B i)
    (hmove : ∀ (i : Fin 2) (g : SL(2, ℂ)),
      (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∈ G i →
      (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∉ ⨅ j, G j →
        Disjoint (moebiusAtInfinity g '' B i) (B i))
    (hproper : ∀ i, ∃ g ∈ G i, g ∉ ⨅ j, G j) :
    DiscreteTopology ↥(⨆ i, G i) ∧
      ∃ e : PushoutI (fun i => Subgroup.inclusion (iInf_le G i)) ≃* ↥(⨆ i, G i),
        ∀ (i : Fin 2) (g : G i),
          (e (PushoutI.of i g) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = g :=
  sorry

end Hyperbolic
