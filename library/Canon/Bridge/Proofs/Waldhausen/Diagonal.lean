/-
Diagonal systems of null curves for splittings given by regular functions.
-/
import Canon.Bridge.Proofs.Waldhausen.Basic
import Canon.Surface.Basic

/-!
# Diagonal systems

A diagonal system of `g` pairs for a splitting consists of curves `a i`, null in the nonnegative
side, and `b i`, null in the nonpositive side, such that `a i` crosses `b i` once and transversely
and misses every other curve of the system, and such that every curve off the system separates
the surface.  Two splittings of simply connected manifolds with such systems of equally many
pairs have homeomorphic pairs.

* `WaldhausenSphere.Band.CrossesOnce`: two cores cross in one point, transversely.
* `WaldhausenSphere.DiagonalSystem h g`: a diagonal system of `g` pairs.
* `WaldhausenSphere.HasGenus h g`: the zero set is a closed surface of genus `g`.
-/

open Set Metric Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The velocity of the core of a band at the point with parameter `z` on the unit circle. -/
def Band.velocity {h : N → ℝ} (a : Band h) (z : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  mfderiv 𝓘(ℝ, ℂ) (𝓡 3) a.toFun z (Complex.I * z)

/-- The cores of two bands have one common point, and their velocities there are linearly
independent. -/
def Band.CrossesOnce {h : N → ℝ} (a b : Band h) : Prop :=
  ∃ z w : ℂ, ‖z‖ = 1 ∧ ‖w‖ = 1 ∧ a.toFun z = b.toFun w ∧ a.core ∩ b.core = {a.toFun z} ∧
    LinearIndependent ℝ ![a.velocity z, b.velocity w]

/-- The zero set of `h` is a closed connected orientable surface of genus `g`. -/
def HasGenus (h : N → ℝ) (g : ℕ) : Prop := Surface.IsOfType {x // h x = 0} g 0 0

/-- Curves `a i`, null in the nonnegative side, and `b i`, null in the nonpositive side, with
`a i` crossing only `b i` and that once, such that every curve off all of them separates the
surface. -/
structure DiagonalSystem (h : N → ℝ) (g : ℕ) where
  /-- The curves null in the nonnegative side. -/
  a : Fin g → Band h
  /-- The curves null in the nonpositive side. -/
  b : Fin g → Band h
  isNullIn_a : ∀ i, (a i).IsNullIn {x | 0 ≤ h x}
  isNullIn_b : ∀ i, (b i).IsNullIn {x | h x ≤ 0}
  disjoint_a : Pairwise fun i j => Disjoint (a i).core (a j).core
  disjoint_b : Pairwise fun i j => Disjoint (b i).core (b j).core
  disjoint_ab : ∀ i j, i ≠ j → Disjoint (a i).core (b j).core
  crossesOnce : ∀ i, (a i).CrossesOnce (b i)
  not_isPreconnected_diff : ∀ c : Band h,
    (∀ i, Disjoint c.core (a i).core ∧ Disjoint c.core (b i).core) →
      ¬ IsPreconnected ({x | h x = 0} \ c.core)

end WaldhausenSphere
