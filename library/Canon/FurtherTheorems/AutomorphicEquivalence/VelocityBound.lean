/-
The Lieb–Robinson bound of a family of interactions, uniform in the finite volumes.
-/
import Canon.Lemmas.LatticeDynamics.Heisenberg
import Canon.Quantum.Lattice.Interaction
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# Lieb–Robinson bounds

In a quantum lattice system with decaying interactions a local observable spreads with a finite
velocity: evolved for a time `t` it almost commutes with the observables at a distance larger than
the velocity times `t`.

## Main definitions

* `FurtherTheorems.AutomorphicEquivalence.HasLiebRobinsonBound F Φ a v`: the interactions `Φ s` have
  the velocity `v`, with the decay `exp (-a r) F r` outside the light cone.
-/

open Set
open LatticeDynamics Quantum.Lattice

namespace FurtherTheorems.AutomorphicEquivalence

variable {Γ : Type*} [DecidableEq Γ] [PseudoMetricSpace Γ] {d : Γ → ℕ}

/-- The interactions `Φ s` have a Lieb–Robinson bound with the velocity `v` and the decay
`exp (-a r) F r`, uniform in the finite volumes `Λ` and in the parameters `s` in `[0, 1]`: there is
a number `K` such that for all observables `A` on `X ⊆ Λ` and `B` on `Y ⊆ Λ` and all times `t` the
commutator of `exp (i t H) A exp (-i t H)` and `B`, where `H` is the Hamiltonian of `Φ s` in `Λ`,
has norm at most `K ‖A‖ ‖B‖ exp (a v |t|) ∑ x ∈ X, ∑ y ∈ Y, exp (-a d(x, y)) F(d(x, y))`.

See more: bmns-automorphic-equivalence-within p.15
Convention: `a` is positive in use; the volumes are all finite sets of sites, the part of the Hamiltonian that does not depend on `s` being taken into the interactions. -/
def HasLiebRobinsonBound (F : ℝ → ℝ) (Φ : ℝ → ∀ X : Finset Γ, VolumeOp d X) (a v : ℝ) : Prop :=
  ∃ K : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ (Λ X Y : Finset Γ) (hX : X ⊆ Λ) (hY : Y ⊆ Λ)
    (A : VolumeOp d X) (B : VolumeOp d Y) (t : ℝ),
    ‖heisenberg (volumeHamiltonian (Φ s) Λ) t (includeOp hX A) * includeOp hY B -
        includeOp hY B * heisenberg (volumeHamiltonian (Φ s) Λ) t (includeOp hX A)‖ ≤
      K * ‖A‖ * ‖B‖ * Real.exp (a * v * |t|) *
        ∑ x ∈ X, ∑ y ∈ Y, Real.exp (-a * dist x y) * F (dist x y)

end FurtherTheorems.AutomorphicEquivalence
