import Canon.AlgebraicGeometry.Group.Linear.Torus
import Canon.NumberTheory.Automorphic.LGroup.Pinning
import Canon.RepresentationTheory.GroupAlgebra.Wedderburn
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Invariants

universe u

open CategoryTheory TensorProduct

noncomputable section

namespace Representation

variable {Γ N : Type*} [Group Γ] [AddCommGroup N]

/-- `U = (ℝ ⊗ N)^Γ`: the vectors of `ℝ ⊗_ℤ N` fixed by every `ρ(σ) ⊗ ℝ`; for `N = X_*(T)` and
`Γ = Gal(ℚ̄_p/ℚ_p)`, the source's `X_*(T)^{Γ_p}_ℝ`. It is Mathlib's `Representation.invariants`
of the base change `Representation.baseChange ℝ ρ`
(`Canon.RepresentationTheory.GroupAlgebra.Wedderburn`).
See more: clay-harmonic-analysis-trace-formula, §12.1, unnumbered, prose.
Catalogue: nt-def-the-real-vector-space-u-and-its-dominant-cone-u. -/
def realInvariants (ρ : Representation ℤ Γ N) : Submodule ℝ (ℝ ⊗[ℤ] N) :=
  (ρ.baseChange ℝ).invariants

end Representation

namespace RootPairing.Base

variable {ι M N Γ : Type*} [AddCommGroup M] [AddCommGroup N] [Group Γ] {P : RootPairing ι ℤ M N}
  (b : P.Base) (ρ : Representation ℤ Γ N)

/-- The dominant cone `U⁺ = U ∩ {ν | ⟨α, ν⟩ ≥ 0 for every simple root α of b}` in `ℝ ⊗ X_*(T)`,
the pairing extended `ℝ`-linearly.
See more: clay-harmonic-analysis-trace-formula, §12.1, unnumbered, prose.
Catalogue: nt-def-the-real-vector-space-u-and-its-dominant-cone-u. -/
def dominantInvariantCone : Set (ℝ ⊗[ℤ] N) :=
  {ν | ν ∈ ρ.realInvariants ∧ ∀ i ∈ b.support,
    0 ≤ AlgebraTensorModule.rid ℤ ℝ ℝ ((P.toLinearMap (P.root i)).baseChange ℝ ν)}

/-- The dominance order `ν' ⪯ ν` on `U⁺`: `ν', ν ∈ U⁺` and `ν - ν'` is a nonnegative real
combination of simple coroots.
See more: clay-harmonic-analysis-trace-formula, §12.1, unnumbered, prose.
Catalogue: nt-not-dominance-order-on-coweights. -/
def RelativeDominanceLE (ν' ν : ℝ ⊗[ℤ] N) : Prop :=
  ν' ∈ b.dominantInvariantCone ρ ∧ ν ∈ b.dominantInvariantCone ρ ∧
    ν - ν' ∈ PointedCone.hull ℝ ((fun i => (1 : ℝ) ⊗ₜ[ℤ] P.coroot i) '' (b.support : Set ι))

end RootPairing.Base
