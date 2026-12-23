import Canon.Cluster.ToricSeedAlgebra
import Canon.Cluster.ToricSeedBasedTorus

/-!
# The quantum Laurent phenomenon

The statement that the quantum cluster algebra of Berenstein and Zelevinsky lies in the upper
bound and in the based quantum torus of every quantum seed of its mutation equivalence class.

## Main statements

* `Cluster.ToricSeed.quantum_laurent_phenomenon`: the quantum Laurent phenomenon.
-/

namespace Cluster

open Skein

namespace ToricSeed

variable {L : Type*} [AddCommGroup L] [UniqueSums L] {ω : L →+ L →+ ℤ} {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- **The quantum Laurent phenomenon** of Berenstein and Zelevinsky. Let `s` be a quantum seed
and `t` a quantum seed mutation equivalent to it. Then the quantum cluster algebra of the class
of `s` lies in the upper bound `U(S)` of `t`, equivalently in the based quantum torus of every
such `t`, the span over `ℤ[q ^ (± 1 / 2)]` of the values of the toric frame of `t`; in particular
every quantum cluster variable, an element of the cluster
of some quantum seed of the class, is a quantum Laurent polynomial in the cluster and the
coefficients of `t`.

Catalogue: qt-thm-w-quantum-laurent-phenomenon-berensteinzelevinsky
First proved or stated (we believe): Berenstein, Zelevinsky (2005), Quantum cluster algebras.
See more: berenstein-zelevinsky-quantum-cluster p.14 -/
theorem quantum_laurent_phenomenon (s t : ToricSeed ω ι) (ht : MutationEquiv s t) :
    clusterAlgebra s ≤ upperBound t ∧ clusterAlgebra s ≤ basedTorus t ∧
      ∀ u : ToricSeed ω ι, MutationEquiv s u → ∀ x ∈ cluster u, x ∈ basedTorus t :=
  sorry

end ToricSeed

end Cluster
