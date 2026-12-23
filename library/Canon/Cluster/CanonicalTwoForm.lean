import Canon.Skein.Cluster.FockGoncharov.Seed
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.RingTheory.Kaehler.Basic

/-!
# The canonical 2-form of a seed

A seed `(Λ, (∗,∗), {e_i}, {d_i})` has the seed `A`-torus `Hom(Λ°, 𝔾_m)`, where `Λ°` is the
lattice spanned by the quasidual basis `f_i = d_i⁻¹ e_i*`. Over `ℚ` the coordinate ring of this
torus is the group algebra `ℚ[Λ°]`, in which the cluster coordinate `A_i` is the monomial of
`f_i`. The canonical 2-form is `Ω = ∑ ε̃_ij d log A_i ∧ d log A_j` with
`ε̃_ij = d_i d_j (e_i, e_j)`.

## Main definitions

* `ClusterEnsemble.LatticeSeed.epsTilde s i j`: the rational number `ε̃_ij`.
* `ClusterEnsemble.LatticeSeed.dlogA s i`: the differential form `d log A_i`.
* `ClusterEnsemble.LatticeSeed.canonicalTwoForm s`: the canonical 2-form `Ω`.
-/

noncomputable section

namespace ClusterEnsemble.LatticeSeed

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] (s : LatticeSeed I Λ)

/-- The rational number `ε̃_ij = d_i ε_ij` of a seed, where `ε_ij = (e_i, e_j) d_j`. -/
def epsTilde (i j : I) : ℚ :=
  s.d i * (s.form (s.basis i) (s.basis j) * s.d j)

variable [DecidableEq I]

/-- The differential form `d log A_i = dA_i / A_i` of the cluster coordinate `A_i`, the
monomial of the vector `f_i` of the quasidual basis in the group algebra `ℚ[Λ°]`. -/
def dlogA (i : I) : Ω[AddMonoidAlgebra ℚ s.quasidualLattice⁄ℚ] :=
  AddMonoidAlgebra.single (-s.quasidualBasis i) (1 : ℚ) •
    KaehlerDifferential.D ℚ (AddMonoidAlgebra ℚ s.quasidualLattice)
      (AddMonoidAlgebra.single (s.quasidualBasis i) 1)

/-- The canonical 2-form `Ω` of a cluster `A`-variety, in the cluster coordinate system
`{A_i}` of a seed `(Λ, (∗,∗), {e_i}, {d_i})` of its mutation class: the differential 2-form
`∑ ε̃_ij d log A_i ∧ d log A_j`, the sum being over all pairs `(i, j)` of indices, frozen or
not, where `ε̃_ij = d_i ε_ij = d_i d_j (e_i, e_j)` and `d log A_i = dA_i / A_i`.

See more: fock-goncharov-cluster-ensembles p.53
See more: fock-goncharov-cluster-ensembles p.6
See more: fock-goncharov-cluster-ensembles p.52
Convention: the form is given on the seed `A`-torus, an open dense part of the cluster `A`-variety, over `ℚ`: an element of the second exterior power of the Kähler differentials of `ℚ[Λ°]`, the group algebra of the lattice `Λ°` spanned by the quasidual basis `f_i`, `A_i` being the monomial of `f_i`. -/
def canonicalTwoForm :
    ⋀[AddMonoidAlgebra ℚ s.quasidualLattice]^2 Ω[AddMonoidAlgebra ℚ s.quasidualLattice⁄ℚ] :=
  ∑ i, ∑ j, algebraMap ℚ (AddMonoidAlgebra ℚ s.quasidualLattice) (s.epsTilde i j) •
    exteriorPower.ιMulti (AddMonoidAlgebra ℚ s.quasidualLattice) 2 ![s.dlogA i, s.dlogA j]

end ClusterEnsemble.LatticeSeed
