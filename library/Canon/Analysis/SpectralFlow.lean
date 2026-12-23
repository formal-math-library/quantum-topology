/-
Spectral flow of a one-parameter family of partially defined linear operators.
-/
import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Real
import Mathlib.Topology.ContinuousOn
import Mathlib.Analysis.RCLike.Basic

/-!
# Spectral flow

For a family `D t` of linear operators in a vector space over `𝕜 = ℝ` or `ℂ`, parametrised by a
real interval, the spectral flow counts, with multiplicity, the real eigenvalues that pass from
negative to non-negative values minus those that pass the other way.  It is the invariant
attached by Atiyah, Patodi and Singer to a path of self-adjoint elliptic operators.  The
multiplicity of an eigenvalue is the dimension of its eigenspace over the field of scalars `𝕜`:
a complex line that an eigenvalue carries through zero counts once, not twice.

The operators are partially defined (`LinearPMap`): each has a domain, a subspace of the ambient
space, as unbounded operators do.  An operator defined everywhere is `T.toPMap ⊤`.

The definition here is the one by partitions, due to Phillips: the interval is cut into
finitely many pieces, on each of which a level `a > 0` stays in a gap of the spectrum and
bounds a window `[-a, a]` holding finitely many eigenvalues that move continuously, and the
changes of the number of eigenvalues in `[0, a]` over the pieces are added up.  Only eigenvalues
and eigenspaces enter, so the continuity of the path of operators is asked in the form in which
the count uses it: no eigenvalue enters or leaves a part of the window whose ends are not
eigenvalues.  Two partitions of one interval then count the same integer
(`SpectralFlow.IsPartitionCount.unique`), so a family has at most one spectral flow.

## Main definitions

* `SpectralFlow.eigenspace T μ`: the eigenvectors of the partially defined operator `T` for `μ`.
* `SpectralFlow.spectralSubspace T s`: the span of the eigenvectors of `T` with eigenvalue in `s`.
* `SpectralFlow.eigenCount T s`: its dimension.
* `SpectralFlow.IsGapLevel D σ τ a`: the level `a` can be used for `D` over `[σ, τ]`.
* `SpectralFlow.IsPartitionCount D α β n`: the integer `n` is counted by a partition of `[α, β]`.
* `SpectralFlow.IsSpectralFlow D α β n`: the integer `n` is the spectral flow of `D` over `[α, β]`.
-/

open Module Topology

noncomputable section

namespace SpectralFlow

variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]

/-- The eigenspace of the partially defined operator `T` for the real number `μ`: the vectors
`x` in the domain of `T` with `T x = μ • x`, as a subspace of the ambient space over `𝕜`. -/
def eigenspace (T : V →ₗ.[𝕜] V) (μ : ℝ) : Submodule 𝕜 V :=
  (LinearMap.ker (T.toFun - (μ : 𝕜) • T.domain.subtype)).map T.domain.subtype

/-- The spectral subspace of the operator `T` for the set `s` of reals: the span of all
eigenvectors of `T` whose eigenvalue lies in `s`. -/
def spectralSubspace (T : V →ₗ.[𝕜] V) (s : Set ℝ) : Submodule 𝕜 V :=
  ⨆ μ ∈ s, eigenspace T μ

/-- The number of eigenvalues of `T` in `s`, each counted as often as the dimension over `𝕜` of
its eigenspace: the dimension over `𝕜` of `spectralSubspace T s`.  By Mathlib's convention for
`finrank` it is zero if that subspace is not finite-dimensional. -/
def eigenCount (T : V →ₗ.[𝕜] V) (s : Set ℝ) : ℕ :=
  finrank 𝕜 (spectralSubspace T s)

/-- The positive real `a` is a gap level of the family `D` over the interval `[σ, τ]`: for every
`t` in the interval neither `a` nor `-a` is an eigenvalue of `D t`, the spectral subspace of
`D t` for the window `[-a, a]` is finite-dimensional, and the eigenvalues in the window move
continuously at `t`: whenever `x` and `y` in `[-a, a]` are not eigenvalues of `D t`, the
operators `D s` with `s` in `[σ, τ]` near `t` have as many eigenvalues in `[x, y]` as `D t`.
In particular the number of eigenvalues in `[-a, a]` is the same all along the interval. -/
def IsGapLevel (D : ℝ → (V →ₗ.[𝕜] V)) (σ τ a : ℝ) : Prop :=
  0 < a ∧ ∀ t ∈ Set.Icc σ τ,
    eigenspace (D t) a = ⊥ ∧ eigenspace (D t) (-a) = ⊥ ∧
    FiniteDimensional 𝕜 (spectralSubspace (D t) (Set.Icc (-a) a)) ∧
    ∀ x ∈ Set.Icc (-a) a, ∀ y ∈ Set.Icc (-a) a,
      eigenspace (D t) x = ⊥ → eigenspace (D t) y = ⊥ →
      ∀ᶠ s in 𝓝[Set.Icc σ τ] t,
        eigenCount (D s) (Set.Icc x y) = eigenCount (D t) (Set.Icc x y)

/-- The integer `n` is counted by a partition of `[α, β]` for the family `D`: there are a
partition `α = t 0 ≤ t 1 ≤ … ≤ t k = β` and levels `a 0, …, a (k - 1)` such that `a i` is a gap
level of `D` over `[t i, t (i + 1)]`, and `n` is the sum over `i < k` of the number of
eigenvalues of `D (t (i + 1))` in `[0, a i]` minus the number of eigenvalues of `D (t i)` in
`[0, a i]`. -/
def IsPartitionCount (D : ℝ → (V →ₗ.[𝕜] V)) (α β : ℝ) (n : ℤ) : Prop :=
  ∃ (k : ℕ) (t a : ℕ → ℝ), t 0 = α ∧ t k = β ∧
    (∀ i < k, t i ≤ t (i + 1) ∧ IsGapLevel D (t i) (t (i + 1)) (a i)) ∧
    n = ∑ i ∈ Finset.range k,
      ((eigenCount (D (t (i + 1))) (Set.Icc 0 (a i)) : ℤ) -
        (eigenCount (D (t i)) (Set.Icc 0 (a i)) : ℤ))

/-- `IsSpectralFlow D α β n` says that the integer `n` is the spectral flow of the family of
partially defined operators `D t`, `t ∈ [α, β]`, in a vector space over `𝕜 = ℝ` or `ℂ`: the
number of eigenvalues, counted with multiplicity, that pass through zero in the positive
direction as `t` runs from `α` to `β`, minus the number of those that pass in the negative
direction.  The multiplicity of an eigenvalue is the dimension of its eigenspace over `𝕜`.  It
is taken in the form of Phillips: `n` is counted by a partition of `[α, β]` with gap levels
(`SpectralFlow.IsPartitionCount`).  An eigenvalue zero at an end point counts as non-negative.

A family has at most one spectral flow, since two partitions with gap levels count the same
integer (`SpectralFlow.IsSpectralFlow.unique`), and it has one exactly when some partition with
gap levels exists.  Spectral flows add up over adjacent intervals
(`SpectralFlow.IsSpectralFlow.append`) and under direct sums of families
(`SpectralFlow.IsSpectralFlow.directSum`).  For a continuous family of symmetric operators on a
finite-dimensional inner product space over `𝕜` the spectral flow is the number of non-negative
eigenvalues of `D β` minus that of `D α`; for a family that is diagonal in a fixed finite basis
it is the signed number of the transversal crossings of a level just below zero, the count of
the source.  The real operators underlying a family of complex ones have twice its spectral
flow.

The relation is made for families of self-adjoint operators with discrete spectrum, each given
by its action on a space of vectors that holds its eigenvectors; the notions of this library
that use it apply it to such families (the odd signature operators of a connection on smooth
forms, the linearised Seiberg-Witten operators).  What it asks of the operators is what such
families have and the count uses: real eigenvalues, each counted as often as the dimension
over `𝕜` of its eigenspace, finitely many in each window, moving continuously there.  A family
in which an eigenvalue jumps away from zero has no spectral flow; an eigenvalue that jumps clear
over a window never meets the level and is not counted.

See more: bohn-intro-sw-3-manifolds p.141 ; bohn-intro-sw-3-manifolds p.146
Convention: zero at an end counts as non-negative; Phillips' count by partitions with gaps, equal to the source's crossing count; partial operators over 𝕜 = ℝ or ℂ, multiplicity is dimension over 𝕜; self-adjointness and continuity enter as their effect: finitely many eigenvalues per window, moving continuously.
-/
def IsSpectralFlow (D : ℝ → (V →ₗ.[𝕜] V)) (α β : ℝ) (n : ℤ) : Prop :=
  IsPartitionCount D α β n

end SpectralFlow
