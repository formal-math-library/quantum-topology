import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.WeakOperatorTopology
import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-!
# Factors and their types

Predicates on a von Neumann algebra `M : VonNeumannAlgebra H` in Mathlib's sense (a unital
`*`-subalgebra of the bounded operators on a complex Hilbert space `H` that equals its double
commutant):

* `VonNeumannAlgebra.IsFactor M`: the centre `M ∩ M'` consists of the scalar operators;
* `VonNeumannAlgebra.IsTypeI M`: a factor that is `*`-isomorphic to all bounded operators on some
  Hilbert space;
* `VonNeumannAlgebra.IsTypeIII M`, for separable `H`: a factor other than the scalars in which
  every nonzero projection is the range projection of an isometry of `M`;
* `VonNeumannAlgebra.IsTypeII M`, for separable `H`: a factor of neither of these two types;
* `VonNeumannAlgebra.IsTracialState M τ`: the linear functional `τ` on `M` is weakly continuous,
  positive, normalised and vanishes on commutators;
* `VonNeumannAlgebra.IsTypeIIOne M`: `H` is separable and `M` is a factor of type II with a
  tracial state.

The types II and III are defined on separable Hilbert spaces only, as in the source: there every
von Neumann algebra is σ-finite, and the condition on the projections of a factor of type III
describes these factors.
-/

universe u

namespace VonNeumannAlgebra

open scoped ComplexOrder Topology

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A von Neumann algebra `M` on the complex Hilbert space `H` is a *factor* when its centre is
trivial: the operators of `M` that commute with all of `M` are exactly the scalar multiples
`λ • 1` of the identity.

Convention: the unital `*`-subalgebra closed for pointwise convergence is Mathlib's `VonNeumannAlgebra H`, a unital `*`-subalgebra equal to its double commutant, which is the same by the double commutant theorem; the zero space is allowed.

See more: jones-planar-algebras-i p.1
See more: muger-subfactors-categories-i p.51; muger-subfactors-categories-i p.51; jones-planar-algebras-i p.1 -/
structure IsFactor (M : VonNeumannAlgebra H) : Prop where
  inter_commutant : (M : Set (H →L[ℂ] H)) ∩ (M.commutant : Set (H →L[ℂ] H)) =
    Set.range (algebraMap ℂ (H →L[ℂ] H))

/-- A factor `M` is of *type I* when, for some Hilbert space `K`, the `*`-algebra `M` is
`*`-isomorphic to the algebra of all bounded operators on `K`.

Convention: the Hilbert space `K` is taken in the universe of `H`, which is no restriction.

See more: muger-subfactors-categories-i p.51; muger-subfactors-categories-i p.51 -/
def IsTypeI (M : VonNeumannAlgebra H) : Prop :=
  M.IsFactor ∧ ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
    (_ : CompleteSpace K), Nonempty (M.toStarSubalgebra ≃⋆ₐ[ℂ] (K →L[ℂ] K))

/-- Let the Hilbert space `H` be separable. A factor `M` on `H` is of *type III* when it is not
the algebra of scalar operators and every nonzero projection `e` of `M` is the range projection
of an isometry of `M`: there is `v` in `M` with `v* v = 1` and `v v* = e`.

Convention: the notion is defined for separable `H` only, the source's standing assumption: there every von Neumann algebra is σ-finite, and in a σ-finite factor of type III every nonzero projection is equivalent to `1`.

See more: muger-subfactors-categories-i p.51; muger-subfactors-categories-i p.51 -/
def IsTypeIII [TopologicalSpace.SeparableSpace H] (M : VonNeumannAlgebra H) : Prop :=
  M.IsFactor ∧ (M : Set (H →L[ℂ] H)) ≠ Set.range (algebraMap ℂ (H →L[ℂ] H)) ∧
    ∀ e ∈ M, IsStarProjection e → e ≠ 0 → ∃ v ∈ M, star v * v = 1 ∧ v * star v = e

/-- Let the Hilbert space `H` be separable. A factor `M` on `H` is of *type II* when it is
neither of type I nor of type III.

Convention: the notion is defined for separable `H` only, the source's standing assumption, which `IsTypeIII` needs.

See more: muger-subfactors-categories-i p.51; muger-subfactors-categories-i p.51 -/
def IsTypeII [TopologicalSpace.SeparableSpace H] (M : VonNeumannAlgebra H) : Prop :=
  M.IsFactor ∧ ¬ M.IsTypeI ∧ ¬ M.IsTypeIII

/-- The linear functional `τ` on the von Neumann algebra `M` is a *tracial state* (a trace):
it is continuous for the weak operator topology on `M`, it is positive in the sense that
`0 < τ A` for every `A` in `M` with `0 < A`, it is normalised by `τ 1 = 1`, and it vanishes on
the commutators `A * B - B * A` of elements of `M`.

Convention: the notion is stated for every von Neumann algebra `M`, where the source takes a factor of type II on a separable space; `0 < A` is the order of operators (`A` is positive and not zero), and `0 < τ A` says that `τ A` is a positive real number.

See more: muger-subfactors-categories-i p.51; muger-subfactors-categories-i p.51 -/
structure IsTracialState (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra →ₗ[ℂ] ℂ) : Prop where
  continuous_wot : Continuous[TopologicalSpace.induced
    (fun x : M.toStarSubalgebra => ContinuousLinearMapWOT.ofCLM (x : H →L[ℂ] H)) inferInstance,
    inferInstance] τ
  pos : ∀ A : M.toStarSubalgebra, 0 < (A : H →L[ℂ] H) → 0 < τ A
  map_one : τ 1 = 1
  map_commutator : ∀ A B : M.toStarSubalgebra, τ (A * B - B * A) = 0

/-- A von Neumann algebra `M` on `H` is a factor of *type II₁* when `H` is separable, `M` is
of type II and `M` carries a tracial state.

Convention: separability of `H`, the source's standing assumption, is a clause of the predicate, so on a space that is not separable no von Neumann algebra is of type II₁ in this sense.

See more: muger-subfactors-categories-i p.51; muger-subfactors-categories-i p.51 -/
def IsTypeIIOne (M : VonNeumannAlgebra H) : Prop :=
  (∃ _ : TopologicalSpace.SeparableSpace H, M.IsTypeII) ∧
    ∃ τ : M.toStarSubalgebra →ₗ[ℂ] ℂ, M.IsTracialState τ

end VonNeumannAlgebra
