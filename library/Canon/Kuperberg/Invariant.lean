/-
Kuperberg's invariant of oriented closed 3-manifolds for involutory Hopf algebras, as a relation.
-/
import Canon.Kuperberg.Contraction
import Canon.Manifold3.HeegaardCode
import Canon.Hopf.Integral
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Kuperberg's invariant for involutory Hopf algebras

Let `A` be a finite-dimensional involutory Hopf algebra over a field `k` whose dimension is not
zero in `k`. Kuperberg attaches a scalar to a Heegaard diagram of a closed oriented 3-manifold
`M`: orient the circles, choose base points, put an integral `Λ` of `A` on every lower circle and
an integral `μ` on `A` with `μ Λ = 1` on every upper circle, the antipode on the crossings of
sign `-1`, and contract. The scalar depends on `M` alone; this is Kuperberg's theorem, which is
not part of this file.

The invariant is presented here as a relation: `Kuperberg.IsValue k A o z` says that `z` is the
scalar of some Heegaard diagram of the manifold with orientation `o`. Nothing is assumed about
existence or uniqueness of `z`.

## Main definitions

* `Kuperberg.IsValue.codeValue b Λ μ lower upper ε`: the scalar of a code, the contraction in
  which all lower circles carry `Λ`, all upper circles carry `μ`, and a crossing carries the
  antipode or the identity according to its sign.
* `Kuperberg.IsValue k A o z`: the relation.
-/

open scoped Manifold ContDiff

namespace Kuperberg

section Code

variable {k H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]
variable {ι X : Type*} [Fintype ι] [Fintype X] [DecidableEq X]

/-- The scalar of a Heegaard diagram code `(lower, upper, ε)` for an element `Λ` of the Hopf
algebra `H` and a linear form `μ` on `H`: the contraction `Kuperberg.contraction` in which
every lower circle carries `Λ`, every upper circle carries `μ`, a crossing of sign `1` the
identity and a crossing of sign `-1` the antipode. Here `lower` and `upper` list, for every
circle, its crossings read from its base point along its orientation.

So a lower circle stands for the iterated coproduct of `Λ`, an upper circle for `μ` of an
ordered product, and a crossing joins a tensor factor of the one to a factor of the other,
through the antipode when its sign is `-1`. `Kuperberg.IsValue` applies this to an integral
`Λ` in `H` and an integral `μ` on `H` with `μ Λ = 1`. -/
noncomputable def IsValue.codeValue (b : Module.Basis ι k H) (Λ : H) (μ : H →ₗ[k] k)
    (lower upper : List (List X)) (ε : X → ℤˣ) : k :=
  contraction b (lower.map fun c => (Λ, c)) (upper.map fun c => (μ, c))
    fun x => if ε x = 1 then LinearMap.id else HopfAlgebra.antipode k

end Code

variable (k A : Type*) [Field k] [Ring A] [HopfAlgebra k A]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The scalar `z` is a *value of Kuperberg's invariant* of the closed 3-manifold `M` with
orientation `o`, for the finite-dimensional involutory Hopf algebra `A` over the field `k`.

This means: `A` is involutory and its dimension is not zero in `k`; `M` is a compact manifold
of dimension three without boundary; and there are an integral `Λ` in `A`, an integral `μ` on
`A` with `μ Λ = 1`, a finite basis `b` of `A` and a Heegaard diagram of `M` with a code
`(lower, upper, ε)` in the sense of `Manifold3.IsHeegaardCode`, such that `z` is the value
`Kuperberg.IsValue.codeValue b Λ μ` of this code: the contraction with `Λ` on the lower
circles, `μ` on the upper circles and the antipode at the crossings of sign `-1`.

The integrals are asked to be left integrals. That a closed connected oriented 3-manifold has
exactly one value is Kuperberg's theorem; the definition does not assert it. Outside the stated
setting (a Hopf algebra that is not involutory or whose dimension vanishes in `k`, a manifold
that is not compact, not three-dimensional or has boundary) no scalar is a value.

See more: muger-subfactors-categories-i p.54
See more: kuperberg-noninvolutory-hopf p.3
Convention: the invariant is given as a relation, `z` is the scalar of some Heegaard diagram of `M`, computed with integrals normalised by `μ Λ = 1` so that the 3-sphere has the value 1; that all diagrams of `M` give one scalar is the invariance theorem and is not part of the definition. -/
def IsValue [FiniteDimensional k A] (o : Manifold.Orientation I M) (z : k) : Prop :=
  Hopf.IsInvolutory k A ∧ (Module.finrank k A : k) ≠ 0 ∧
  Module.finrank ℝ E = 3 ∧ CompactSpace M ∧ BoundarylessManifold I M ∧
  ∃ (Λ : A) (μ : A →ₗ[k] k),
    Hopf.IsLeftIntegral k Λ ∧ Hopf.IsLeftIntegralOn k μ ∧ μ Λ = 1 ∧
    ∃ (n : ℕ) (b : Module.Basis (Fin n) k A) (g : ℕ) (H₁ H₂ : Set M)
      (α β : Fin g → Circle → M) (c : ℕ) (lower upper : Fin g → List (Fin c))
      (ε : Fin c → ℤˣ),
      Manifold3.IsHeegaardCode o H₁ H₂ α β lower upper ε ∧
      z = IsValue.codeValue b Λ μ (List.ofFn lower) (List.ofFn upper) ε

end Kuperberg
