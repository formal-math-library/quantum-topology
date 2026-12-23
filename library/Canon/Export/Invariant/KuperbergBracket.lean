/-
The bracket of Kuperberg of a diagram code, before normalisation.
-/
import Canon.Kuperberg.Invariant
import Canon.Manifold3.HeegaardCode
import Mathlib.LinearAlgebra.Trace

/-!
# Kuperberg's bracket

Kuperberg attaches to the code of a diagram of lower and upper circles the contraction of the
tensors of a finite-dimensional Hopf algebra `H`, the closing vector and form being traces: on an
upper circle the trace of left multiplication on `H`, on a lower circle the element of `H` that
is the trace of left convolution on the dual of `H`.

## Main definitions

* `Export.kuperbergBracket.traceVector b`: that element.
* `Export.kuperbergBracket b lower upper ε`: the bracket of a code.
* `Export.IsKuperbergBracket b o U V α β z`: `z` is the bracket of a diagram.
-/

open scoped TensorProduct Manifold ContDiff

namespace Export

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {ι : Type*} [Fintype ι]

/-- The element of `H` whose value under a linear form `φ` is the trace of `ψ ↦ φ * ψ` on the dual
of `H`, written in a basis `b` as `∑ i, (id ⊗ b.coord i) (Δ (b i))`; it does not depend on `b`. -/
noncomputable def kuperbergBracket.traceVector (b : Module.Basis ι k H) : H :=
  ∑ i, TensorProduct.rid k H ((b.coord i).lTensor H (Coalgebra.comul (R := k) (b i)))

/-- The contraction that Kuperberg's `H`-bracket attaches to a code `(lower, upper, ε)`, computed
in a basis `b` of `H`. Each circle lists its crossings from a base point along its direction. A
lower circle gives the iterated coproduct of the trace vector of `H`; an upper circle gives the
trace of left multiplication by the product, in order, of the elements at its crossings; a
crossing of sign `-1` applies the antipode and one of sign `1` the identity. All is contracted
along the crossings. -/
noncomputable def kuperbergBracket {X : Type*} [Fintype X] [DecidableEq X]
    (b : Module.Basis ι k H) (lower upper : List (List X)) (ε : X → ℤˣ) : k :=
  Kuperberg.IsValue.codeValue b (kuperbergBracket.traceVector b)
    (LinearMap.trace k H ∘ₗ LinearMap.mul k H) lower upper ε

/-- The scalar `z` is a value of Kuperberg's `H`-bracket on the Heegaard diagram `(α, β)` of the
oriented 3-manifold `M`, the circles lying on the surface `U ∩ V` of a splitting with lower
handlebody `U`: some code of the diagram, in which every crossing is transverse, has the
contraction `z`. On a lower circle stands the element whose value at a form `φ` is the trace of
left convolution by `φ` on the dual of `H`, through the iterated coproduct; on an upper circle the
trace of left multiplication on `H`, through the iterated product; at a crossing of sign `-1`
the antipode.

See more: G. Kuperberg, Involutory Hopf algebras and 3-manifold invariants, Internat. J. Math. 2 (1991)
Convention: not normalised: a circle without crossings gives `dim H`, so the invariant is the bracket over `(dim H) ^ g`; a relation, uniqueness not asserted; crossings are read from the circles' base points and directions; `H` is any finite free Hopf algebra with a basis, the source's being involutory. -/
def IsKuperbergBracket {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace F]
    {I : ModelWithCorners ℝ E F} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace F M]
    [IsManifold I ∞ M] (b : Module.Basis ι k H) (o : Manifold.Orientation I M) {g : ℕ}
    (U V : Set M) (α β : Fin g → Circle → M) (z : k) : Prop :=
  ∃ (n : ℕ) (lower upper : Fin g → List (Fin n)) (ε : Fin n → ℤˣ),
    Manifold3.IsHeegaardCode o U V α β lower upper ε ∧
      z = kuperbergBracket b (List.ofFn lower) (List.ofFn upper) ε

end Export
