/-
The weight of a sequence of labels of a modular Hopf algebra.
-/
import Canon.Hopf.QuantumTrace
import Canon.Hopf.Ribbon

/-!
# The weight of a sequence of labels

Let `(A, R, v)` be a ribbon Hopf algebra over a field `k`, with Drinfeld element `u` and
balancing element `g = u v⁻¹`. The quantum dimension `dim_q(a)` of a representation `a` of `A` on
a finite-dimensional vector space is the quantum trace of its identity, which is the trace of
the action of `g`. A modular Hopf algebra comes with a finite set of such representations, its
labels. Its state sums count a label `a` with the weight `s(a) = dim_q(a) / X`, where `X` is a
square root of the sum of the squares of the quantum dimensions of the labels, and a sequence of
labels with the product of the weights of its terms.

## Main definitions

* `Hopf.labelWeight k R v ρ X l`: the weight `s(l)` of the sequence `l` of labels of the family
  `ρ`.
-/

open TensorProduct

namespace Hopf

variable (k : Type*) {A : Type*} [Field k] [Ring A] [HopfAlgebra k A]

/-- The weight `s(l)` of a sequence `l = (a_1, …, a_n)` of labels, for a ribbon Hopf algebra
`(A, R, v)` over a field `k`, a family of labels, which are the representations `ρ a` of `A` on
finite-dimensional vector spaces, and an element `X` of `k`: the product `s(a_1) ⋯ s(a_n)` of
the weights `s(a) = dim_q(a) / X` of the terms of the sequence. Here `dim_q(a)` is the quantum
dimension of the label `a`, the quantum trace of the identity of `ρ a`: the trace of the action
on `ρ a` of the balancing element `g = u v⁻¹`, where `u` is the Drinfeld element of `R`.

The source takes the complex numbers for `k`, the label set of a modular Hopf algebra for the
family, and for `X` a nonzero square root of the sum of the squares of the quantum dimensions of
the labels; then the squares of the weights of the labels add up to `1`.

See more: standard textbooks
Convention: `k` is any field, the labels any family of representations, a sequence a list of indices, the empty one of weight `1`; `R`, `v`, `X` are plain data, in the source a universal R-matrix, its ribbon element and a nonzero root of `∑ dim_q²`; for `X = 0` every term has the weight `0`. -/
noncomputable def labelWeight (R : A ⊗[k] A) (v : A) {ι : Type*} {V : ι → Type*}
    [∀ a, AddCommGroup (V a)] [∀ a, Module k (V a)] [∀ a, FiniteDimensional k (V a)]
    (ρ : ∀ a, A →ₐ[k] Module.End k (V a)) (X : k) (l : List ι) : k :=
  (l.map fun a => quantumTraceB (ρ a) (balancingElement k R v) LinearMap.id / X).prod

end Hopf
