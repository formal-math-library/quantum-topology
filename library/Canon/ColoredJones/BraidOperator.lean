import Canon.Braid.Perm
import Canon.ColoredJones.StateSum
import Canon.Lemmas.ColoredJones.BraidWord
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The operator of a braid on a tensor product of the modules `V(n)`

Garoufalidis and Lê attach to a braid `β` on `m` strands, whose strands carry colours
`n₁, …, n_m`, an operator `τ(β)` between tensor products of the modules `V(nᵢ)` of quantum `sl₂`.
A generator of the braid group acts by the braiding operator on two neighbouring factors, its
inverse by the inverse braiding operator, and a product of braids by the composite of the
operators of its factors.  The module `Canon.ColoredJones.StateSum` has the entries
`ColoredJones.tau` of the operator of a word in the generators and their inverses.  Two words of
one braid have the same entries (`ColoredJones.existsUnique_tau_of_braid_fin`); this file gives
the operator of the braid itself, as a linear map between the tensor products.

## Main definition

* `ColoredJones.braidOperator β n`: the linear map `τ(β)(n₁, …, n_m)`.
-/

open LaurentPolynomial

open scoped TensorProduct

namespace ColoredJones

/-- The operator `τ(β) = τ(β)(n₁, …, n_m)` of a braid `β` of the braid group `B_m` whose strands
carry the colours `n`: a linear map from `V(n 0) ⊗ ⋯ ⊗ V(n (m-1))` to the tensor product of the
same spaces in the order in which the strands end, whose factor in position `j` is
`V(n (π⁻¹ j))` for the permutation `π = toPerm m β` of the braid.  Here `V(k)` is the space of
dimension `k` with the basis `e_0, …, e_{k-1}` over the field `ℚ(v^{1/2})`, on which the braiding
operators `B₊(n₁, n₂)` and `B₋(n₁, n₂)` of quantum `sl₂`, from `V(n₁) ⊗ V(n₂)` to
`V(n₂) ⊗ V(n₁)`, act.

Two rules determine these operators.  A generator `σ_i` acts by `B₊`, and its inverse by `B₋`,
on the factors in the positions `i` and `i + 1`, and both act by the identity on the other
factors.  The operator of a product `β' β''` is the composite `τ(β') τ(β'')`, in which `τ(β')`
is taken at the colours at the end of `β''`.  Hence a word in the generators and their inverses
that represents `β` gives `τ(β)` as the composite of the operators of its letters, the last
letter acting first; `ColoredJones.tau w n a b` is the entry of this composite for the word `w`,
and all words of `β` give the same entries.  So the coefficient of `e_b` in `τ(β) e_a` is the
common value of `ColoredJones.tau w n a b` over the words `w` of `β`; there is exactly one such
value, by the lemma named in the term.  On no strand the operator is the identity of the field.

See more: garoufalidis-le-q-holonomic p.11
See more: garoufalidis-le-q-holonomic p.12
See more: garoufalidis-le-q-holonomic p.11
See more: garoufalidis-le-q-holonomic p.12
Convention: `T` is `v^{1/2}` and the field is the fraction field of `LaurentPolynomial ℤ`; strands and generators are numbered from 0; the source's `β̄` is the inverse of `toPerm m β`, as the rule for products needs; `B₋` is built from `f₋`, as in `ColoredJones.tau`. -/
noncomputable def braidOperator {m : ℕ} (β : Braid.BraidGroup m) (n : Fin m → ℕ) :
    (⨂[FractionRing ℤ[T;T⁻¹]] j, (Fin (n j) → FractionRing ℤ[T;T⁻¹])) →ₗ[FractionRing ℤ[T;T⁻¹]]
      ⨂[FractionRing ℤ[T;T⁻¹]] j,
        (Fin (n ((Braid.BraidGroup.toPerm m β)⁻¹ j)) → FractionRing ℤ[T;T⁻¹]) :=
  Matrix.toLin (Basis.piTensorProduct fun j => Pi.basisFun (FractionRing ℤ[T;T⁻¹]) (Fin (n j)))
    (Basis.piTensorProduct fun _ => Pi.basisFun (FractionRing ℤ[T;T⁻¹]) (Fin _))
    (Matrix.of fun b a =>
      algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (Exists.choose
        (show ∃! x : ℤ[T;T⁻¹], ∀ w : List (Fin (m - 1) × Bool),
          Braid.BraidGroup.mk m (FreeGroup.mk w) = β →
            tau w n (fun j => (a j : ℕ)) (fun j => (b j : ℕ)) = x
        from existsUnique_tau_of_braid_fin β n a b)))

end ColoredJones
