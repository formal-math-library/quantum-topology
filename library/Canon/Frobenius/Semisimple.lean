/-
The semisimple commutative Frobenius algebra with given traces of its projectors.
-/
import Canon.Frobenius.Category
import Canon.Lemmas.Frobenius.Diagonal

/-!
# Semisimple commutative Frobenius algebras

A commutative Frobenius algebra over a field `k` that is semisimple, with all its simple factors
equal to `k`, is a direct sum `⨁ i, k P_i` of copies of `k` spanned by orthogonal idempotents
`P_i`, the projectors, and its Frobenius structure is determined by the traces `θ i` of the
projectors, which are nonzero scalars.  This file builds the algebra with given traces.

## Main definitions

* `CommFrobAlgCat.ofTraces θ`: the semisimple commutative Frobenius algebra whose projectors
  `P_i` have the traces `θ i`.
-/

universe u v

namespace CommFrobAlgCat

open Classical in
/-- The **semisimple commutative Frobenius algebra with projector traces `θ`**: the algebra
`⨁ i, k P_i` of the functions on a finite set `ι` with values in a field `k`, where the
projector `P_i` is the function that is `1` at `i` and `0` elsewhere, so that
`P_i P_j = δ_{ij} P_i`, with the trace (the counit) `f ↦ ∑ i, θ i * f i`, for which `P_i` has
the trace `θ i`, and with the coproduct `P_i ↦ (θ i)⁻¹ • P_i ⊗ P_i`.  Its Euler class is
`∑ i, (θ i)⁻¹ • P_i`, and the trace of the `g`-th power of the Euler class is
`∑ i, θ i ^ (1 - g)`.

See more: teleman-five-lectures-tft p.3
Convention: the traces of the projectors must be nonzero, as the source says; a trace `θ i` that is zero is replaced by `1`.  The field is arbitrary; the source's is the field of complex numbers. -/
noncomputable def ofTraces {k : Type u} [Field k] {ι : Type v} [Fintype ι] [DecidableEq ι]
    (θ : ι → k) : CommFrobAlgCat.{u, max u v} k :=
  @CommFrobAlgCat.mk k _ (ι → k) _ _
    (Frobenius.Diagonal.coalgebra fun i => if h : θ i = 0 then 1 else Units.mk0 (θ i) h)
    (Frobenius.Diagonal.frobeniusAlgebra _)

end CommFrobAlgCat
