import Canon.KLR.DividedSequenceIdempotent
import Canon.KLR.StendhalJuxtaposition

/-!
# The idempotent of a divided-power sequence among red strands

For a divided-power sequence `i = i₁^(ϑ₁) ⋯ i_n^(ϑ_n)`, a list `lam = (λ₁, …, λ_ℓ)` of weights
on red strands and a weakly increasing map `κ` that tells how many entries of `i` stand on the
left of each red strand, this file defines Webster's element `e(i, κ)` of the algebra `T̃^λ` of
Stendhal diagrams modulo local relations: the idempotents of Khovanov and Lauda of the blocks
into which the red strands cut `i`, placed side by side between the red strands.

## Main definitions

* `KLR.StendhalAlgebra.block w κ j`: the `j`-th black block of the sequence `w`.
* `KLR.StendhalAlgebra.dividedIdem Q lam w κ`: the element `e(i, κ)`.
-/

universe u v

open scoped TensorProduct

namespace KLR

namespace StendhalAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin l → I → ℕ)

namespace dividedIdem

/-- The `j`-th black block of a divided-power sequence `w` cut by `ℓ` red strands, where
`κ m` is the number of entries of `w` on the left of the `m`-th red strand: the entries
number `κ (j - 1), …, κ j - 1` of `w`, counted from `0`, with `0` in the place of `κ (-1)` and
the length of `w` in the place of `κ ℓ`. So the block `0` has the first `κ 0` entries, the
block `j` the next `κ j - κ (j - 1)` entries, and the block `ℓ` the remaining ones. -/
def block (w : List (I × ℕ)) (κ : Fin l →o Fin (w.length + 1)) (j : Fin (l + 1)) :
    List (I × ℕ) :=
  (w.take (if h : (j : ℕ) < l then (κ ⟨j, h⟩ : ℕ) else w.length)).drop
    (if h : (j : ℕ) = 0 then 0 else (κ ⟨j - 1, by omega⟩ : ℕ))

end dividedIdem

open dividedIdem

/-- Webster's element `e(i, κ)` of `T̃^λ` for a divided-power sequence
`i = i₁^(ϑ₁) ⋯ i_n^(ϑ_n)`, given as the list `w` of the pairs `(i_a, ϑ_a)`, the weights
`lam = (λ₁, …, λ_ℓ)` of the red strands and a weakly increasing map `κ` from the red strands to
`{0, …, n}`: `κ m` is the number of entries of `i` on the left of the `m`-th red strand. The
red strands cut `i` into the black blocks `i₀, …, i_ℓ` (`block w κ j`): the first `κ 0`
entries, then the next `κ 1 - κ 0` entries, and so on, the last block being what remains.
Each block is a divided-power sequence, of weight `ν_j` (`KLRAlgebra.divContent`), with its
idempotent `e(i_j)` of Khovanov and Lauda in `R(ν_j)` (`KLRAlgebra.dividedSeqIdem`), and
`e(i, κ) = ℘_ν (e(i₀) ⊗ ⋯ ⊗ e(i_ℓ))`, where `℘_ν : R(ν₀) ⊗ ⋯ ⊗ R(ν_ℓ) → T̃^λ`
(`ofTensorKLR`) places diagrams side by side with a red strand between each two neighbours.

See more: webster-knot-invariants-higher-rep p.35
See more: webster-knot-invariants-higher-rep p.35
Convention: red strands and entries are counted from 0: the red strand m carries λ_{m+1} and κ m is the source's κ(m+1); the value lies in the block of T̃^λ with black labels ν₀ + ⋯ + ν_ℓ; an entry i^(ϑ) is ϑ black strands, ϑ = 0 allowed (no strand); any commutative ground ring. -/
noncomputable def dividedIdem (w : List (I × ℕ)) (κ : Fin l →o Fin (w.length + 1)) :
    StendhalAlgebra Q lam (∑ j, KLRAlgebra.divContent (block w κ j)) :=
  ofTensorKLR Q lam (fun j => KLRAlgebra.divContent (block w κ j))
    (PiTensorProduct.tprod k fun j => KLRAlgebra.dividedSeqIdem Q (block w κ j))

end StendhalAlgebra

end KLR
