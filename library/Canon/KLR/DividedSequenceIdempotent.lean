/-
The idempotent of a divided-power sequence in a Khovanov–Lauda–Rouquier algebra.
-/
import Canon.KLR.GrothendieckRing
import Canon.KLR.Juxtaposition
import Canon.KLR.NilIdempotent

/-!
# The idempotent of a divided-power sequence

A divided-power sequence `i = i₁^(n₁) i₂^(n₂) ⋯ i_r^(n_r)` of weight
`ν = n₁ i₁ + ⋯ + n_r i_r ∈ ℕ[I]` has an idempotent `1_i` in the Khovanov–Lauda–Rouquier algebra
`R(ν)`: the idempotents `e_{i_a,n_a}` of the nilHecke rings on `n_a` strands of the colour
`i_a`, placed side by side from left to right.

## Main definitions

* `KLRAlgebra.dividedSeqIdem Q w`: the idempotent `1_i` of the divided-power sequence `w`, a
  list of pairs `(i_a, n_a)`.
-/

universe u v

open scoped TensorProduct

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

/-- The idempotent `1_i = e_{i₁,n₁} ⊗ e_{i₂,n₂} ⊗ ⋯ ⊗ e_{i_r,n_r}` of a divided-power sequence
`i = i₁^(n₁) i₂^(n₂) ⋯ i_r^(n_r)`, given as the list `w` of the pairs `(i_a, n_a)`: an element
of the Khovanov–Lauda–Rouquier algebra `R(ν)` of the weight `ν = n₁ i₁ + ⋯ + n_r i_r` of the
sequence. The factor `e_{i,n}` is the idempotent `x_1^{n-1} x_2^{n-2} ⋯ x_{n-1} τ_{w_0}` of the
nilHecke ring on `n` strands of the colour `i` (`KLRAlgebra.nilIdem`), and the tensor product
places the blocks of strands side by side, the first block on the left
(`KLRAlgebra.juxt`); the empty sequence has the idempotent `1`.

See more: khovanov-lauda-i p.27
See more: khovanov-lauda-i p.28
See more: khovanov-lauda-i p.27
Convention: a divided-power sequence of weight `ν` is a list of pairs `(i_a, n_a)` whose weight `KLRAlgebra.divContent` is `ν`, and the idempotent is an element of the algebra of that weight; the ground ring is any commutative ring and `Q` any matrix of polynomials. -/
noncomputable def dividedSeqIdem : (w : List (I × ℕ)) → KLRAlgebra Q (divContent w)
  | [] => 1
  | p :: w => juxt Q (p.2 • ({p.1} : Multiset I)) (divContent w)
      (nilIdem Q p.1 p.2 ⊗ₜ[k] dividedSeqIdem w)

end KLRAlgebra
