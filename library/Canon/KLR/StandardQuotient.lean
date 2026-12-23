/-
The standard quotients of the projective modules of Webster's tensor product algebra, after
Webster, Knot invariants and higher representation theory, §5.
-/
import Canon.KLR.StendhalBlocks
import Canon.KLR.StendhalDominance
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Module.Opposite
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.Span.Defs

/-!
# The standard quotients `S_α` of Webster's tensor product algebra

The red strands of a Stendhal triple `(i, κ)` cut its black strands into blocks, and the root
function `α_{i,κ}` of the triple sends each block to the sum of the simple roots of its
strands. The triples with a given root function `α` differ by permutations of the black strands
inside the blocks; the sum `e_α` of their idempotents is an idempotent of `T^λ`, and
`e_α T^λ` is the direct sum of their projective modules `P^i_κ = e(i, κ) T^λ`. The standard
quotient `S_α` is the largest quotient of `e_α T^λ` that receives no nonzero homomorphism from
a projective module `P^{i'}_{κ'}` with a higher root function `α_{i',κ'} > α`, in the dominance
order.

## Main definitions

* `KLR.TensorProductAlgebra.standardQuotient α Q lam s`: the standard quotient
  `S_α = e_α T^λ / N_α`, for the root function `α` of the triple `s`.
* `KLR.TensorProductAlgebra.standardQuotient.rootFunction α s`: the root function of the triple
  `s`.
* `KLR.TensorProductAlgebra.standardQuotient.rootIdem α Q lam s`: the idempotent `e_α`.
* `KLR.TensorProductAlgebra.standardQuotient.kernel α Q lam s`: the submodule `N_α` of
  `e_α T^λ`.
* `KLR.TensorProductAlgebra.standardQuotient.mk α Q lam s`: the quotient map `e_α T^λ → S_α`.
-/

universe u v w

namespace KLR

namespace TensorProductAlgebra

variable {I : Type u} {X : Type w} [AddCommGroup X] {k : Type v} [CommRing k] (α : I → X)
  (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I}

/-- The additive group of a right submodule of `T^λ`. This is `Submodule.addCommGroup`, stated
for `T^λ`: the ring structure of `T^λ` is the one of `RingQuot`, which instance search does not
find behind the name `TensorProductAlgebra`. -/
instance rightSubmoduleAddCommGroup
    (p : Submodule (TensorProductAlgebra Q lam ν)ᵐᵒᵖ (TensorProductAlgebra Q lam ν)) :
    AddCommGroup p :=
  Submodule.addCommGroup p

namespace standardQuotient

/-- The root function `α_{i,κ}` of the Stendhal triple `s = (i, κ)`, for a family `α` of
elements of an abelian group `X`, the simple roots: its value at `m = 0, …, l` is the sum of
the simple roots `α j` of the labels `j` of the black strands in the `m`-th black block of `s`;
the block `0` is on the left of all red strands and the block `m ≥ 1` follows the `m`-th red
strand.

See more: webster-knot-invariants-higher-rep p.48
See more: webster-knot-invariants-higher-rep p.48
Convention: red strands and blocks are counted so that the value at `0` belongs to the strands left of all red strands and the value at `l` to those right of all of them; the index range printed in the source is one off from this. -/
def rootFunction {lam : Fin l → I → ℕ} (s : StendhalTriple lam ν) (m : Fin (l + 1)) : X :=
  ((s.blackBlock m).map α).sum

/-- The idempotent `e_α` of `T^λ`, where `α` is the root function of the Stendhal triple `s`:
the sum of the idempotents `e(t)` of the triples `t` whose root function is that of `s`. It
acts as the identity on the projective modules `e(t) T^λ` of these triples and as zero on
those of the other triples. -/
noncomputable def rootIdem (s : StendhalTriple lam ν) : TensorProductAlgebra Q lam ν :=
  ∑ᶠ (t : StendhalTriple lam ν) (_ : rootFunction α t = rootFunction α s), idem Q lam t

/-- The submodule `N_α` of the right module `e_α T^λ`, where `α` is the root function of the
Stendhal triple `s`: the smallest submodule that contains the image of every homomorphism of
right modules `e(t) T^λ → e_α T^λ`, for the triples `t` whose root function is higher than
`α`: `s ≤ t` in the dominance preorder, and the root function of `t` is not `α`. -/
def kernel (s : StendhalTriple lam ν) :
    Submodule (TensorProductAlgebra Q lam ν)ᵐᵒᵖ
      (Submodule.span (TensorProductAlgebra Q lam ν)ᵐᵒᵖ {rootIdem α Q lam s}) :=
  ⨆ (t : StendhalTriple lam ν)
    (_ : (StendhalTriple.dominancePreorder α lam).le ⟨ν, s⟩ ⟨ν, t⟩ ∧
      rootFunction α t ≠ rootFunction α s)
    (f : Submodule.span (TensorProductAlgebra Q lam ν)ᵐᵒᵖ {idem Q lam t} →ₗ[
      (TensorProductAlgebra Q lam ν)ᵐᵒᵖ]
      Submodule.span (TensorProductAlgebra Q lam ν)ᵐᵒᵖ {rootIdem α Q lam s}),
    LinearMap.range f

end standardQuotient

/-- The **standard quotient** `S_α` of Webster's tensor product algebra `T^λ`, where `α` is the
root function of the Stendhal triple `s`, for a family `α` of simple roots in an abelian group
`X`. Let `e_α` be the sum of the idempotents `e(t)` of the triples `t` with the root function
of `s`, so that the right ideal `e_α T^λ` is the direct sum of the projective modules
`P_t = e(t) T^λ` of these triples. Then `S_α = e_α T^λ / N_α`, where `N_α` is the smallest
submodule of `e_α T^λ` that contains the image of every homomorphism `P_t → e_α T^λ` of right
modules from the projective module of a triple `t` with a higher root function: `s ≤ t` in the
dominance preorder `KLR.StendhalTriple.dominancePreorder`, which compares, for each red strand,
the sums of the simple roots of the black strands on its left, and the root function of `t` is
not that of `s`.

See more: webster-knot-invariants-higher-rep p.49
See more: webster-knot-invariants-higher-rep p.48
See more: webster-knot-invariants-higher-rep p.49
Convention: the root function α is given by a triple s that has it, and S_α depends on s only through it; the black labels ν are fixed, so (i', κ') runs over the triples of the block of ν of T^λ; right modules are modules over the opposite ring; the weights μ_i of the source are not defined here. -/
abbrev standardQuotient (s : StendhalTriple lam ν) : Type (max u v) :=
  Submodule.span (TensorProductAlgebra Q lam ν)ᵐᵒᵖ {standardQuotient.rootIdem α Q lam s} ⧸
    standardQuotient.kernel α Q lam s

/-- The quotient map `e_α T^λ → S_α`, a homomorphism of right modules over `T^λ`. -/
def standardQuotient.mk (s : StendhalTriple lam ν) :
    Submodule.span (TensorProductAlgebra Q lam ν)ᵐᵒᵖ {standardQuotient.rootIdem α Q lam s} →ₗ[
      (TensorProductAlgebra Q lam ν)ᵐᵒᵖ] standardQuotient α Q lam s :=
  (standardQuotient.kernel α Q lam s).mkQ

end TensorProductAlgebra

end KLR
