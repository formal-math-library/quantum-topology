import Canon.Braid.Perm
import Canon.ColoredJones.StateSum
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# The broken quantum trace of a braid

Garoufalidis and Lê compute the coloured Jones function of a knot from a braid with its first
strand cut open.  The strands of a braid `β` on `m` strands carry the colours `n₁, …, n_m`, the
operator `τ(β)` of the braid goes from `V(n₁) ⊗ ⋯ ⊗ V(n_m)` to the tensor product of the same
modules in the order in which the strands end, and `τ̃(β) = τ(β) K⁻¹`.  The quantum trace of the
braid is the sum of all the diagonal entries of `τ̃(β)`.  In the broken quantum trace the first
strand is not traced: only the diagonal entries whose first label is `0` are summed.

## Main definitions

* `ColoredJones.brokenQuantumTrace w n`: the broken quantum trace `tr_q'(β)(n₁, …, n_m)` of the
  braid of the word `w`, a function of the colours of the `m` strands.
* `ColoredJones.brokenJonesFunction w c`: the function `J_β'`, the broken quantum trace at the
  colourings that are constant along the cycles of the permutation of the braid, as a function
  of the colours `c` of the cycles.
-/

open LaurentPolynomial

namespace ColoredJones

/-- The broken quantum trace `tr_q'(β)(n₁, …, n_m)` of the braid `β` of a word `w` on `m`
strands whose positions carry the colours `n`.  The operator `τ(β)` (`ColoredJones.tau`) maps
`V(n₁) ⊗ ⋯ ⊗ V(n_m)`, with basis the tensors `e_a` of the label tuples `a` with `a i < n i`, to
the tensor product of the same modules in the order of the colours at the end of the word, and
`τ̃(β) = τ(β) K⁻¹`, where `K` multiplies `e_a` by `v ^ (∑ i, (n i - 1 - 2 a i))`.  The broken
quantum trace is the sum of the diagonal entries `τ̃(β)^a_a` over the label tuples `a` of the
source whose first label is `0`: the first strand is not traced and carries `e_0`, the other
labels run over `0 ≤ a i < n i`.  A diagonal entry whose label tuple `a` is not the label of a
basis vector of the target, because some `a i` is not below the colour at the end of the word
in position `i`, counts as `0`.

See more: garoufalidis-le-q-holonomic p.13
See more: garoufalidis-le-q-holonomic p.13
Convention: `T` stands for `v^{1/2}`, so `K⁻¹` multiplies `e_a` by `T ^ (-2 ∑ i, (n i - 1 - 2 a i))`; the braid is given by a word as in `ColoredJones.tau`, and its first strand is the one in position 0; a colour 0 stands for the zero module, so the value is 0 when the first strand has the colour 0; there is at least one strand. -/
noncomputable def brokenQuantumTrace {m : ℕ} [NeZero m] (w : List (Fin (m - 1) × Bool))
    (n : Fin m → ℕ) : LaurentPolynomial ℤ :=
  ∑ a ∈ states n with (∀ i : Fin m, i.val = 0 → a i = 0) ∧ a ∈ states (colourAfter w n),
    tau w n a a * T (-(2 * ∑ i, ((n i : ℤ) - 1 - 2 * (a i : ℤ))))

/-- The function `J_β'` of the braid `β` of a word `w` on `m` strands: the restriction of the
broken quantum trace `tr_q'(β)` to the colourings `n` of the strands with `n i = n (β̄ i)` for
all `i`, where `β̄` is the permutation of the braid.  Such a colouring is constant along every
cycle of `β̄`, so that it is given by one colour for each cycle, and `J_β'` is a function of as
many variables as `β̄` has cycles: `brokenJonesFunction w c` is the broken quantum trace at the
colouring in which the strand in position `i` carries the colour `c` of the cycle of `i`.

See more: garoufalidis-le-q-holonomic p.13
See more: garoufalidis-le-q-holonomic p.13
Convention: the cycles of the permutation `β̄` of the braid of the word, fixed points included, are the classes of the positions for the relation `Equiv.Perm.SameCycle` of `β̄`, and the variables of `J_β'` are indexed by these classes. -/
noncomputable def brokenJonesFunction {m : ℕ} [NeZero m] (w : List (Fin (m - 1) × Bool))
    (c : Quotient (Equiv.Perm.SameCycle.setoid
      (Braid.BraidGroup.toPerm m (Braid.BraidGroup.mk m (FreeGroup.mk w)))) → ℕ) :
    LaurentPolynomial ℤ :=
  brokenQuantumTrace w fun i => c (Quotient.mk _ i)

end ColoredJones
