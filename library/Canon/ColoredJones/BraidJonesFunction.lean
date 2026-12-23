import Canon.Braid.Perm
import Canon.ColoredJones.StateSum
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# The function `J_β` of a braid

Garoufalidis and Lê obtain the coloured Jones function of a framed link from a braid `β` on `m`
strands that closes to the link.  The quantum trace `tr_q(β)(n₁, …, n_m)` is a function of the
colours of the `m` strands.  The strands in one cycle of the permutation `β̄` of the braid close
up to one component of the link and carry one colour: the colourings with `n i = n (β̄ i)` for
all `i` form the diagonal, and on the diagonal the quantum trace is a function `J_β` of one
colour for each cycle of `β̄`.  For a braid that closes to the framed link `L` it is the coloured
Jones function of `L`.

## Main definitions

* `ColoredJones.braidJonesFunction w c`: the function `J_β` of the braid of the word `w`, at the
  colours `c` of the cycles of its permutation.
-/

open LaurentPolynomial

namespace ColoredJones

/-- The function `J_β` of the braid `β` of a word `w` on `m` strands: the restriction of the
quantum trace `tr_q(β)` (`ColoredJones.quantumTraceB`) to the diagonal, the set of the
colourings `n` of the strands with `n i = n (β̄ i)` for all `i`, where `β̄` is the permutation of
the braid.  A colouring on the diagonal takes one value on each cycle of `β̄`, so `J_β` is a
function of as many variables as `β̄` has cycles: `braidJonesFunction w c` is the quantum trace
at the colouring in which the strand in position `i` carries the colour `c` of the cycle of `i`.

See more: garoufalidis-le-q-holonomic p.12
See more: garoufalidis-le-q-holonomic p.12
Convention: the cycles of the permutation `β̄` of the braid of the word, fixed points included, are the classes of the positions for the relation `Equiv.Perm.SameCycle` of `β̄`, and the variables of `J_β` are indexed by these classes, with no numbering of the cycles chosen; a colour is any natural number, and a cycle of colour 0 makes the value 0. -/
noncomputable def braidJonesFunction {m : ℕ} (w : List (Fin (m - 1) × Bool))
    (c : Quotient (Equiv.Perm.SameCycle.setoid
      (Braid.BraidGroup.toPerm m (Braid.BraidGroup.mk m (FreeGroup.mk w)))) → ℕ) :
    LaurentPolynomial ℤ :=
  quantumTraceB w fun i => c (Quotient.mk _ i)

end ColoredJones
