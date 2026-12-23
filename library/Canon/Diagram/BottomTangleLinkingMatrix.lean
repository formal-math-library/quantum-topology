/-
The linking matrix of a bottom tangle, read off a sliced word.
-/
import Canon.Diagram.BottomTangle

/-!
# The linking matrix of a bottom tangle

The linking matrix of an `n`-component bottom tangle `T = T₁ ∪ … ∪ Tₙ` is the linking matrix of
its closure, a framed link in the 3-sphere with `n` numbered and directed components: a symmetric
matrix of integers with the linking numbers of the components off the diagonal and their framings
on it.  A bottom tangle is algebraically split when this matrix is diagonal, and algebraically
split and `0`-framed when it is zero.

## Main definitions

* `Diagram.Sliced.bottomTangleLinkingMatrix w n`: the linking matrix of the `n`-component bottom
  tangle drawn by the sliced word `w`.
-/

namespace Diagram

namespace Sliced

/-- The linking matrix of the `n`-component bottom tangle `T = T₁ ∪ … ∪ Tₙ` drawn by the sliced
word `w`: the symmetric `n × n` matrix of integers of the closure of `T`.  For `i ≠ j` its entry
`(i, j)` is the linking number of `Tᵢ` and `Tⱼ`, which is the linking number of the `i`-th and
the `j`-th component of the closure; its entry `(i, i)` is the framing of `Tᵢ`, which is the
framing of the component of the closure that closes `Tᵢ`.  The tangle is algebraically split when
this matrix is diagonal, and it is algebraically split and `0`-framed when this matrix is zero.

See more: habiro-unified-wrt p.15
See more: habiro-le-unified-simple-lie p.19
See more: habiro-le-unified-simple-lie p.19
Convention: read off the sliced diagram of the tangle, which has all crossings of the closure: a linking number is half the signed count of the crossings of two arcs, a framing the signed count of the self-crossings of an arc (blackboard framing); components are counted from `0`. -/
def bottomTangleLinkingMatrix (w : List (List Elementary)) (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  bottomLinkingMatrix w n

end Sliced

end Diagram
