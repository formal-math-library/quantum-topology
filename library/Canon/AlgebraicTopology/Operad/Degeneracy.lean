/-
The basepoint-insertion maps of an operad.
-/
import Canon.AlgebraicTopology.Operad.Monad

/-!
# Basepoint-insertion maps of an operad

Let `C` be an operad of spaces with `C(0)` a point `∗`, unit `1 ∈ C(1)` and composition `γ`.  For
`0 ≤ i < j` the map `σᵢ : C(j) → C(j - 1)` is `σᵢ(c) = γ(c; sᵢ)`, where
`sᵢ = (1, …, 1, ∗, 1, …, 1)` has the point in position `i + 1`, counted from 1.  In the
endomorphism operad of a based space `X`, `σᵢ(c) = c ∘ sᵢ`, where `sᵢ : X^{j-1} → X^j` inserts
the basepoint as the coordinate `i + 1`.

## Main definitions

* `Operad.degeneracy C i`: the map `σᵢ : C(j + 1) → C(j)`, for `i : Fin (j + 1)`.
-/

universe u

open scoped BigOperators

namespace Operad

variable (C : Operad.{u})

/-- The arities of the entries of `sᵢ = (1, …, 1, ∗, 1, …, 1)`, which are `0` at the index `i`
and `1` at the other indices, add up to `j`. -/
theorem sum_arity_pointOrUnit {j : ℕ} (i : Fin (j + 1)) :
    (∑ l : Fin (j + 1), cond (decide (l = i)) 0 1) = j := by
  simp only [Fin.sum_univ_succAbove _ i, decide_true, cond_true, Fin.succAbove_ne,
    decide_false, cond_false, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, zero_add]

/-- The basepoint-insertion map `σᵢ : C(j + 1) → C(j)` of an operad `C`, for `i : Fin (j + 1)`:
`σᵢ(c) = γ(c; sᵢ)`, where the entry of index `i` of `sᵢ = (1, …, 1, ∗, 1, …, 1)` is the point `∗`
of `C(0)` and its other entries are the unit `1 ∈ C(1)`; so `∗` is in position `i + 1`, counted
from 1.  The arities of the entries of `sᵢ` add up to `j`, and `γ(c; sᵢ)` is read in `C(j)` along
this equality.

See more: may-geometry-iterated-loop-spaces p.12; may-geometry-iterated-loop-spaces p.12 -/
def degeneracy {j : ℕ} (i : Fin (j + 1)) (c : C.ops (j + 1)) : C.ops j :=
  sum_arity_pointOrUnit i ▸
    C.comp (fun l => cond (decide (l = i)) 0 1) c fun l => C.toData.pointOrUnit (decide (l = i))

end Operad
