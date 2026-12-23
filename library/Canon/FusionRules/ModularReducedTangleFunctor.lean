import Canon.FusionRules.ReducedTangleFunctor
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Modular reduced tangle functors

A reduced tangle functor over a field `k` for a set of labels `L` gives every closed ribbon
tangle `t` with labelled ribbons a scalar `[t]` of `k`, as the map `[t]^1` acts on the
one-dimensional space `W^1_∅`.
The scalars of the unknot, of the Hopf link and of the unknots with framing `±1` are the quantum
dimensions `dim_q(a) = [O_a]`, the matrix `S_{ab} = [H_{a,b}]` and the scalars
`p_± = ∑_a dim_q(a) [U_±(a)]`. The functor is modular when `L` is finite, no quantum dimension
vanishes, `S` is invertible, and `D² = ∑_a dim_q(a)²` and `p_±` do not vanish.
These functors are not declared; this file has the conditions on the scalars.

## Main definitions

* `FusionRules.ModularReducedTangleFunctor.twistedUnknot`: the unknots with framing `±1`.
* `FusionRules.ModularReducedTangleFunctor.IsModularData`: the conditions on the quantum
  dimensions, the matrix `S` and the scalars of the unknots with framing `±1`.
-/

namespace FusionRules

universe u v w

/-- The unknot with the label `a` and a curl: the closure of a strand labelled `a` that crosses
itself once, over itself if `over` holds and under itself if not. With the blackboard framing
it is the unknot `U_+` with framing `+1` if `over` holds and the unknot `U_-` with framing `-1`
if not. -/
def ModularReducedTangleFunctor.twistedUnknot {M : Type u} (dual : M → M) (over : Bool) (a : M) :
    TangleWord dual [] [] :=
  .cons [] (.cup a) [] rfl rfl <|
    .cons [a] (.cup a) [dual a] rfl rfl <|
      .cons [] (if over then .crossing a a else .crossingInv a a) [dual a, dual a]
        (by cases over <;> rfl) (by cases over <;> rfl) <|
        .cons [a] (.cap a) [dual a] rfl rfl <|
          .cons [] (.cap a) [] rfl rfl (.nil [])

namespace ModularReducedTangleFunctor

variable {k : Type w} [Field k] {L : Type u} [DecidableEq L] {dual : L → L} {one : L}

/-- The conditions (ii) and (iii) of a modular reduced tangle functor on the scalars
`d a = dim_q(a)`, the matrix `S` and the scalars `uPos a = [U_+(a)]` and `uNeg a = [U_-(a)]` of
the unknots with framing `±1` and label `a`: no `d a` vanishes, the matrix `S` is invertible,
and the scalars `D² = ∑_a d(a)²`, `p_+ = ∑_a d(a) [U_+(a)]` and `p_- = ∑_a d(a) [U_-(a)]` do not
vanish. The last two are the scalars `[U_±]` of the unknots with the formal label
`ω = ∑_a dim_q(a) · a`, as `[t] = ∑_a dim_q(a) [t_a]` for a tangle `t` with a component
labelled `ω`, where `t_a` is `t` with the label `a` on that component. -/
def IsModularData [Fintype L] (d : L → k) (S : Matrix L L k) (uPos uNeg : L → k) : Prop :=
  (∀ a, d a ≠ 0) ∧ IsUnit S ∧ ∑ a, d a ^ 2 ≠ 0 ∧ ∑ a, d a * uPos a ≠ 0 ∧
    ∑ a, d a * uNeg a ≠ 0

end ModularReducedTangleFunctor

end FusionRules
