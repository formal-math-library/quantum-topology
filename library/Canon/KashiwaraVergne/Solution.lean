import Canon.KashiwaraVergne.TanExp
import Canon.KashiwaraVergne.Tder

/-!
# The generalized Kashiwara–Vergne problem

The generalized Kashiwara–Vergne problem of Alekseev and Torossian asks for a tangential
automorphism `F` of the free Lie algebra on `x`, `y` with `F (x + y) = ch(x, y)` whose Jacobian
cocycle `j(F)` is the class of `a(x) + a(y) - a(ch(x, y))` for a power series `a` in one
variable; the series `a` without terms of degree `0` and `1` is the Duflo function of `F`. The
solutions fixed by the involution `τ` are the symmetric solutions, and every solution `F` gives
a solution `Φ_F` of the pentagon equation.

## Main definitions

* `KV.tau F`: the operator `τ(F) = R F^{2,1} e^{-t/2}`.
* `KV.pentagonSolution u`: the operator `Φ_F = (F^{12,3})⁻¹ (F^{1,2})⁻¹ F^{2,3} F^{1,23}` for
  `F = exp u`.
* `KV.IsDufloFunction u a`: the power series `a` in `s² K[[s]]` is a Duflo function of the
  tangential automorphism `exp u`.
* `KV.IsSolution u`: the tangential automorphism `exp u` solves the generalized
  Kashiwara–Vergne problem.
-/

namespace KV

variable {K : Type*} [Field K]

/-- The operator `τ(F) = R F^{2,1} e^{-t/2}` attached to an operator `F` on noncommutative formal
series in the two variables `x`, `y`. Here `R = exp r` for the tuple `r = (y, 0)`, so that
`R(x) = e^{-y} x e^{y}` and `R(y) = y`; `F^{2,1}` is `F` with `x` and `y` interchanged, the
composite of `F` with the exchange of the two variables on both sides; and `t = (y, x)`.
Products are composites of operators, the right factor acting first. The field `K` has
characteristic zero.

See more: alekseev-torossian-kashiwara-vergne-drinfeld-associators p.27
Convention: `F^{2,1}` is the conjugate of `F` by the exchange of the two variables; the source takes `F` among the solutions of the generalized Kashiwara–Vergne problem, here `τ` is defined on every linear operator on the series. -/
noncomputable def tau [CharZero K] (F : Module.End K (Ass K (Fin 2))) :
    Module.End K (Ass K (Fin 2)) :=
  tanExp ![Ass.gen 1, 0] *
    (Ass.subst ![Ass.gen 1, Ass.gen 0] * F * Ass.subst ![Ass.gen 1, Ass.gen 0]) *
    tanExp (-(1 / 2 : K) • ![Ass.gen 1, Ass.gen 0])

/-- The combination `Φ_F = (F^{12,3})⁻¹ (F^{1,2})⁻¹ F^{2,3} F^{1,23}` attached to an automorphism
`F = exp u` in two variables, as an operator on noncommutative formal series in three variables.
The four factors are the extensions of `F` to three variables: `F^{1,2}` acts as `F` on the first
two generators and fixes the third, `F^{2,3}` acts as `F` on the last two and fixes the first,
`F^{12,3}` acts on `x + y` and `z`, and `F^{1,23}` on `x` and `y + z`; they are the exponentials
of `u^{1,2}`, `u^{2,3}`, `u^{12,3}` and `u^{1,23}`, and the inverse of `exp v` is written
`exp (-v)`. Products are composites of operators, the right factor acting first. The field `K`
has characteristic zero.

This is the definition of the operator and asserts no property of it. If `F (x + y) = ch (x, y)`
it fixes `x + y + z` (`KV.pentagonSolution_apply_sum`); the further properties of the operator of
a solution of the Kashiwara–Vergne problem are theorems about it.

See more: alekseev-torossian-kashiwara-vergne-drinfeld-associators p.2, alekseev-torossian-kashiwara-vergne-drinfeld-associators p.23
Convention: only the combination (2), again numbered (27), is defined; the source forms it for an `F` with `F (x + y) = ch (x, y)`, here it is formed for `F = exp u` of every tuple `u`, and no hypothesis on `F` is part of the definition. -/
noncomputable def pentagonSolution [CharZero K] (u : Fin 2 → Ass K (Fin 2)) :
    Module.End K (Ass K (Fin 3)) :=
  tanExp (-ins ![some 0, some 0, some 1] u) * tanExp (-ins ![some 0, some 1, none] u) *
    tanExp (ins ![none, some 0, some 1] u) * tanExp (ins ![some 0, some 1, some 1] u)

variable [CharZero K]

/-- The power series `a` in one variable is a Duflo function of the tangential automorphism
`F = exp u`, for a tangential derivation `u` of the free Lie algebra on `x`, `y`: the series
`a` lies in `s² K[[s]]`, that is, it has no terms of degree `0` and `1`, and the Jacobian
cocycle of `F` is `j(F) = tr (a(x) + a(y) - a(ch(x, y)))` in the space `tr_2`, where `ch(x, y)`
is the Campbell–Hausdorff series `log (e^x e^y)`.

See more: alekseev-torossian-kashiwara-vergne-drinfeld-associators p.21
Convention: the element `F` of `TAut_2` is given by the tangential derivation `u` with `F = exp u`; the source takes `F` among the solutions of the generalized Kashiwara–Vergne problem, here the equation is asked of every `u`. -/
def IsDufloFunction (u : tder K 2) (a : PowerSeries K) : Prop :=
  PowerSeries.X ^ 2 ∣ a ∧
    jac (u : Fin 2 → Ass K (Fin 2)) =
      tr.mk (Ass.evalSeries a (Ass.gen 0) + Ass.evalSeries a (Ass.gen 1) -
        Ass.evalSeries a (ch (Ass.gen 0) (Ass.gen 1)))

/-- The tangential automorphism `F = exp u`, for a tangential derivation `u` of the free Lie
algebra on `x`, `y`, solves the generalized Kashiwara–Vergne problem:

* `F (x + y) = ch(x, y)`, the Campbell–Hausdorff series `log (e^x e^y)`;
* the Jacobian cocycle `j(F)` lies in the image of the map `δ̃` that sends `tr (a(x))`, for a
  power series `a` in one variable, to `tr (a(x) + a(y) - a(ch(x, y)))` in the space `tr_2`.
  The map `δ̃` kills the terms of degree `0` and `1` of `a`, so its image is that of the
  series in `s² K[[s]]`: some power series is a Duflo function of `F`.

See more: alekseev-torossian-kashiwara-vergne-drinfeld-associators p.19, alekseev-torossian-kashiwara-vergne-drinfeld-associators p.7
Convention: the element `F` of `TAut_2` is given by the tangential derivation `u` with `F = exp u`. -/
def IsSolution (u : tder K 2) : Prop :=
  tanExp (u : Fin 2 → Ass K (Fin 2)) (Ass.gen 0 + Ass.gen 1) = ch (Ass.gen 0) (Ass.gen 1) ∧
    ∃ a : PowerSeries K, IsDufloFunction u a

end KV
