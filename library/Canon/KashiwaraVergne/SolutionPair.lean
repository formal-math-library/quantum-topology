import Canon.KashiwaraVergne.Solution

/-!
# Solutions of the generalized Kashiwara–Vergne problem as pairs

A solution of the generalized Kashiwara–Vergne problem is often recorded together with its Duflo
function, as a pair `(F, a)` of a tangential automorphism `F` of the free Lie algebra on `x`,
`y` and a power series `a` in one variable.

## Main definitions

* `KV.IsSolutionPair u a`: the pair `(exp u, a)` is a solution of the generalized
  Kashiwara–Vergne problem with Duflo function `a`.
-/

namespace KV

variable {K : Type*} [Field K] [CharZero K]

/-- The pair `(F, a)` is a solution of the generalized Kashiwara–Vergne problem over a field
`K` of characteristic zero. Here `F = exp u` is the tangential automorphism of the completed
free Lie algebra on `x`, `y` that belongs to the tangential derivation `u`, and `a` is a power
series in one variable `s`. The conditions are:

* `F (x + y) = log (e^x e^y)`, the Campbell–Hausdorff series of `x` and `y`;
* `a` is the Duflo function of `F`: it lies in `s² K[[s]]`, so its constant and linear terms
  vanish, and the Jacobian cocycle of `F` is
  `j(F) = tr (a(x)) + tr (a(y)) - tr (a(log (e^x e^y)))` in the space `tr_2` of cyclic words
  in `x` and `y`.

See more: standard textbooks
Convention: the element `F` of `TAut_2` is given by the tangential derivation `u` with `F = exp u`. -/
def IsSolutionPair (u : tder K 2) (a : PowerSeries K) : Prop :=
  tanExp (u : Fin 2 → Ass K (Fin 2)) (Ass.gen 0 + Ass.gen 1) = ch (Ass.gen 0) (Ass.gen 1) ∧
    IsDufloFunction u a

end KV
