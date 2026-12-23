import Canon.Associator.DrinfeldSeries
import Canon.KashiwaraVergne.Solution

/-!
# The Alekseev–Torossian map

Alekseev, Enriquez and Torossian attach to every Drinfel'd associator `Φ` over a field of
characteristic zero a pair `(F, a)`: the tangential automorphism `F` of the free Lie algebra on
`x`, `y` that conjugates `x` by `Φ(x, -x-y)` and `y` by `e^{-(x+y)/2} Φ(y, -x-y)`, and a power
series `a` in one variable with `j(F) = tr (a(x) + a(y) - a(x + y))`. The inverse of `F`,
together with `-a`, solves the generalized Kashiwara–Vergne problem.

## Main definitions

* `KV.IsAlekseevTorossianPair Φ u a`: the pair `(exp u, a)` is an image of the Drinfel'd
  associator `Φ` under the Alekseev–Torossian map.
-/

namespace KV

variable {K : Type*} [Field K] [CharZero K]

/-- The pair `(F, a)` is an image of the Drinfel'd associator `Φ` under the Alekseev–Torossian
map, over a field `K` of characteristic zero. Here `Φ = Φ(A, B)` is a series in two
noncommuting letters, `F = exp u` is the tangential automorphism of the completed free Lie
algebra on `x`, `y` that belongs to the tangential derivation `u`, and `a` is a power series in
one variable. With `Φ(v, w)` the series `Φ` with `v` put for `A` and `w` for `B`, the
conditions are:

* `Φ` is a Drinfel'd associator with coupling constant `1`, a Drinfel'd series;
* `F(x) = g₁ x g₁⁻¹` for `g₁ = Φ(x, -(x + y))`;
* `F(y) = g₂ y g₂⁻¹` for `g₂ = e^{-(x + y)/2} Φ(y, -(x + y))`;
* `a` has no constant term and `j(F) = tr (a(x) + a(y) - a(x + y))` in the space `tr_2` of
  cyclic words in `x` and `y`, where `j` is the Jacobian cocycle.

The two equations on `x` and `y` determine `F`; the series `a` is determined up to its linear
term.

See more: standard textbooks
Convention: the element `F` of `TAut_2` is given by the tangential derivation `u` with `F = exp u`; the inverses `g₁⁻¹`, `g₂⁻¹` are taken in the algebra of series (`Ring.inverse`), where `g₁` and `g₂` are invertible as `Φ` has constant term `1`; the classes in `tr_2` do not see constant terms, so `a` is taken without constant term, as a series in the one-letter cyclic words. -/
def IsAlekseevTorossianPair (Φ : Ass K (Fin 2)) (u : tder K 2) (a : PowerSeries K) : Prop :=
  Associator.IsDrinfeldSeries Φ ∧
    tanExp (u : Fin 2 → Ass K (Fin 2)) (Ass.gen 0) =
      Ass.subst ![Ass.gen 0, -(Ass.gen 0 + Ass.gen 1)] Φ * Ass.gen 0 *
        Ring.inverse (Ass.subst ![Ass.gen 0, -(Ass.gen 0 + Ass.gen 1)] Φ) ∧
    tanExp (u : Fin 2 → Ass K (Fin 2)) (Ass.gen 1) =
      GradedCompletion.exp (-(1 / 2 : K) • (Ass.gen 0 + Ass.gen 1)) *
          Ass.subst ![Ass.gen 1, -(Ass.gen 0 + Ass.gen 1)] Φ * Ass.gen 1 *
        Ring.inverse (GradedCompletion.exp (-(1 / 2 : K) • (Ass.gen 0 + Ass.gen 1)) *
          Ass.subst ![Ass.gen 1, -(Ass.gen 0 + Ass.gen 1)] Φ) ∧
    PowerSeries.constantCoeff a = 0 ∧
    jac (u : Fin 2 → Ass K (Fin 2)) =
      tr.mk (Ass.evalSeries a (Ass.gen 0) + Ass.evalSeries a (Ass.gen 1) -
        Ass.evalSeries a (Ass.gen 0 + Ass.gen 1))

end KV
