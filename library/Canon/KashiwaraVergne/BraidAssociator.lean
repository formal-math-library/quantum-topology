import Canon.KashiwaraVergne.Associator

/-!
# Drinfeld associators among the Kashiwara–Vergne associators

In the Kashiwara–Vergne theory an associator is an element of the group `KV_3` that satisfies
the pentagon equation, the inversion relation and the two hexagon equations, and a Drinfeld
associator is an associator that lies in the subgroup `T_3`, the group of the Lie algebra of
infinitesimal braids on three strands. Such an element is `Φ(t^{1,2}, t^{2,3})` for a group-like
noncommutative formal series `Φ(A, B)` in two variables.

* `KV.IsInfinitesimalBraidAssociator Φ`: the element `Φ(t^{1,2}, t^{2,3})` of `T_3` is a Drinfeld
  associator. The four equations are written out as they stand in the definition, inverses
  included; `KV.IsDrinfeldAssociator` is the same notion with the inverses in the hexagon
  equations resolved (`KV.BraidAssociatorSanity.isInfinitesimalBraidAssociator_iff`).
-/

namespace KV

variable {K : Type*} [Field K]

/-- A Drinfeld associator of the Kashiwara–Vergne theory, with coefficients in a field `K` of
characteristic zero: an element of the group `T_3` of the infinitesimal braids on three strands
which is an associator. The element is `Φ(t^{1,2}, t^{2,3})` for a group-like noncommutative
formal series `Φ(A, B)` in two variables, and, writing `Φ^{i,j,k} = Φ(t^{i,j}, t^{j,k})`, it
satisfies

* the inversion relation `Φ^{1,2,3} Φ^{3,2,1} = 1`;
* the pentagon equation `Φ^{12,3,4} Φ^{1,2,34} = Φ^{1,2,3} Φ^{1,23,4} Φ^{2,3,4}`, where the
  coproduct maps send `t^{1,2}`, `t^{2,3}` to `t^{1,3} + t^{2,3}`, `t^{3,4}` for `Φ^{12,3,4}`,
  to `t^{1,2}`, `t^{2,3} + t^{2,4}` for `Φ^{1,2,34}` and to `t^{1,2} + t^{1,3}`,
  `t^{2,4} + t^{3,4}` for `Φ^{1,23,4}`;
* the hexagon equations
  `e^{(t^{1,3} + t^{2,3})/2} = Φ^{2,1,3} e^{t^{1,3}/2} (Φ^{2,3,1})⁻¹ e^{t^{2,3}/2} Φ^{3,2,1}` and
  `e^{(t^{1,2} + t^{1,3})/2} = (Φ^{1,3,2})⁻¹ e^{t^{1,3}/2} Φ^{3,1,2} e^{t^{1,2}/2} (Φ^{3,2,1})⁻¹`.

The strands `1, 2, 3, 4` are `0, 1, 2, 3` below. Products are composites of operators on series
in three or four variables, the right factor acting first, and the inverses are inverses of
operators (`Ring.inverse`, which is zero on an operator that is not invertible; by the
inversion relation the operators `Φ^{i,j,k}` are invertible).

See more: alekseev-torossian-kashiwara-vergne-drinfeld-associators p.30
See more: alekseev-torossian-kashiwara-vergne-drinfeld-associators p.29
Convention: an element of `T_3` is given by its group-like series `Φ(A, B)` (inversion excludes a central factor); pentagon and hexagons are read on the operators by which `T_3`, `T_4` act on series, inversion as `Φ(B, A) Φ(A, B) = 1`; inverses are `Ring.inverse`, `0` on non-units (none occurs). -/
def IsInfinitesimalBraidAssociator [CharZero K] (Φ : Ass K (Fin 2)) : Prop :=
  Ass.IsGroupLike Φ ∧
    Ass.subst ![Ass.gen 1, Ass.gen 0] Φ * Φ = 1 ∧
    Ass.opEval Φ ![tupleDer (infBraid K 4 0 2 + infBraid K 4 1 2), tupleDer (infBraid K 4 2 3)] *
        Ass.opEval Φ
          ![tupleDer (infBraid K 4 0 1), tupleDer (infBraid K 4 1 2 + infBraid K 4 1 3)] =
      assocAut Φ 0 1 2 *
        Ass.opEval Φ ![tupleDer (infBraid K 4 0 1 + infBraid K 4 0 2),
          tupleDer (infBraid K 4 1 3 + infBraid K 4 2 3)] *
        assocAut Φ 1 2 3 ∧
    tanExp ((1 / 2 : K) • (infBraid K 3 0 2 + infBraid K 3 1 2)) =
      assocAut Φ 1 0 2 * tanExp ((1 / 2 : K) • infBraid K 3 0 2) *
        Ring.inverse (assocAut Φ 1 2 0) * tanExp ((1 / 2 : K) • infBraid K 3 1 2) *
        assocAut Φ 2 1 0 ∧
    tanExp ((1 / 2 : K) • (infBraid K 3 0 1 + infBraid K 3 0 2)) =
      Ring.inverse (assocAut Φ 0 2 1) * tanExp ((1 / 2 : K) • infBraid K 3 0 2) *
        assocAut Φ 2 0 1 * tanExp ((1 / 2 : K) • infBraid K 3 0 1) *
        Ring.inverse (assocAut Φ 2 1 0)

end KV
