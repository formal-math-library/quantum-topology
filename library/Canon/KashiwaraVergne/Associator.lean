import Canon.KashiwaraVergne.TanExp

/-!
# Drinfeld associators

A Drinfeld associator is a group-like noncommutative formal series `Φ(A, B)` in two variables
that satisfies the inversion relation, the pentagon equation and the two hexagon equations.
Following Alekseev and Torossian, the equations are read in the groups of tangential
automorphisms of the algebras of noncommutative formal series in three and four variables: the
two variables of `Φ` are replaced by the tangential derivations of the infinitesimal braids
`t^{i,j}` and of their sums. The associators of Alekseev and Torossian are the inverses of those
of Drinfeld's own paper: they start with `1 - [A, B] / 24`, Drinfeld's with `1 + [A, B] / 24`.

## Main definitions

* `KV.shuffles u v`: the shuffles of two words.
* `KV.Ass.IsGroupLike Φ`: the series `Φ` is group-like.
* `KV.assocAut Φ i j k`: the operator `Φ^{i,j,k} = Φ(t^{i,j}, t^{j,k})`.
* `KV.IsDrinfeldAssociator.hexagonDefect Φ s`, `KV.IsDrinfeldAssociator.pentagonDefect Φ`: the
  differences of the two sides of the hexagon and pentagon equations.
* `KV.IsDrinfeldAssociator Φ`: the series `Φ` is a Drinfeld associator.
-/

namespace KV

/-- The shuffles of the word `a :: u` with a word `v`, given the function `r` listing the
shuffles of `u` with any word. -/
def shufflesAux {X : Type*} (a : X) (u : List X) (r : List X → List (List X)) :
    List X → List (List X)
  | [] => [a :: u]
  | b :: v => (r (b :: v)).map (a :: ·) ++ (shufflesAux a u r v).map (b :: ·)

/-- The list of all shuffles of two words `u` and `v`: the words obtained by interleaving the
letters of `u` and the letters of `v`, keeping the order of the letters of `u` and the order of
the letters of `v`. Each way of interleaving gives one entry of the list, so a word may occur
several times; there are `(u.length + v.length).choose u.length` entries. -/
def shuffles {X : Type*} : List X → List X → List (List X)
  | [] => fun v => [v]
  | a :: u => shufflesAux a u (shuffles u)

variable {K : Type*} [Field K]

/-- A noncommutative formal series `Φ` is group-like when its constant term is `1` and
`Δ Φ = Φ ⊗ Φ`, where `Δ` is the coproduct of the algebra of noncommutative formal series for
which every letter `x` is primitive, `Δ x = x ⊗ 1 + 1 ⊗ x`. The coefficient of `u ⊗ v` in `Δ Φ`
is the sum of the coefficients in `Φ` of the shuffles of the words `u` and `v`, so the condition
reads: for all words `u` and `v`, the product of the coefficients of `u` and of `v` is the sum
of the coefficients of their shuffles. That these relations say the same as `Δ Φ = Φ ⊗ Φ` is
`KV.Ass.isGroupLike_iff_comul`.

See more: standard textbooks -/
def Ass.IsGroupLike {X : Type*} (Φ : Ass K X) : Prop :=
  Ass.coeff [] Φ = 1 ∧ ∀ u v : List X,
    Ass.coeff u Φ * Ass.coeff v Φ = ((shuffles u v).map fun w => Ass.coeff w Φ).sum

/-- The operator `Φ^{i,j,k} = Φ(t^{i,j}, t^{j,k})` on noncommutative formal series in `n` variables
attached to a series `Φ(A, B)` in two variables and three strands `i`, `j`, `k`; for a group-like
series `Φ = exp φ` it is the source's tangential automorphism `exp φ(t^{i,j}, t^{j,k})`
(`KV.assocAut_eq_tanExp`), the image of `Φ^{1,2,3}` (`KV.assocAut_eq_tanExp_ins`). It is the value
of `Φ` at the tangential derivations of the infinitesimal braids `t^{i,j}` and `t^{j,k}`. On the
associators `Φ ↦ Φ^{1,2,3}` is a bijection to those in `T_3`:
`KV.bijOn_assocAut_isDrinfeldAssociator`.

See more: alekseev-torossian-kashiwara-vergne-drinfeld-associators p.32, alekseev-torossian-kashiwara-vergne-drinfeld-associators p.30
Convention: the element `Φ(t^{i,j}, t^{j,k})`, as the source writes elements of `T_3`, not the action (33) on them; the source takes `Φ` group-like and `i`, `j`, `k` distinct, here any series and strands are allowed (`t^{i,i}` is zero); `Φ` is evaluated at the two derivations as operators (`KV.Ass.opEval`). -/
noncomputable def assocAut {n : ℕ} (Φ : Ass K (Fin 2)) (i j k : Fin n) :
    Module.End K (Ass K (Fin n)) :=
  Ass.opEval Φ ![tupleDer (infBraid K n i j), tupleDer (infBraid K n j k)]

/-- The operator `e^{a/2}` on noncommutative formal series in `n` variables: the tangential
automorphism of half the tuple `a`. -/
noncomputable def IsDrinfeldAssociator.expHalf {n : ℕ} (a : Fin n → Ass K (Fin n)) :
    Module.End K (Ass K (Fin n)) :=
  tanExp ((1 / 2 : K) • a)

/-- The difference of the two sides of the hexagon equation for three strands `i = s 0`,
`j = s 1`, `k = s 2` among `n`, an operator on series in `n` variables:
`e^{(t^{i,k} + t^{j,k})/2} - Φ^{j,i,k} e^{t^{i,k}/2} Φ^{i,k,j} e^{t^{j,k}/2} Φ^{k,j,i}`. -/
noncomputable def IsDrinfeldAssociator.hexagonDefect {n : ℕ} (Φ : Ass K (Fin 2))
    (s : Fin 3 → Fin n) : Module.End K (Ass K (Fin n)) :=
  expHalf (infBraid K n (s 0) (s 2) + infBraid K n (s 1) (s 2)) -
    assocAut Φ (s 1) (s 0) (s 2) * expHalf (infBraid K n (s 0) (s 2)) *
      assocAut Φ (s 0) (s 2) (s 1) * expHalf (infBraid K n (s 1) (s 2)) *
      assocAut Φ (s 2) (s 1) (s 0)

/-- The difference `Φ^{12,3,4} Φ^{1,2,34} - Φ^{1,2,3} Φ^{1,23,4} Φ^{2,3,4}` of the two sides of
the pentagon equation, an operator on series in four variables. The coproduct maps send
`t^{1,2}`, `t^{2,3}` to `t^{1,3} + t^{2,3}`, `t^{3,4}` for `Φ^{12,3,4}`, to `t^{1,2}`,
`t^{2,3} + t^{2,4}` for `Φ^{1,2,34}` and to `t^{1,2} + t^{1,3}`, `t^{2,4} + t^{3,4}` for
`Φ^{1,23,4}`. -/
noncomputable def IsDrinfeldAssociator.pentagonDefect (Φ : Ass K (Fin 2)) :
    Module.End K (Ass K (Fin 4)) :=
  Ass.opEval Φ ![tupleDer (infBraid K 4 0 2 + infBraid K 4 1 2), tupleDer (infBraid K 4 2 3)] *
      Ass.opEval Φ ![tupleDer (infBraid K 4 0 1), tupleDer (infBraid K 4 1 2 + infBraid K 4 1 3)] -
    assocAut Φ 0 1 2 *
      Ass.opEval Φ ![tupleDer (infBraid K 4 0 1 + infBraid K 4 0 2),
        tupleDer (infBraid K 4 1 3 + infBraid K 4 2 3)] *
      assocAut Φ 1 2 3

/-- A Drinfeld associator with coefficients in a field `K` of characteristic zero, in the convention
of Alekseev and Torossian: a group-like noncommutative formal series `Φ(A, B)` in two variables such
that, writing `Φ^{i,j,k} = Φ(t^{i,j}, t^{j,k})` for its values at the tangential derivations of the
infinitesimal braids,

* `Φ(B, A) Φ(A, B) = 1` (inversion);
* `Φ^{12,3,4} Φ^{1,2,34} = Φ^{1,2,3} Φ^{1,23,4} Φ^{2,3,4}` on series in four variables (pentagon);
* `e^{(t^{1,3} + t^{2,3})/2} = Φ^{2,1,3} e^{t^{1,3}/2} Φ^{1,3,2} e^{t^{2,3}/2} Φ^{3,2,1}` and
  `e^{(t^{1,2} + t^{1,3})/2} = Φ^{2,3,1} e^{t^{1,3}/2} Φ^{3,1,2} e^{t^{1,2}/2} Φ^{1,2,3}` on series
  in three variables (hexagons, with parameter `μ = 1`): the hexagon equation for the strands
  `1, 2, 3` and for the strands `3, 2, 1`.

Products are composites of operators, the right factor acting first. This is the group law of the
source: `exp u exp v = exp (ch (u, v))` for the commutator of derivations (p. 16), and its proof of
Proposition 7.1 applies products in this order (p. 23). Its Proposition 9.1 holds for this order
(`KV.AssociatorSanity.IsDrinfeldAssociator.exists_tanExp_and_pi_eq`, `π = 1 / 8`) and would fail for
the opposite one (`KV.AssociatorSanity.exists_tanExp_and_pi_eq_of_opposite`, `π = -1 / 8`). The
group `KV.TAut` of the library has the opposite product.

These series are not the associators `Ψ(A, B)` of Drinfeld's own paper but their inverses, as the
source remarks in its Example 9.1 (p. 31); so is meant its sentence that Drinfeld's associators lie
in this set (p. 30). By the inversion relation the inverse of `Ψ(A, B)` is `Ψ(B, A)`, the series
with the two variables exchanged. Accordingly every `Φ` here starts with `1 - [A, B] / 24`
(`KV.AssociatorSanity.IsDrinfeldAssociator.coeff_AB`), as Proposition 9.1 of the source says, and
Drinfeld's `Ψ` starts with `1 + [A, B] / 24`; and the Knizhnik–Zamolodchikov associator has the
zeta values of Example 9.1 with their signs (`KV.AssociatorSanity.coeff_log_kz`). A series `Φ(A, B)`
is an associator here exactly if `Φ(B, A)` satisfies Drinfeld's equations with parameter `1`, that
is `Associator.IsDrinfeldAssociator` (`KV.AssociatorSanity.isDrinfeldAssociator_iff_swap`).

See more: alekseev-torossian-kashiwara-vergne-drinfeld-associators p.30, alekseev-torossian-kashiwara-vergne-drinfeld-associators p.29, alekseev-torossian-kashiwara-vergne-drinfeld-associators p.23
Convention: products are composites, right factor first (p. 16, 23; else Prop. 9.1, as we formalise it, fails in Lean); so, as p. 31 says, these are the inverses `Ψ(B, A)` of Drinfeld's associators; in the hexagons `Φ^{1,3,2}`, `Φ^{2,3,1}`, `Φ^{1,2,3}` are the inverses of `Φ^{2,3,1}`, `Φ^{1,3,2}`, `Φ^{3,2,1}`, by inversion. -/
def IsDrinfeldAssociator [CharZero K] (Φ : Ass K (Fin 2)) : Prop :=
  Ass.IsGroupLike Φ ∧
    Ass.subst ![Ass.gen 1, Ass.gen 0] Φ * Φ = 1 ∧
    IsDrinfeldAssociator.pentagonDefect Φ = 0 ∧
    IsDrinfeldAssociator.hexagonDefect (n := 3) Φ ![0, 1, 2] = 0 ∧
    IsDrinfeldAssociator.hexagonDefect (n := 3) Φ ![2, 1, 0] = 0

end KV
