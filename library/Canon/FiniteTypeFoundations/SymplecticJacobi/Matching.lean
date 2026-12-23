/-
The sum over the matchings of a given size between the legs of two symplectic Jacobi diagrams.
-/
import Canon.FiniteTypeFoundations.SymplecticJacobi.Product

/-!
# Matchings between two diagrams

A matching of size `n` between two coloured diagrams pairs `n` distinct legs of the first with `n`
distinct legs of the second.  It gives the diagram in which the paired legs are glued, counted
with the product of the values of the form on the paired colours.  A diagram with loops and `k`
trivalent vertices is a connected one with fewer than `k + 2` legs.

## Main definitions

* `FiniteTypeFoundations.SymplecticJacobi.Space.matchingSum ω n D c E d`: the sum over the
  matchings of size `n`.
* `FiniteTypeFoundations.SymplecticJacobi.Space.loopPart H k`: the span of the connected diagrams
  with loops in internal degree `k`.
-/

noncomputable section

namespace FiniteTypeFoundations.SymplecticJacobi.Space

open Jacobi

variable {H : Type} [AddCommGroup H] [Module ℚ H]

/-- The coefficient `1` on the ordered pairs of a leg of the first diagram and a leg of the second,
zero on the others. -/
def crossPair {L M : Type} (a b : L ⊕ M) : ℚ :=
  if a.isLeft ∧ b.isRight then 1 else 0

/-- The **sum over the matchings of size `n`** between the legs of the coloured diagrams `D` and
`E`: a matching pairs `n` distinct legs `v` of `D` with `n` distinct legs `w` of `E`, and it
contributes the product of the `ω (c v) (d w)` times the diagram obtained from `D ⊔ E` by joining
the edges of the paired legs, the other legs keeping their colours. Diagrams with a strut component
are zero in `A(H)`, which is to leave them out
(`Checks.SymplecticStruts.exists_linearEquiv_strutless`). So the sum is zero if one of the two
diagrams has such a component (`Checks.SymplecticStruts.matchingSum_eq_zero`). The product of two
diagrams is the sum of these over all sizes `n`, with the factor `1 / 2 ^ n`:
`FiniteTypeFoundations.SymplecticJacobi.Space.star_ofFin_eq_sum_matchingSum`. For an alternating
form the bracket of two diagrams is the combination of these sums over the odd sizes that the source
gives: `FiniteTypeFoundations.SymplecticJacobi.Space.bracket_ofFin_eq_sum_matchingSum`.

See more: habiro-massuyeau-symplectic-jacobi-diagrams p.1, Prop. 3.3, Σ over β of ∏ ω(c(v), c(β v)) · (D ∪_β E) for |V′| = n
Convention: `ω` is any bilinear form; it is zero when a diagram has a strut component, as such a diagram is zero in `A(H)`. -/
def matchingSum (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ) (n : ℕ) {a m b m' : ℕ} (D : Diagram (Fin a) (Fin m))
    (c : Fin m → H) (E : Diagram (Fin b) (Fin m')) (d : Fin m' → H) : Space H :=
  ∑ P : PairSet (Fin m ⊕ Fin m'), if P.pairs.card = n then
    pairWeight ω crossPair (Sum.elim c d) P •
      glueTerm (Sum.elim c d) P (strutFree ((D.sum E).cls ℚ)) else 0

/-- The subspace of `A(H)` spanned by the **diagrams with loops** among the connected ones of
internal degree `k`: those with fewer legs than the `k + 2` of a tree. By
`FiniteTypeFoundations.SymplecticJacobi.Space.loopPart_eq_inf_connectedPart` it is the intersection
of the connected part with the span of all diagrams of first Betti number at least one.

See more: habiro-massuyeau-symplectic-jacobi-diagrams p.1, §3.2, the filtration F_1 of A^c(H_ℚ) by the loop degree, in one internal degree
Convention: having a loop is read off from the count of legs, a connected uni-trivalent graph with `k` trivalent vertices and first Betti number `b` having `k + 2 - 2b` legs. -/
def loopPart (H : Type) [AddCommGroup H] [Module ℚ H] (k : ℕ) : Submodule ℚ (Space H) :=
  Submodule.span ℚ {x | ∃ (m : ℕ) (F : Diagram (Fin k) (Fin m)) (e : Fin m → H),
    F.Connected ∧ m < k + 2 ∧ x = ofFin F e}

end FiniteTypeFoundations.SymplecticJacobi.Space

end
