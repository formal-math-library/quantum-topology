/-
Existence of the coloured quantum invariants of framed links at a number: proof.
-/
import Canon.Export.Invariant.ExistsIsLinkColourValue.Statements
import Canon.Lemmas.Export.Invariant.LinkValueLaurent

/-!
# Existence of the coloured quantum invariants of framed links at a number: proof

A value exists over the rational functions in the variable, and every value is a Laurent
polynomial, so its reduced denominator has no zero away from the origin.
-/

noncomputable section

open QuantumGroup QuantumInvariant
open scoped Manifold

namespace Export

/-- Every coloured framed link has a quantum invariant that can be evaluated at every nonzero
number.

Route: a value exists over the rational functions, the state sum of a closed braid with a sum of
highest weight modules (`QuantumInvariant.exists_isLinkValue`); it is a Laurent polynomial
(`Export.LinkValueLaurent.isLinkValue_mem_laurentRing`), so its reduced denominator has no zero at
the number (`QuantumInvariant.eval₂_denom_ne_zero_of_mem_laurentRing`). Departure: the value at the
number is the evaluation of that fraction. -/
theorem exists_linkColourValue_at_proved {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (hC : C.IsFiniteType) (ζ : ℂ) (hζ : ζ ≠ 0) {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (wt : Fin m → I → ℤ) (hwt : ∀ c, C.IsDominant (wt c)) :
    ∃ (x : RatFunc ℂ) (z : ℂ),
      QuantumInvariant.IsLinkValue C (Units.mk0 RatFunc.X RatFunc.X_ne_zero) L wt x ∧
        x.denom.eval ζ ≠ 0 ∧ z = RatFunc.eval (RingHom.id ℂ) ζ x := by
  obtain ⟨x, hx⟩ := exists_isLinkValue C WRT.Lie.ratParam hC
    not_isOfFinOrder_ratFuncX L wt hwt
  exact ⟨x, _, hx, eval₂_denom_ne_zero_of_mem_laurentRing
    (LinkValueLaurent.isLinkValue_mem_laurentRing hx) hζ, rfl⟩

end Export
