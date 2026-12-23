/-
The slice-ribbon theorem for pretzel knots with three odd parameters, from its inputs.
-/
import Canon.Bridge.Proofs.Knot.PretzelFlype
import Canon.Bridge.Proofs.Knot.PretzelNormalForm
import Canon.Knot.RibbonKnot
import Canon.Knot.SliceKnot
import Canon.Lemmas.Knot.PretzelRibbon.Main
import Canon.Lemmas.Knot.SliceRibbon.PretzelCases
import Canon.Lemmas.Knot.SliceRibbon.QuasipositiveObstruction

/-!
# Slice pretzel knots with three odd parameters

A slice `P(p, q, r)` has a normal form `P(a, b, -c)`; bounded colours leave two opposite
parameters, the family `P(1, q, -q - 4)` and the quasipositive case, which is not slice.

## Main results

* `Knot.IsPretzel.isRibbonKnot_of_add_eq_neg_four`: the family `P(1, q, -q - 4)` is ribbon.
* `Knot.IsPretzel.isRibbonKnot_of_colours`: the theorem, from the bound on the colours.
-/

open Metric
open scoped Manifold

namespace Knot

variable {p q r : ℤ} {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The exceptional family `P(1, q, r)`, `q + r = -4`, is ribbon: it is `P(-1, q + 2, r + 2)`. -/
theorem IsPretzel.isRibbonKnot_of_add_eq_neg_four (h : IsPretzel [1, q, r] K) (hq : Odd q)
    (hr : Odd r) (hqr : q + r = -4) : IsRibbonKnot K := by
  by_cases hr1 : r = -1
  · exact isRibbonKnot_of_isPretzel_of_add_eq_zero odd_one hq hr
      (Or.inr (Or.inr (by omega))) h
  · exact isRibbonKnot_of_isPretzel_of_add_eq_zero odd_one.neg (hq.add_even even_two)
      (hr.add_even even_two) (Or.inr (Or.inl (by linarith))) (h.one_to_neg_one hq hr hr1)

/-- **Slice pretzel knots with three odd parameters are ribbon**, given the bound on the colours
of the normal form. -/
theorem IsPretzel.isRibbonKnot_of_colours
    (hCG : ∀ {a b c m : ℤ} {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1},
      0 < a → 0 < b → 0 < c → Odd a → Odd b → Odd c → c * (a + b) = a * b + m ^ 2 →
        IsPretzel [a, b, -c] K → IsSlice K → PretzelColour.HasBoundedColours a b c m)
    (h : IsPretzel [p, q, r] K) (hp : Odd p) (hq : Odd q) (hr : Odd r) (hK : IsSlice K) :
    IsRibbonKnot K := by
  obtain ⟨a, b, c, m, K', ha, hb, hc, hao, hbo, hco, -, hD, hP, hS, hiff⟩ :=
    h.exists_normalForm hp hq hr hK
  refine hiff.1 ?_
  rcases PretzelColour.eq_or_family_of_isBounded ha hb hc hao hbo hco hD
    (hCG ha hb hc hao hbo hco hD hP hS) with
    rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨-, hca, hcb⟩
  · exact isRibbonKnot_of_isPretzel_of_add_eq_zero hao hbo hco.neg
      (Or.inr (Or.inr (by ring))) hP
  · exact isRibbonKnot_of_isPretzel_of_add_eq_zero hao hbo hco.neg
      (Or.inr (Or.inl (by ring))) hP
  · exact (hP.of_isRotated ⟨1, rfl⟩).isRibbonKnot_of_add_eq_neg_four hco.neg hao (by ring)
  · exact hP.isRibbonKnot_of_add_eq_neg_four hbo hco.neg (by ring)
  · exact absurd hS (hP.not_isSlice_of_lt hao hbo hco hc hca hcb)

end Knot
