import Canon.Lemmas.ComplementaryLemmas.BunG.PairExamples

/-!
# The valuation of the geometric point

The perfectoid pair `(C, C°)` of a geometric point has a valuation ring of integers. A Witt vector
over it is determined by its function on the space `Y`.
-/

noncomputable section

open scoped NNReal

namespace ComplementaryLemmas.PairExamples

variable (p : ℕ) [Fact p.Prime]

instance : PreValuationRing (geometricPair p).plus :=
  inferInstanceAs (PreValuationRing (fieldPair p _ _).plus)

/-- The norm of the geometric point, as a valuation on its ring of integers. -/
def geometricValuation : Valuation (geometricPair p).plus ℝ≥0 := valuation _ _

theorem geometricValuation_le_one (a : (geometricPair p).plus) : geometricValuation p a ≤ 1 := a.2

variable {p} in
theorem eq_zero_of_geometricValuation {a : (geometricPair p).plus}
    (h : geometricValuation p a = 0) : a = 0 := Subtype.ext (nnnorm_eq_zero.1 h)

theorem geometricValuation_uniformizer_ne_zero :
    geometricValuation p (geometricPair p).uniformizer ≠ 0 := (valuation_uniformizer _ _).1

theorem geometricValuation_uniformizer_lt_one :
    geometricValuation p (geometricPair p).uniformizer < 1 := (valuation_uniformizer _ _).2

instance : CharP (geometricPair p).plus p :=
  have : Nontrivial (geometricPair p).plus :=
    ⟨(geometricPair p).uniformizer, 0,
      fun h => geometricValuation_uniformizer_ne_zero p (by rw [h, map_zero])⟩
  charP_of_injective_algebraMap (algebraMap (AlgebraicClosure (ZMod p)) _).injective p

/-- A Witt vector over the geometric point is determined by its function on `Y_S`. -/
theorem of_injective_geometricPair :
    Function.Injective (CurveFunctions.of p (geometricPair p).uniformizer) :=
  WittGauss.of_injective (geometricValuation_le_one p) (geometricValuation_uniformizer_ne_zero p)
    (geometricValuation_uniformizer_lt_one p) fun _ => eq_zero_of_geometricValuation

end ComplementaryLemmas.PairExamples
