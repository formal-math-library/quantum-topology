import Canon.CobordismLow.Structured.Proofs.Assembly.Deform
import Canon.Lemmas.CobordismGeneral.GeneralLinear.OrthogonalRetraction

/-!
# The simplicial group of `O(n)` models that of `GL(n, ℝ)`

The retraction by the Gram–Schmidt process makes the inclusion of `O(n)` a homotopy equivalence,
so it is a weak equivalence of the simplicial groups.

## Main results

* `CobordismGeneral.isWeakEquivalence_orthogonalToGL`
-/

open HigherBord

namespace CobordismGeneral

/-- The inclusion of `O(n)` in `GL(n, ℝ)` is a weak equivalence of simplicial groups. -/
theorem isWeakEquivalence_orthogonalToGL (n : ℕ) :
    HigherCat.IsWeakEquivalence (orthogonalToGL n) :=
  CobordismLow.isWeakEquivalence_extSing_map (orthogonalHomotopyEquiv n)

end CobordismGeneral
