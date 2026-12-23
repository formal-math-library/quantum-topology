import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.GammaCalculus
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.Cells

/-!
# The cells of the Morita category as a Segal diagram over Segal's category

For good relative tensor products the bisimplicial spaces of `j`- and `(j + 1)`-cells of composite
algebras form a Segal diagram over `SegalGamma`, so they have a ground and a weak calculus.

## Main results

* `HigherCat.Bridge.isSegalDiagram_moritaCells`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

variable (S : Canon.SymmetricMonoidalQuasicategory.{u}) {n : ℕ} (hn : 1 ≤ n)
  (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn n)) {j : ℕ}

include hn hgood in
/-- The cells of composite algebras form a Segal diagram. -/
theorem isSegalDiagram_moritaCells (hj₀ : 0 < j) (hj : j < n + 1) :
    GammaFibred.IsSegalDiagram (moritaCells S n j) where
  row := isSegalSpace_moritaCells S hn hgood hj
  column := (isNUpleSegal_moritaGamma S hn hgood _).isSegalSpace_cells_column hj₀ hj
  segal := isWeakEquivalence_segal_moritaCells S hn hgood j

end HigherCat.Bridge
