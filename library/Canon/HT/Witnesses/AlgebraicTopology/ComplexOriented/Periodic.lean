import Canon.AlgebraicTopology.ComplexOriented.Periodic
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits

noncomputable section

open CategoryTheory Limits

namespace HT.Witnesses.AlgebraicTopology.ComplexOriented.Periodic

/-- Relative integral singular chains of a pair, `C_*(X, Y) = coker (C_*(Y) → C_*(X))`: the
first input to `H*(-; ℤ)`, the intended model of a complex-oriented theory. -/
def relChains : TopPair.{0} ⥤ ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  MorphismProperty.Comma.forget _ _ _ _ _ ⋙
    ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ ℤ)).mapArrow ⋙ Limits.coker _

end HT.Witnesses.AlgebraicTopology.ComplexOriented.Periodic
