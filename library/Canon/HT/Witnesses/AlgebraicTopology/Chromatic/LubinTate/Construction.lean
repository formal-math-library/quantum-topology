import Canon.AlgebraicTopology.Chromatic.LubinTate.Construction
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.Algebra.Homology.Opposite

noncomputable section

open CategoryTheory Opposite TopPair

namespace HT.Witnesses.AlgebraicTopology.Chromatic.LubinTate.Construction

/-- Relative integral singular chains of a pair, `C_*(X, Y) = coker (C_*(Y) → C_*(X))`. -/
def relChains : TopPair.{0} ⥤ ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  MorphismProperty.Comma.forget _ _ _ _ _ ⋙
    ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ ℤ)).mapArrow ⋙ Limits.coker _

/-- The `ℤ`-dual `Hom(-, ℤ)` of `ℤ`-modules. -/
abbrev dualZ : (ModuleCat.{0} ℤ)ᵒᵖ ⥤ ModuleCat.{0} ℤ :=
  (linearYoneda ℤ (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)

/-- Relative integral singular cochains `Cⁿ(X, Y; ℤ) = Hom(C_n(X, Y), ℤ)`. -/
def relCochains : TopPair.{0}ᵒᵖ ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ :=
  relChains.op ⋙ HomologicalComplex.opFunctor _ _ ⋙ dualZ.mapHomologicalComplex _

end HT.Witnesses.AlgebraicTopology.Chromatic.LubinTate.Construction
