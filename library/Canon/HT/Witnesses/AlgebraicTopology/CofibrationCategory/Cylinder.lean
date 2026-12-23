import Canon.AlgebraicTopology.CofibrationCategory.Cylinder
import Canon.AlgebraicTopology.CofibrationCategory.Cylinder.Sanity
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Homology.ModelCategory.Injective

open CategoryTheory Limits HomotopicalAlgebra
open scoped CochainComplex.Plus.modelCategoryQuillen

namespace HT.Witnesses.AlgebraicTopology.CofibrationCategory.Cylinder

/-- In the injective model structure on bounded below complexes of `ℤ`-modules every object is
cofibrant: the map from the initial (zero) complex is a monomorphism. -/
theorem isCofibrant_cochainComplexPlus_moduleCatInt (X : CochainComplex.Plus (ModuleCat.{0} ℤ)) :
    IsCofibrant X := by
  rw [isCofibrant_iff, HomotopicalAlgebra.cofibration_iff]
  exact initialIsInitial.isZero.mono _

/-- Bounded below cochain complexes of `ℤ`-modules, with monomorphisms as cofibrations and
quasi-isomorphisms as weak equivalences, form a cofibration category in Schwede's sense: a model
category (Quillen's injective structure) in which every object is cofibrant.
See more: The mathlib Community, Mathlib.Algebra.Homology.ModelCategory.Injective, module docstring
and instance CochainComplex.Plus.modelCategoryQuillen; Schwede, Symmetric spectra, Ch. IV §1,
Definition 1.6 (p. 388); Goerss, Schemmerhorn, Model Categories and Simplicial Methods,
arXiv:math/0609537, Example 1.6; Rădulescu-Banu, Cofibrations in homotopy theory,
arXiv:math/0610009. Catalogue: ht-def-cofibration-category-2. -/
theorem schwedeCofCat_cochainPlusInt :
    SchwedeCofibrationCategory (CochainComplex.Plus (ModuleCat.{0} ℤ)) :=
  have := isCofibrant_cochainComplexPlus_moduleCatInt
  schwedeCofibrationCategory_of_modelCategory _

end HT.Witnesses.AlgebraicTopology.CofibrationCategory.Cylinder
