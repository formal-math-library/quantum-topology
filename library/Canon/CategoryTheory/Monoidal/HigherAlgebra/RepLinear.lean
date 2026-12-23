import Canon.CategoryTheory.Monoidal.HigherAlgebra
import Mathlib.Algebra.Category.FGModuleCat.Colimits
import Mathlib.CategoryTheory.Adjunction.Limits

universe u

open CategoryTheory MonoidalCategory Limits

namespace CategoryTheory

namespace Bimod

variable (K : Type u) [Field K]

/-- Finite-dimensional vector spaces have coequalizers (they have all finite colimits), as
`Bimod.rep` asks of its category.
See more: none printed; plumbing for `Bimod.rep`; quotes nothing.
Catalogue: qt-con-the-representation-2-functor-rep. -/
instance fgModuleCat_hasCoequalizers : HasCoequalizers (FGModuleCat.{u} K) := inferInstance

/-- Tensoring on the left with a finite-dimensional vector space preserves colimits: it is left
adjoint to the internal hom.
See more: none printed; used for `Bimod.rep`; quotes nothing.
Catalogue: qt-con-the-representation-2-functor-rep. -/
instance fgModuleCat_tensorLeft_preservesColimits (X : FGModuleCat.{u} K) :
    PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
  (ihom.adjunction X).leftAdjoint_preservesColimits

/-- Tensoring on the right with a finite-dimensional vector space preserves colimits: it is
isomorphic, by the braiding, to tensoring on the left.
See more: none printed; plumbing for `Bimod.rep`; quotes nothing.
Catalogue: qt-con-the-representation-2-functor-rep. -/
instance fgModuleCat_tensorRight_preservesColimits (X : FGModuleCat.{u} K) :
    PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)

end Bimod

end CategoryTheory
