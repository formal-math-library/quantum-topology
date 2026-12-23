import Canon.AlgebraicTopology.SimplicialSpace.SmoothDCategory.Globular
import Canon.AlgebraicTopology.SimplicialSpace.SegalSpace


open CategoryTheory

noncomputable section

namespace CategoryTheory

namespace GammaMultisimplicialPresheaf

variable (ι : Type) (d : ℕ)

def upleModelClasses :
    HomotopicalAlgebra.ModelStructureClasses (GammaMultisimplicialPresheaf ι) where
  weakEquivalences := upleWeakEquivalences ι
  cofibrations := SimplicialPresheaf.injectiveCofibrations _
  fibrations := SimplicialPresheaf.localFibrations (upleLocalizingSet ι)

def globularModelClasses :
    HomotopicalAlgebra.ModelStructureClasses (GammaMultisimplicialPresheaf (Fin d)) where
  weakEquivalences := globularWeakEquivalences d
  cofibrations := SimplicialPresheaf.injectiveCofibrations _
  fibrations := SimplicialPresheaf.localFibrations
    (upleLocalizingSet (Fin d) ⊔ Multisimplex.globularGenerators FinPointed d)

end GammaMultisimplicialPresheaf

end CategoryTheory
