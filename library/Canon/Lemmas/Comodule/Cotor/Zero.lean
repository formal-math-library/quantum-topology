import Canon.Lemmas.Comodule.Cotor.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# The cobar complex in degree zero

The cohomology of the cobar complex of two comodules in degree zero is their cotensor product: the
kernel of the first differential.

## Main results

* `RightComodule.nonempty_homology_zero`
-/

open CategoryTheory

universe u

namespace RightComodule

variable {R C M N : Type u} [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- **In degree zero the cohomology is the cotensor product.** -/
theorem nonempty_homology_zero (P : RightComodule R C M) (Q : LeftComodule R C N) :
    Nonempty ((P.cobarComplex Q).homology 0 ≅ ModuleCat.of R (P.cotensor Q)) := by
  have h : ((P.cobarComplex Q).d 0 1).hom.ker = P.cotensor Q := by
    rw [cobarComplex_d]
    exact (LinearMap.eqLocus_eq_ker_sub _ _).symm
  rw [← h]
  exact ⟨(P.cobarComplex Q).isoHomologyπ₀.symm ≪≫ ((P.cobarComplex Q).cyclesIsKernel 0 1
    (by simp)).conePointUniqueUpToIso (ModuleCat.kernelIsLimit _)⟩

end RightComodule
