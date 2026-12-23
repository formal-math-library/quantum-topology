/-
The parts of the quantum degrees of Khovanov homology.
-/
import Canon.BarNatan.GradedHomology
import Canon.Lasagna.KhovanovTheory
import Canon.Lemmas.BarNatan.CubeGrading
import Mathlib.LinearAlgebra.TensorProduct.Decomposition

/-!
# The quantum degrees of Khovanov homology

The Khovanov homology of a diagram in one homological degree is the sum of its parts of the quantum
degrees, also after the extension of scalars to a field.

## Main definitions and results

* `Lasagna.khPart`: the parts.
* `Lasagna.GlTwo.isInternal_khPart_baseChange`: their sum over a field.
-/

noncomputable section

open BarNatan

namespace Lasagna

/-- The part of quantum degree `j` of the Khovanov homology of a diagram in degree `r`. -/
def khPart (so : StateOrders) (D : OrientedTangleDiagram []) (r j : ℤ) :
    Submodule ℤ (khTotal so D r) :=
  khovanovHomologyPart D Fin.instLinearOrder (so D) r j

open scoped TensorProduct in
/-- The quantum parts over a field give the whole. -/
theorem GlTwo.isInternal_khPart_baseChange (so : StateOrders) (k : Type) [Field k]
    (D : OrientedTangleDiagram []) (r : ℤ) :
    DirectSum.IsInternal fun j => (khPart so D r j).baseChange k :=
  DirectSum.IsInternal.baseChange (S := k) (ℳ := khPart so D r) <| by
    obtain ⟨h, hΩ⟩ := exists_toKob_obj_khovanovBracket D Fin.instLinearOrder (so D)
    unfold khPart khovanovHomologyPart khTotal
    generalize (toKob 0).obj (khovanovBracket D Fin.instLinearOrder (so D)) = Ω at hΩ ⊢
    subst hΩ
    exact isInternal_map_comap_cubeComplex D h Fin.instLinearOrder (so D) D.numNegative r
      D.numPositive D.numNegative

end Lasagna

end
