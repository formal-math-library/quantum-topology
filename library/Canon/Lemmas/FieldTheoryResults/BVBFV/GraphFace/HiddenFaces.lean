/-
Theories whose hidden faces vanish.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.GraphFace.Classes
import Canon.Lemmas.FieldTheoryResults.BVBFV.HiddenFaces

/-!
# Theories whose hidden faces vanish

The hidden faces of every Feynman graph contribute zero in BF theory, and in split Chern–Simons
theory for propagators that are symmetric up to smooth forms.

## Main results

* `FieldTheoryResults.BVBFV.ResidualSpace.facesVanish_two_lt_bf`: BF theory.
* `FieldTheoryResults.BVBFV.ResidualSpace.facesVanish_two_lt_splitChernSimons`: split Chern–Simons theory.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV.ResidualSpace

open _root_.BVBFV

variable {n : ℕ} {ι : Type} [Fintype ι] {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

/-- **In BF theory the hidden faces of every Feynman graph contribute zero.** -/
theorem facesVanish_two_lt_bf {P : PolarisedManifold n} (W : ResidualSpace P)
    (b : Module.Basis ι ℝ 𝔤) : W.FacesVanish (BFLikeTheory.bf n P.M b) (2 < ·) := by
  classical
  exact fun _ _ => W.sum_bulkFaces_eq_zero ((W.hiddenFacesVanishBeyondTwo_iff_bulkFace _).2
    fun _ E w place x _ v => W.bulkFace_bf b E w place x v)

/-- **In split Chern–Simons theory the hidden faces of every Feynman graph contribute zero** for
propagators that are symmetric up to smooth forms. -/
theorem facesVanish_two_lt_splitChernSimons {P : PolarisedManifold 2} (W : ResidualSpace P)
    (hW : IsSymmetricUpToSmooth W.propagator) (B : LinearMap.BilinForm ℝ 𝔤) [DecidableEq ι]
    (e : Module.Basis (ι ⊕ ι) ℝ 𝔤) (hB : B.lieInvariant 𝔤)
    (he : LinearMap.BilinForm.toMatrix e B = Matrix.fromBlocks 0 1 1 0) :
    W.FacesVanish (BFLikeTheory.splitChernSimons P.M B e hB he) (2 < ·) := fun _ _ =>
  W.sum_bulkFaces_eq_zero ((W.hiddenFacesVanishBeyondTwo_iff_bulkFace _).2
    fun _ E w place x _ v => W.bulkFace_splitChernSimons hW B e hB he E w place x v)

end FieldTheoryResults.BVBFV.ResidualSpace

end
