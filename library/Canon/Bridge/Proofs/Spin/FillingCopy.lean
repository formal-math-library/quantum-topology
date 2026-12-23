/-
Copies of fillings over the half-space of dimension four.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Manifold.ProdHalfSpace
import Canon.Manifold.Orientation.ModelChange
import Canon.Other.Proofs.TQFT.Bordism

/-!
# Copies of fillings over the half-space

A bordism from a closed 3-manifold to the empty one, charted over `ℝ³ × [0, ∞)`, has an
orientation-preserving diffeomorphic copy charted over the half-space of `ℝ⁴`.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.Bordism

/-- The coordinates of `ℝ³ × [0, ∞)` in `ℝ⁴`, the half-line first. -/
def modelIndex : Fin 3 ⊕ Fin 1 ≃ Fin 4 := (Equiv.sumComm _ _).trans finSumFinEquiv

/-- The half-line is the first coordinate. -/
theorem modelIndex_inr : modelIndex (Sum.inr 0) = 0 := rfl

variable {M : ClosedOrientedManifold 3}

/-- A filling has a copy charted over the half-space. -/
theorem exists_copy (B : Bordism M (ClosedOrientedManifold.empty 3)) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (oW : _root_.Manifold.Orientation (𝓡∂ 4) W)
      (D : W ≃ₘ^∞⟮𝓡∂ 4, collarModel 3⟯ B.carrier),
      IsOrientationPreserving oW.toOther B.orientation D := by
  refine ⟨_root_.Manifold.EuclideanProdOverHalfSpace modelIndex modelIndex_inr B.carrier,
    inferInstance, inferInstance, inferInstance,
    _root_.Manifold.ModelChange.orientation
      (_root_.Manifold.contMDiffOn_euclideanProdHalfSpace modelIndex modelIndex_inr 1 _)
      (_root_.Manifold.contMDiffOn_euclideanProdHalfSpace_symm modelIndex modelIndex_inr 1 _)
      (_root_.Manifold.Orientation.ofOther B.orientation),
    (_root_.Manifold.EuclideanProdOverHalfSpace.diffeomorph modelIndex modelIndex_inr
      B.carrier ∞).symm, ?_⟩
  exact (_root_.Manifold.Orientation.preserves_toOther_iff _
    (_root_.Manifold.Orientation.ofOther B.orientation) _).2
      (_root_.Manifold.ModelChange.preserves_equiv_symm _ _ _)

end Canon.Bordism
