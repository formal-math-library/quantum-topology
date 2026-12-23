import Canon.CobordismSingularities.Structured.Proofs.Smoothing.MovedCollar
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.MovedNested
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.MovedWalls
import Canon.Lemmas.CobordismSingularities.Structured.ProductPlacing

/-!
# A smooth move gives a smoothing

Along a family of frames the graphs of a move with smooth images move the vectors of the fibres,
and the moved fibres, read through the frames, with the moved walls are a simplex of closed
bordisms of the shorter datum: they are a smoothing.

## Main results

* `CobordismSingularities.StrataSmoothing.IsSmoothMove.isSmoothing`
-/

open Set HigherBord

namespace CobordismSingularities.StrataSmoothing

variable {n k l N : ℕ} {X : StructuredSingularityDatum n (k + 1)} {β : C(ExtSimplex l, X.TopFrame)}
  {σ : Fin (k + 1) → ExtSimplex l → (ℕ → ℝ) → ℕ → ℝ}

/-- **A smooth move gives a smoothing** along every family of frames over its labels. -/
theorem IsSmoothMove.isSmoothing (h : IsSmoothMove X (fun s ↦ (β s).proj) N σ) :
    X.IsSmoothing β (moveGraph X (fun s ↦ (β s).proj) N σ) :=
  ⟨h.toIsMove.isSmoothingMap,
    h.isBundleStratum_smoothedCylinder,
    fun _ _ _ hz _ hp ↦ h.toIsMove.apply_eq_zero_of_smoothedCylinder hz hp,
    fun i j _ ↦ h.isWallMap_smoothedWalls i j,
    fun i j _ ↦ h.toIsMove.exists_isCollared i j,
    fun i i' j _ ↦ h.toIsMove.exists_isNested i i' j, X.below.isDatumShape⟩

end CobordismSingularities.StrataSmoothing
