/-
The type of the sheet of a surface exterior.
-/
import Canon.Bridge.Proofs.Knot.SeifertGenus
import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Centring.SheetGenus
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.Surface
import Canon.Lemmas.Manifold.Orientation.Coorientation
import Canon.Lemmas.Surface.DiscType
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Start.SurfaceSheet

/-!
# The sheet of a surface exterior

The sheet of the exterior of a Seifert surface is the surface less a collar, so it is homeomorphic
to the surface: it has the same genus and one boundary circle.  A sheet is oriented by the
imaginary part of its angle.

## Main results

* `Canon.Sutured.Piece.IsSheetSurface.nonempty_orientation`
-/

noncomputable section

open Set Function Topology Module
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- A sheet in an oriented manifold is orientable. -/
theorem Piece.IsSheetSurface.nonempty_orientation {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ}
    [ChartedSpace (EuclideanHalfSpace 2) (P.sheet φ)] [IsManifold (𝓡∂ 2) ∞ (P.sheet φ)]
    (hS : P.IsSheetSurface φ) (hφ : P.IsSheet φ) (o : Manifold.Orientation (𝓡 3) N) :
    Nonempty (Manifold.Orientation (𝓡∂ 2) (P.sheet φ)) := by
  obtain ⟨R, -⟩ := o.exists_coorientation (F := fun y => (φ y).im)
    (finBasis ℝ ℝ).orientation (hS.contMDiff_val.of_le (by simp)) (hφ.contMDiff_im.of_le (by simp))
    (fun y => by simp [y.2.2]) hS.injective_mfderiv
    (fun y h => hφ.regular _ y.2.1 y.2.2 h) (by simp)
  exact ⟨R⟩

end Canon.Sutured

end
