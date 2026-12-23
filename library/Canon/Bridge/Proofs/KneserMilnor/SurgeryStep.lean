/-
A cut of a system of spheres along a disc of either side.
-/
import Canon.Bridge.Proofs.KneserMilnor.Surgery
import Canon.Bridge.Proofs.KneserMilnor.SurgeryNeg

/-!
# One step of surgery

* `KneserMilnor.handleCut_step`: cut along a disc in the mesh on the side named by a sign, a
  system stays one and keeps at least as many good pieces.
-/

open Canon.Chartwise Geometry
open scoped Manifold ContDiff

noncomputable section

namespace KneserMilnor

variable {N : Type*} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] (K : SimplicialComplex ℝ E) (φ : E → N)

/-- A system cut along a disc in the mesh, on the side named by the sign, is a system with at
least as many good pieces. -/
theorem handleCut_step (h h₁ : N → ℝ) (σ τ : ℝ) (e : OpenPartialHomeomorph (ℂ × ℝ) N)
    (hh : IsSphereSystem h) (hσ : σ = 1 ∨ σ = -1) (he : IsMeridianChart (fun x => σ * h x) e)
    (hc : IsHandleCut (fun x => σ * h x) e τ h₁)
    (hK : e '' slab τ ⊆ interior (φ '' K.space)) :
    IsSphereSystem (fun x => σ * h₁ x) ∧
      (goodPieces K φ h).encard ≤ (goodPieces K φ fun x => σ * h₁ x).encard := by
  rcases hσ with rfl | rfl
  · simp only [one_mul] at he hc ⊢
    exact ⟨hh.handleCut he hc, encard_goodPieces_le_handleCut hh he hc⟩
  · simp only [neg_mul, one_mul] at he hc ⊢
    exact ⟨hh.handleCut_neg he hc, encard_goodPieces_le_handleCut_neg hh he hc hK⟩

end KneserMilnor

end
