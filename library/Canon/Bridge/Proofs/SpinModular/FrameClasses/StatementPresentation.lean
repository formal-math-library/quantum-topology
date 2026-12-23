import Canon.Bridge.Proofs.Braid.ClosureSurgeryExists
import Canon.Kirby.SurgeryMeridian

/-!
# Presentations with an exterior and a closed word

Every closed connected oriented three-manifold has a surgery link with the map of its exterior,
and the link is the framed closure of a braid word.

## Main results

* `SpinModular.exists_isSurgeryExterior_isFramedClosure`
-/

noncomputable section

open Metric
open scoped Manifold ContDiff

namespace SpinModular

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- Every closed connected oriented three-manifold is the result of surgery, through some map of
the exterior, on a framed closure of some braid word. -/
theorem exists_isSurgeryExterior_isFramedClosure (o : Manifold.Orientation (𝓡 3) M) :
    ∃ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (T : Knot.Tube L.toLink) (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (n : ℕ)
      (w : List (Fin (n - 1) × Bool)) (e : Fin m → ReshetikhinTuraev.Component w),
      Kirby.IsSurgeryExterior L T M o g ∧ Braid.IsFramedClosure w L e := by
  obtain ⟨n, w, m, L, e, hcl, -, T, hlk, h, g, hg, hsm, hor⟩ := Braid.exists_isClosureSurgery o
  exact ⟨m, L, T, g, n, w, e, ⟨hlk, ⟨h, hg⟩, hsm, hor⟩, hcl⟩

end SpinModular

end
