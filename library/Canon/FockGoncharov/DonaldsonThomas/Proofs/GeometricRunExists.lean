/-
The composite of rotation, longest Weyl elements and duality on an admissible surface.
-/
import Canon.FockGoncharov.DonaldsonThomas.Proofs.DualRun
import Canon.FockGoncharov.DonaldsonThomas.Proofs.GeometricRun
import Canon.FockGoncharov.DonaldsonThomas.Proofs.RotationRun
import Canon.FockGoncharov.DonaldsonThomas.Proofs.WeylImageRun

/-!
# The map `* ∘ W₀ ∘ R` of an admissible surface is a run

* `GarsideBaxter.DonaldsonThomas.exists_geometricRun`.
-/

open Cluster FockGoncharov Surface

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

universe u

variable {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M} {F E : Type*} [Fintype F]

/-- **`* ∘ W₀ ∘ R` is a run** in every triangulation without self-folded faces. -/
theorem exists_geometricRun {g b : ℕ} (hM : Surface.IsOfType M g b 0)
    (hboundary : ∀ x ∈ TopManifold.boundary 2 M,
      ∃ p ∈ P, p ∈ connectedComponentIn (TopManifold.boundary 2 M) x)
    (hpunctures : b = 0 → 2 ≤ P.card) (hm : 2 ≤ m)
    (T : IdealTriangulation ↥((P : Set M)ᶜ) F E) (hT : ∀ f, Function.Injective (T.side f)) :
    IsSystemRun T T fun _ _ (L L' : FramedLocalSystem _ m P) =>
      ∃ L₁ L₂, IsRotationImage T L L₁ ∧ IsWeylImage (fun _ => Fin.revPerm) L₁ L₂ ∧
        IsDualSystem L₂ L' := by
  have := hM.compactSpace
  have := hM.t2Space
  have : ChartedSpace (EuclideanHalfSpace 2) M := (nonempty_chartedSpace_of_isOfType hM).some
  exact isSystemRun_dual_weyl_rotation (isSystemRun_rotation hM hm T hT)
    (isTrackedRun_weylImage hM hboundary hpunctures hm hT _ fun _ => .inr fun _ => rfl).isSystemRun
    (isTrackedRun_dual hm hT).isSystemRun

end GarsideBaxter.DonaldsonThomas
