/-
Invariance of the type A module for all surfaces.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.TypeAInvariance
import Canon.Lemmas.FurtherProofs.BorderedSphere.Proofs.Slides

/-!
# Invariance of the type A module

The type A module is an invariant of the bordered manifold, whether its boundary is a sphere or not.

## Main results

* `FurtherProofs.typeAInvariant`: invariance of the type A module.
-/

open scoped Manifold ContDiff
open BorderedFloer FurtherProofs.BorderedInvariance

namespace FurtherProofs

/-- **Invariance of the type A module.** -/
theorem typeAInvariant {k : ℕ} {Z : PointedMatchedCircle k} {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
    {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : Z.Surface → Y} (h : IsBorderedManifold Z o φ) :
    TypeAInvariant o φ := by
  rcases k.eq_zero_or_pos with rfl | hk
  · exact BorderedSphere.typeAInvariant
  · have : NeZero k := ⟨hk.ne'⟩
    exact BorderedSlides.typeAInvariant h

end FurtherProofs
