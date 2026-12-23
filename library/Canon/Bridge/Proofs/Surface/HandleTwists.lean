/-
Twists about the handle curves.
-/
import Canon.Surface.Wajnryb.Proofs.Relations.RimCurve

/-!
# Twists about the handle curves

## Main results

* `Canon.StandardSurface.exists_isDehnTwist_handleCurves`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Real

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction
open Skein.Torus (planeOrientation)

variable {g k l : ℕ}

/-- There is a twist about every smooth simple closed curve, for either orientation. -/
theorem exists_isDehnTwist_range (o : Manifold.Orientation (𝓡 2) (Surface g))
    (a : SimpleClosedCurve (𝓡 2) (Surface g)) :
    ∃ τ, _root_.Surface.IsDehnTwist o ∅ a.range τ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨e, he, hcore, hpos⟩ := a.exists_band o.toOther planeOrientation
  rw [show a.range = range fun x : ℝ => e (x, 0) from congrArg range (funext hcore).symm]
  exact _root_.Surface.exists_isDehnTwist_of_band o he hpos (disjoint_empty _)

/-- An oval over an inner gap is a smooth curve. -/
theorem exists_smooth_gapOval (hk : k ≤ g) (hk0 : 0 < k) :
    ∃ a : SimpleClosedCurve (𝓡 2) (Surface g), a.range = gapOval g k := by
  obtain ⟨e, he, -, -, hcore, -⟩ := exists_gapTwist (g := g) hk hk0
  exact ⟨he.parallel 0, hcore⟩

/-- There are twists about the handle curves, for either orientation. -/
theorem exists_isDehnTwist_handleCurves (o : Manifold.Orientation (𝓡 2) (Surface (g + 1))) :
    (∀ j : Fin (g + 1),
      (∃ τ, _root_.Surface.IsDehnTwist o ∅ (arcCurve (g + 1) true j.2).range τ) ∧
        ∃ τ, _root_.Surface.IsDehnTwist o ∅ (rimCircle (g + 1) j) τ) ∧
      ∀ j : Fin g, ∃ τ, _root_.Surface.IsDehnTwist o ∅ (gapOval (g + 1) (j + 1)) τ := by
  refine ⟨fun j => ⟨exists_isDehnTwist_range o _, ?_⟩, fun j => ?_⟩
  · obtain ⟨a, ha⟩ := exists_smooth_rimCircle (g + 1) j
    exact ha ▸ exists_isDehnTwist_range o a
  · obtain ⟨a, ha⟩ := exists_smooth_gapOval (g := g + 1) (k := (j : ℕ) + 1) (by omega) (by omega)
    exact ha ▸ exists_isDehnTwist_range o a

end Canon.StandardSurface

end
