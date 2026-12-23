/-
The glued space is diffeomorphic to the root cover of the pretzel knot.
-/
import Canon.Lemmas.CassonGordon.BranchedCover.RootCoverSmooth
import Canon.Lemmas.CassonGordon.BranchedCover.RootDoubleCover
import Canon.Lemmas.Knot.PretzelCover.Branched
import Canon.Lemmas.Knot.PretzelCover.Smooth
import Canon.Topology.ThreeManifold.SmoothUniqueness.Proofs

/-!
# The glued space and the root cover

The glued space with the smooth structure of its parametrisations is homeomorphic to the double
root cover of every knot isotopic to one on the branch set, so diffeomorphic to it, homeomorphic
smooth three-manifolds being diffeomorphic.

## Main results

* `Knot.PretzelCover.nonempty_diffeomorph_rootCover`.
-/

open Metric
open scoped Manifold ContDiff

noncomputable section

namespace Knot.PretzelCover

variable {σ : ℝ} {p : Fin 3 → ℤ}

/-- **The glued space is diffeomorphic to the double root cover.** -/
theorem nonempty_diffeomorph_rootCover (hσ : 0 < σ) (hσ1 : σ < 1)
    {L K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hL : Subtype.val '' L.carrier = branchSet σ p) (hLK : L.IsotopicB K) (C : CutOut K) :
    letI := chartedSpace (p := p) hσ hσ1
    Nonempty (space σ p ≃ₘ⟮𝓡 3, 𝓡 3⟯ C.rootCover 2) := by
  let _ := chartedSpace (p := p) hσ hσ1
  have : IsManifold (𝓡 3) ∞ (space σ p) := isManifold hσ hσ1
  obtain ⟨e⟩ := nonempty_homeomorph_space hσ hσ1 hL hLK C.isDoubleBranchedCover_proj
  exact Manifold3.munkresWhitehead_nonempty_diffeomorph_proved e

end Knot.PretzelCover
