/-
Topological isotopy rel boundary in the four-ball, reduced to homeomorphisms.
-/
import Canon.Knot.BallSurface
import Canon.Lemmas.Topology.AlexanderTrick

/-!
# Topological isotopy rel boundary in the four-ball

By the Alexander trick two subsets of the closed ball are topologically isotopic rel boundary as
soon as a homeomorphism of the ball that is the identity on the sphere carries one onto the other.

## Main results

* `FarFloer.HaydenSundberg.topologicallyIsotopicRelBoundary_iff_exists_homeomorph`.
-/

noncomputable section

open scoped Manifold
open Metric Set Knot

namespace FarFloer.HaydenSundberg

/-- The four-dimensional Euclidean space, in which the ball lies. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {S S' : Set E4}

/-- **Isotopy from a homeomorphism.**  Subsets of the closed ball are topologically isotopic rel
boundary exactly when a homeomorphism of the ball fixed on the sphere carries one onto the
other. -/
theorem topologicallyIsotopicRelBoundary_iff_exists_homeomorph :
    TopologicallyIsotopicRelBoundary S S' ↔
      S ⊆ closedBall 0 1 ∧ S' ⊆ closedBall 0 1 ∧
        ∃ f : closedBall (0 : E4) 1 ≃ₜ closedBall (0 : E4) 1,
          (∀ x : closedBall (0 : E4) 1, ‖(x : E4)‖ = 1 → f x = x) ∧
            (fun x => (f x : E4)) '' (Subtype.val ⁻¹' S) = S' := by
  constructor
  · rintro ⟨hS, hS', h, -, -, hfix, himage⟩
    exact ⟨hS, hS', h 1, hfix 1, himage⟩
  · rintro ⟨hS, hS', f, hfix, himage⟩
    obtain ⟨F, h0, h1, hF, hsphere⟩ := f.exists_isotopy_of_forall_norm_eq_one hfix
    refine ⟨hS, hS', fun t => (hF t).homeomorph, F.continuous, Homeomorph.ext fun x => h0 x,
      hsphere, ?_⟩
    rw [← himage]
    exact image_congr fun x _ => congrArg Subtype.val (h1 x)

end FarFloer.HaydenSundberg

end
