/-
The traces of two knots with framing -1 form an exotic pair: proof.
-/
import Canon.Kirby.KnotTrace.Proofs.Homeomorphic
import Canon.Lemmas.Kirby.ExoticTrace.NotDiffeomorphic
import Canon.Lemmas.Knot.PretzelRibbon.Main

/-!
# The exotic pair of `(-1)`-traces of `-5₂` and `P(3, -3, -8)`

Khovanov homology of cables forbids a diffeomorphism between the homeomorphic traces.
-/

open scoped Manifold ContDiff
open Metric

namespace Kirby

/-- **The exotic pair of traces of `-5₂` and `P(3, -3, -8)`.**

Route: the boundaries agree by Kirby moves, and the theorem of Freedman and Boyer extends this over
the traces (`Kirby.knotTrace_fiveTwo_pretzel_homeomorphic_proved`). The knot `P(3, -3, -8)` is slice
(`Knot.isSlice_of_isPretzel_three_neg_three_neg_eight`). The traces are told apart as in the second
proof of Ren and Willis: the slice disc, capped by the core of the handle, is a sphere that
generates the second homology of the trace
(`Kirby.ExoticTrace.exists_sphere_surjective_homologyMap`), and the trace of `-5₂` has no such
sphere. Departure: they exclude it by their bound for the shake genus of a positive knot, as `-5₂`
is positive with `s = 2`, and prove that bound with skein lasagna modules. None of this is used
here: Lee classes of cables exclude the sphere
(`Kirby.ExoticTrace.not_surjective_homologyMap_of_sum_finrank_lt`), as the cables of the mirror
image have little Khovanov homology
(`Kirby.ExoticTrace.sum_finrank_homology_cable_kinkedMirror_lt`). So the traces are not
diffeomorphic (`Kirby.ExoticTrace.isEmpty_diffeomorph_doubleTwist_pretzel`), whatever is asked of
orientations. -/
theorem knotTrace_fiveTwo_pretzel_exotic_proved :
    (∃ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.IsDoubleTwist 2 (-3) K) ∧
    (∃ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.IsPretzel [3, -3, -8] K) ∧
    (∀ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.IsPretzel [3, -3, -8] K → Knot.IsSlice K) ∧
    ∀ K₁ K₂ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.IsDoubleTwist 2 (-3) K₁ → Knot.IsPretzel [3, -3, -8] K₂ →
      (∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 4) X)
        (_ : IsManifold (𝓡∂ 4) 1 X) (o : Manifold.Orientation (𝓡∂ 4) X),
        IsKnotTrace K₁ (-1) X o) ∧
      (∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 4) X)
        (_ : IsManifold (𝓡∂ 4) 1 X) (o : Manifold.Orientation (𝓡∂ 4) X),
        IsKnotTrace K₂ (-1) X o) ∧
      ∀ (X₁ : Type) [TopologicalSpace X₁] [ChartedSpace (EuclideanHalfSpace 4) X₁]
        [IsManifold (𝓡∂ 4) 1 X₁] (o₁ : Manifold.Orientation (𝓡∂ 4) X₁)
        (X₂ : Type) [TopologicalSpace X₂] [ChartedSpace (EuclideanHalfSpace 4) X₂]
        [IsManifold (𝓡∂ 4) 1 X₂] (o₂ : Manifold.Orientation (𝓡∂ 4) X₂),
        IsKnotTrace K₁ (-1) X₁ o₁ → IsKnotTrace K₂ (-1) X₂ o₂ →
          Nonempty (X₁ ≃ₜ X₂) ∧ IsEmpty (X₁ ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ X₂) :=
  let ⟨e₁, e₂, h⟩ := knotTrace_fiveTwo_pretzel_homeomorphic_proved
  ⟨e₁, e₂, fun _ hK => Knot.isSlice_of_isPretzel_three_neg_three_neg_eight hK, fun K₁ K₂ h₁ h₂ =>
    let ⟨t₁, t₂, hh⟩ := h K₁ K₂ h₁ h₂
    ⟨t₁, t₂, fun X₁ _ _ _ o₁ X₂ _ _ _ o₂ ht₁ ht₂ =>
      ⟨hh X₁ o₁ X₂ o₂ ht₁ ht₂,
        ExoticTrace.isEmpty_diffeomorph_doubleTwist_pretzel h₁ h₂ ht₁ ht₂⟩⟩⟩

end Kirby
