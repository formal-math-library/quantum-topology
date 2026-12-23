/-
The traces of two knots with framing -1 are homeomorphic: proof.
-/
import Canon.Kirby.KnotTrace.Statements
import Canon.Lemmas.Kirby.ExoticTrace.Existence
import Canon.Lemmas.Kirby.ExoticTrace.Proofs.BoundaryMoves.Chain.Assembly
import Canon.Lemmas.Kirby.ExoticTrace.Proofs.TraceTopology.EquivalentKnots
import Canon.TopManifold.SimplyConnectedFour.Proofs

/-!
# The `(-1)`-traces of `-5₂` and `P(3, -3, -8)` are homeomorphic

The boundaries agree by a chain of blow-downs and isotopies; the classification of simply
connected 4-manifolds bounded by homology spheres gives the homeomorphism.
-/

open scoped Manifold ContDiff
open Metric

namespace Kirby

/-- **The traces `X₋₁(-5₂)` and `X₋₁(P(3, -3, -8))` are homeomorphic.**

Route: the two surgeries are related by blow-downs of circles framed one and isotopies
(`Kirby.ExoticTrace.Chain.fennRourkeEquivalent_doubleTwist_pretzel`), each isotopy given by two
checked runs of triangle moves to drawings of one code; such moves keep the surgery
(`Kirby.IsSurgery.exists_homeomorphPreserves_of_fennRourkeEquivalent`), which is the boundary of
the trace. The theorem of Freedman and Boyer
(`TopManifold.exists_homeomorph_of_simplyConnected_of_isometry_proved`) extends the homeomorphism
of the boundaries over the traces, whose forms are `(-1)`
(`Kirby.ExoticTrace.nonempty_homeomorph_of_surgery`). It is used for smooth manifolds only, so the
Kirby-Siebenmann invariant, which Boyer's theorem compares, does not occur. -/
theorem knotTrace_fiveTwo_pretzel_homeomorphic_proved :
    (∃ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.IsDoubleTwist 2 (-3) K) ∧
    (∃ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.IsPretzel [3, -3, -8] K) ∧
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
        IsKnotTrace K₁ (-1) X₁ o₁ → IsKnotTrace K₂ (-1) X₂ o₂ → Nonempty (X₁ ≃ₜ X₂) :=
  ⟨ExoticTrace.exists_isDoubleTwist_two_neg_three,
    ExoticTrace.exists_isPretzel_three_neg_three_neg_eight, fun K₁ K₂ h₁ h₂ =>
      ⟨(ExoticTrace.exists_isKnotTrace K₁ (-1)).elim
          fun X ⟨_, _, _, _, o, h⟩ => ⟨X, inferInstance, inferInstance, inferInstance, o, h⟩,
        (ExoticTrace.exists_isKnotTrace K₂ (-1)).elim
          fun X ⟨_, _, _, _, o, h⟩ => ⟨X, inferInstance, inferInstance, inferInstance, o, h⟩,
        fun _ _ _ _ _ _ _ _ _ _ ht₁ ht₂ => ExoticTrace.nonempty_homeomorph_of_fennRourkeEquivalent
          TopManifold.exists_homeomorph_of_simplyConnected_of_isometry_proved.2
          (ExoticTrace.Chain.fennRourkeEquivalent_doubleTwist_pretzel h₁ h₂) ht₁ ht₂ rfl⟩⟩

end Kirby
