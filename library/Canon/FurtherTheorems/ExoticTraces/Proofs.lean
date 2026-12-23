/-
The interiors of two homeomorphic knot traces are not diffeomorphic: proof.
-/
import Canon.Kirby.KnotTrace.Proofs.Homeomorphic
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.Knot.PretzelRibbon.Main
import Canon.Lemmas.FurtherTheorems.ExoticTraces.NotDiffeomorphic
import Canon.FurtherTheorems.ExoticTraces.Statements

/-!
# The interiors of the `(-1)`-traces of `-5₂` and `P(3, -3, -8)`: proof

The homeomorphism between the traces restricts to the interiors.  A diffeomorphism between the
interiors would carry the sphere of the slice knot `P(3, -3, -8)` into the trace of `-5₂`, where no
embedded sphere generates the second homology.
-/

open scoped Manifold ContDiff
open Metric TopologicalSpace

namespace FurtherTheorems.ExoticTraces

/-- **The interiors of `X₋₁(-5₂)` and `X₋₁(P(3, -3, -8))` are exotic.**

Route: the traces are homeomorphic by `Kirby.knotTrace_fiveTwo_pretzel_homeomorphic_proved` (the
blow-downs and the theorem of Freedman and Boyer), and a homeomorphism keeps interiors
(`Brouwer.isInteriorPoint_iff_of_isOpenEmbedding`).  In place of the skein lasagna module of an
interior: `P(3, -3, -8)` is slice (`Knot.isSlice_of_isPretzel_three_neg_three_neg_eight`), so a
sphere generates the second homology of its trace; a diffeomorphism of the interiors carries it to
such a sphere in the other trace (`surjective_homologyMap_interiorSphereMap`), which the Khovanov
homology of cables forbids (`Kirby.ExoticTrace.not_surjective_homologyMap_doubleTwist`). -/
theorem interior_knotTrace_fiveTwo_pretzel_exotic_proved :
    (∃ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.IsDoubleTwist 2 (-3) K) ∧
    (∃ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.IsPretzel [3, -3, -8] K) ∧
    ∀ K₁ K₂ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.IsDoubleTwist 2 (-3) K₁ → Knot.IsPretzel [3, -3, -8] K₂ →
      (∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 4) X)
        (_ : IsManifold (𝓡∂ 4) ∞ X) (o : Manifold.Orientation (𝓡∂ 4) X),
        Kirby.IsKnotTrace K₁ (-1) X o) ∧
      (∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 4) X)
        (_ : IsManifold (𝓡∂ 4) ∞ X) (o : Manifold.Orientation (𝓡∂ 4) X),
        Kirby.IsKnotTrace K₂ (-1) X o) ∧
      ∀ (X₁ : Type) [TopologicalSpace X₁] [ChartedSpace (EuclideanHalfSpace 4) X₁]
        [IsManifold (𝓡∂ 4) ∞ X₁] (o₁ : Manifold.Orientation (𝓡∂ 4) X₁)
        (X₂ : Type) [TopologicalSpace X₂] [ChartedSpace (EuclideanHalfSpace 4) X₂]
        [IsManifold (𝓡∂ 4) ∞ X₂] (o₂ : Manifold.Orientation (𝓡∂ 4) X₂),
        Kirby.IsKnotTrace K₁ (-1) X₁ o₁ → Kirby.IsKnotTrace K₂ (-1) X₂ o₂ →
          ∃ (U₁ : Opens X₁) (U₂ : Opens X₂),
            (U₁ : Set X₁) = (𝓡∂ 4).interior X₁ ∧ (U₂ : Set X₂) = (𝓡∂ 4).interior X₂ ∧
            (ConnectedSpace U₁ ∧ BoundarylessManifold (𝓡∂ 4) U₁ ∧ NoncompactSpace U₁) ∧
            (ConnectedSpace U₂ ∧ BoundarylessManifold (𝓡∂ 4) U₂ ∧ NoncompactSpace U₂) ∧
            Nonempty (U₁ ≃ₜ U₂) ∧ IsEmpty (U₁ ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ U₂) := by
  obtain ⟨e₁, e₂, h⟩ := Kirby.knotTrace_fiveTwo_pretzel_homeomorphic_proved
  have hX (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
      ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 4) X)
        (_ : IsManifold (𝓡∂ 4) ∞ X) (o : Manifold.Orientation (𝓡∂ 4) X),
        Kirby.IsKnotTrace K (-1) X o :=
    (Kirby.ExoticTrace.exists_isKnotTrace K (-1)).imp fun _ ⟨t, _, h⟩ => ⟨t, h⟩
  refine ⟨e₁, e₂, fun K₁ K₂ h₁ h₂ => ⟨hX K₁, hX K₂, fun X₁ _ _ _ o₁ X₂ _ _ _ o₂ t₁ t₂ => ?_⟩⟩
  obtain ⟨f⟩ := (h K₁ K₂ h₁ h₂).2.2 X₁ o₁ X₂ o₂ t₁ t₂
  exact ⟨⟨_, (𝓡∂ 4).isOpen_interior (n := ∞) (by simp)⟩,
    ⟨_, (𝓡∂ 4).isOpen_interior (n := ∞) (by simp)⟩, rfl, rfl, isOpenManifold_interior t₁ rfl,
    isOpenManifold_interior t₂ rfl, ⟨f.subtype fun x =>
      (Brouwer.isInteriorPoint_iff_of_isOpenEmbedding (𝓡∂ 4) (𝓡∂ 4) f.isOpenEmbedding x).symm⟩,
    isEmpty_diffeomorph_interior h₁ (Knot.isSlice_of_isPretzel_three_neg_three_neg_eight h₂) t₁ t₂
      rfl rfl⟩

end FurtherTheorems.ExoticTraces
