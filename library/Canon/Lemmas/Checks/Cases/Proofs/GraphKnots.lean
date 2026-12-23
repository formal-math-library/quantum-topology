/-
Banded knots of all elements of the fundamental group of a closed surface.
-/
import Canon.Knot.LoopGraph
import Canon.Lemmas.Knot.LoopGraph
import Canon.Lemmas.Knot.TubeExistenceCompact
import Canon.Lemmas.NegativeDefiniteFilling.Proofs.LoopTube.Embedded
import Canon.Manifold.Orientation.IsProduct

/-!
# A banded knot for every element of the fundamental group

A closed curve in a closed surface is homotopic to a smooth one.  The graph of the smooth curve is a
knot of the product of the surface with the circle, and in a compact oriented 3-manifold every knot
has a tube.  So the theorem on the polynomials of the elements of the fundamental group of a closed
surface, stated for a banded knot of the element, is about every element.

## Main result

* `Checks.GraphKnots.exists_isGraphOf`: a banded knot of a given element.
-/

open FundamentalGroup
open scoped Manifold ContDiff

namespace Checks.GraphKnots

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- Every element of the fundamental group of a surface is represented by a smooth closed curve. -/
theorem exists_contMDiff_representsLoop {x₀ : S} (γ : FundamentalGroup S x₀) :
    ∃ c : C(Circle, S), ContMDiff (𝓡 1) (𝓡 2) ∞ c ∧ RepresentsLoop γ c := by
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath γ)
  obtain ⟨ℓ, hℓ⟩ := exists_circleMap p
  obtain ⟨c, hc, h⟩ := FloerAnalysis.LoopSurgery.exists_contMDiff_homotopic (n := 2) ℓ
  exact ⟨c, hc, (representsLoop_fromPath p ℓ hℓ).of_homotopic h⟩

/-- **A banded knot of a given element.**  In every oriented 3-manifold that is the product of a
closed oriented surface and an oriented circle, every element of the fundamental group of the
surface has a banded knot. -/
theorem exists_isGraphOf [CompactSpace S] {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {oS : Manifold.Orientation (𝓡 2) S}
    {oC : Manifold.Orientation (𝓡 1) Circle} {φ : M → S × Circle} (hφ : o.IsProduct oS oC φ)
    {x₀ : S} (γ : FundamentalGroup S x₀) :
    ∃ (K : Knot.Link (𝓡 3) M 1) (TK : Knot.Tube K), TK.IsGraphOf (𝓡 2) φ γ := by
  obtain ⟨⟨ψ, rfl⟩, -⟩ := hφ
  have : T2Space M := ψ.toHomeomorph.symm.t2Space
  have : CompactSpace M := ψ.toHomeomorph.symm.compactSpace
  obtain ⟨c, hc, hγ⟩ := exists_contMDiff_representsLoop γ
  obtain ⟨TK⟩ := ((Knot.graphKnot c hc).mapDiffeo ψ.symm).nonempty_tube_of_compactSpace o
  exact ⟨_, TK, ⟨ψ, rfl⟩, c, hγ, fun t => ψ.apply_symm_apply _⟩

end Checks.GraphKnots
