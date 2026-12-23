/-
Doubly pointed diagrams of knots in the three-sphere as the data that τ is read from.
-/
import Canon.FloerAnalysis.Moves
import Canon.HeegaardFloer.Holomorphic.KnotFiltered

/-!
# Doubly pointed diagrams as data for τ

A pointed diagram with one basepoint which, with a further point, is a diagram of a knot in the
three-sphere gives the two families of curves and the two points of a diagram of the knot as the
knot-filtered complex takes them: the circles become the subsets of the surface.

## Main results

* `FloerAnalysis.Diag.isKnotFilteredDiagram_of_isKnotDiagramOf`.
-/

open Set Function
open scoped Manifold ContDiff

namespace FloerAnalysis.Diag

/-- A doubly pointed diagram of a knot of the three-sphere, its circles taken as subsets of the
surface, is a diagram of the knot for the knot-filtered complex. -/
theorem isKnotFilteredDiagram_of_isKnotDiagramOf (D : PointedDiagram) (hk : D.k = 1)
    {z : Fin D.k → D.Surface}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K) (i : Fin D.k) :
    HeegaardFloer.IsKnotFilteredComplex.IsDiagramOf (range ∘ D.lower) (range ∘ D.upper) (D.w i)
      (z i) K := by
  obtain ⟨g, k, d, hd, hd0, S, hT, lower, upper, w, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := D
  dsimp only at hk h z i ⊢
  subst hk
  obtain rfl : d = g := by omega
  obtain ⟨H₁, H₂, ι, hι, hK⟩ := h
  have hw : (![ι (w i)] : Fin 1 → _) = ι ∘ w := funext fun j => by
    rw [Matrix.cons_val_fin_one, comp_apply, Subsingleton.elim i j]
  have hz : (![ι (z i)] : Fin 1 → _) = ι ∘ z := funext fun j => by
    rw [Matrix.cons_val_fin_one, comp_apply, Subsingleton.elim i j]
  refine ⟨H₁, H₂, fun j => ι ∘ lower j, fun j => ι ∘ upper j, ι, ?_, ?_, fun j => ?_,
    fun j => ?_⟩
  · rw [hw, hz]
    exact hK
  · rw [hw]
    exact hι
  · rw [range_comp, preimage_image_eq _ hι.complexStructure.isEmbedding.injective]
    rfl
  · rw [range_comp, preimage_image_eq _ hι.complexStructure.isEmbedding.injective]
    rfl

end FloerAnalysis.Diag
