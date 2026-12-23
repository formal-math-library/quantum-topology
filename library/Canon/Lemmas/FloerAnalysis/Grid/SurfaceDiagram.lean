/-
Knots presented by a Heegaard diagram with a complex structure and by its pulled back diagram.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Bridge

/-!
# The knot of a pulled back pointed diagram

A pointed Heegaard diagram with a complex structure `ι : S → M` on its surface gives a pointed
diagram on the Riemann surface `S` (`FloerAnalysis.PointedDiagram.ofComplex`), which presents
every knot that the Heegaard diagram presents.

## Main results

* `FloerAnalysis.Grid.isKnotDiagramOf_ofComplex`: it is a diagram of the knot.
-/

open Set Topology HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Grid

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {g k : ℕ} {H₁ H₂ : Set M}
  {α β : Fin (g + k - 1) → Circle → M} {w : Fin k → M} {w' : Fin k → S} {ι : S → M}
  {a b : Fin (g + k - 1) → Circle → S}

/-- The diagram on the Riemann surface is a diagram of every knot that the Heegaard diagram
presents. -/
theorem isKnotDiagramOf_ofComplex (h : IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι)
    (hd : 0 < g + k - 1) (hab : ∀ i u, ι (a i u) = α i u ∧ ι (b i u) = β i u)
    (hw : ∀ i, ι (w' i) = w i) {z : Fin k → S} {K : Knot.Link (𝓡 3) M 1}
    (hK : Manifold3.IsKnotDiagram g k H₁ H₂ α β w (ι ∘ z) K) :
    (PointedDiagram.ofComplex h hd hab hw).IsKnotDiagramOf o z K := by
  have ea : (fun i => ι ∘ a i) = α := funext fun i => funext fun u => (hab i u).1
  have eb : (fun i => ι ∘ b i) = β := funext fun i => funext fun u => (hab i u).2
  have ew : ι ∘ w' = w := funext hw
  subst ea eb ew
  exact ⟨H₁, H₂, ι, h, hK⟩

end FloerAnalysis.Grid
