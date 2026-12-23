/-
The pointed diagram of a Heegaard diagram with a complex structure presents its manifold.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.CLS.ComplexDiagram

/-!
# The manifold of a pulled back pointed diagram

A pointed Heegaard diagram with a complex structure `ι : S → M` on its surface gives a pointed
diagram on the Riemann surface `S`, which is a diagram of the manifold.

## Main results

* `FloerAnalysis.PointedDiagram.isDiagramOf_ofComplex`: it presents the manifold.
-/

open scoped Manifold ContDiff

namespace FloerAnalysis.PointedDiagram

open HeegaardFloer

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {g k : ℕ} {H₁ H₂ : Set M}
  {α β : Fin (g + k - 1) → Circle → M} {w : Fin k → M}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → M}
  {a b : Fin (g + k - 1) → Circle → S} {w' : Fin k → S}

/-- The pulled back diagram is a diagram of the manifold. -/
theorem isDiagramOf_ofComplex (h : IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι)
    (hd : 0 < g + k - 1) (hab : ∀ i u, ι (a i u) = α i u ∧ ι (b i u) = β i u)
    (hw : ∀ i, ι (w' i) = w i) : (ofComplex h hd hab hw).IsDiagramOf o := by
  refine ⟨H₁, H₂, ι, ?_⟩
  rw [show (fun i => ι ∘ (ofComplex h hd hab hw).lower (Fin.cast
      (ofComplex h hd hab hw).genus_add_k_sub_one i)) = α from
      funext fun i => funext fun u => (hab i u).1,
    show (fun i => ι ∘ (ofComplex h hd hab hw).upper (Fin.cast
      (ofComplex h hd hab hw).genus_add_k_sub_one i)) = β from
      funext fun i => funext fun u => (hab i u).2,
    show ι ∘ (ofComplex h hd hab hw).w = w from funext hw]
  exact h

end FloerAnalysis.PointedDiagram
