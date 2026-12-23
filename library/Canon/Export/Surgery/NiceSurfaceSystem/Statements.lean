/-
Nice systems of curves in classes closed under finger moves and handleslides.
-/
import Canon.Export.Surgery.FingerMove
import Canon.Export.Surgery.SlideSite
import Canon.Export.Surgery.SurfaceDiagram

/-!
# A closed class of systems of curves has a nice one
-/

open Set
open scoped Manifold ContDiff

namespace Export

/-- Let a class `C` of systems of curves on a closed oriented surface consist of multi-pointed
diagrams with the basepoints `w`, all avoiding the further points `z`, contain the diagram
`(α₀, β₀, w)`, and be closed under finger moves and handleslides which avoid the basepoints and
`z`.  Then some system of `C` is nice relative to the basepoints together with `z`: each region
free of these points is a bigon or a square.

Catalogue: qt-thm-w-export-exists-isnice-of-closed
Convention: a system of curves is a pair of families of parametrised circles and closure asks for some member with the moved images; the moves use the models fixed in their definitions. -/
theorem exists_niceSystem_of_closed {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S]
    [CompactSpace S] (o : Manifold.Orientation (𝓡 2) S) {g k l : ℕ}
    (α₀ β₀ : Fin (g + k - 1) → Circle → S) (w : Fin k → S)
    (hH : IsSurfaceDiagram o g k α₀ β₀ w) (z : Fin l → S)
    (C : (Fin (g + k - 1) → Circle → S) → (Fin (g + k - 1) → Circle → S) → Prop)
    (hdiagram : ∀ α β, C α β → IsSurfaceDiagram o g k α β w ∧
      ∀ i j u, α j u ≠ z i ∧ β j u ≠ z i)
    (hmem : C α₀ β₀)
    (hfinger : ∀ α β, C α β → ∀ (j : Fin (g + k - 1))
      (c : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))),
      IsFingerChart o α β (range w ∪ range z) j c →
        ∃ α' β', C α' β' ∧ IsFingerMove o α β (range w ∪ range z) j c α' β')
    (hslide : ∀ α β, C α β → ∀ (src over : Fin (g + k - 1)) (r : ℝ)
      (f : EuclideanSpace ℝ (Fin 2) → S), IsSlideSite o α β (range w ∪ range z) src over r f →
      ∃ α' β', C α' β' ∧ IsSlidSystem o α β (range w ∪ range z) src over r f α' β') :
    ∃ α β, C α β ∧ Manifold3.IsNiceDiagram (univ : Set S) α β (range w ∪ range z) :=
  sorry

end Export
