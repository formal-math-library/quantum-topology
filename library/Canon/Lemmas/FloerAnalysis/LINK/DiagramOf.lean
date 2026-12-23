/-
Diagrams with numbered pairs of basepoints of a link.
-/
import Canon.Lemmas.FloerAnalysis.Grid.SurfaceDiagram
import Canon.Lemmas.FloerAnalysis.LINK.MoveChain
import Canon.Manifold3.LinkDiagram

/-!
# Numbered diagrams of a link

A diagram with numbered pairs of basepoints is a diagram of an oriented link, the pair `i` lying
on the component `comp i`, when its surface is the surface of a Heegaard diagram with a complex
structure that is compatible with the link and whose basepoints of the pair `i` are on that
component (Manolescu, Ozsváth and Sarkar, Section 2).  The surface of a diagram in the manifold
gives one.

## Main definitions and results

* `FloerAnalysis.Link.LinkPointed.IsDiagramOfLink`: the relation.
* `FloerAnalysis.Link.LinkPointed.ofComplex`: the numbered diagram of a diagram in the manifold.
* `FloerAnalysis.Link.LinkPointed.isDiagramOfLink_ofComplex`: it is a diagram of the link.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link.LinkPointed

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {k r : ℕ}

/-- The numbers of circles of a diagram and of its numbered form agree. -/
theorem genus_add_sub_one (P : LinkPointed k) : P.D.genus + k - 1 = P.D.d := by
  have h1 := P.D.d_add_one
  have h2 := P.k_eq
  omega

/-- The numbered diagram `P` is a diagram of the link `L`, the pair `i` on the component
`comp i`. -/
def IsDiagramOfLink (P : LinkPointed k) (o : Manifold.Orientation (𝓡 3) M)
    (L : Knot.Link (𝓡 3) M r) (comp : Fin k → Fin r) : Prop :=
  ∃ (H₁ H₂ : Set M) (ι : P.D.Surface → M),
    IsComplexHeegaardDiagram o P.D.genus k H₁ H₂
      (fun i => ι ∘ P.D.lower (Fin.cast P.genus_add_sub_one i))
      (fun i => ι ∘ P.D.upper (Fin.cast P.genus_add_sub_one i)) (ι ∘ P.w) ι ∧
    Manifold3.IsLinkDiagram P.D.genus k H₁ H₂
      (fun i => ι ∘ P.D.lower (Fin.cast P.genus_add_sub_one i))
      (fun i => ι ∘ P.D.upper (Fin.cast P.genus_add_sub_one i)) (ι ∘ P.w) (ι ∘ P.z) L ∧
    ∀ i, ι (P.w i) ∈ range (L (comp i)) ∧ ι (P.z i) ∈ range (L (comp i))

variable {o : Manifold.Orientation (𝓡 3) M} {g : ℕ} {H₁ H₂ : Set M}
  {α β : Fin (g + k - 1) → Circle → M} {w : Fin k → M}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → M}
  {a b : Fin (g + k - 1) → Circle → S} {w' : Fin k → S}

/-- The numbered diagram on the surface of a diagram in the manifold with circles. -/
abbrev ofComplex (h : IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι) (hd : 0 < g + k - 1)
    (hab : ∀ i u, ι (a i u) = α i u ∧ ι (b i u) = β i u) (hw : ∀ i, ι (w' i) = w i)
    (z' : Fin k → S) : LinkPointed k where
  D := PointedDiagram.ofComplex h hd hab hw
  w := w'
  z := z'
  w_injective i j hij := h.isPointed.basepoint_injective (by rw [← hw i, ← hw j, hij])
  range_w := rfl

/-- It is a diagram of the link with which the diagram in the manifold is compatible. -/
theorem isDiagramOfLink_ofComplex (h : IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι)
    (hd : 0 < g + k - 1) (hab : ∀ i u, ι (a i u) = α i u ∧ ι (b i u) = β i u)
    (hw : ∀ i, ι (w' i) = w i) {z : Fin k → M} {z' : Fin k → S} (hz : ∀ i, ι (z' i) = z i)
    {L : Knot.Link (𝓡 3) M r} {comp : Fin k → Fin r}
    (hL : Manifold3.IsLinkDiagram g k H₁ H₂ α β w z L)
    (hwz : ∀ i, w i ∈ range (L (comp i)) ∧ z i ∈ range (L (comp i))) :
    (ofComplex h hd hab hw z').IsDiagramOfLink o L comp := by
  have ea : (fun i => ι ∘ a i) = α := funext fun i => funext fun u => (hab i u).1
  have eb : (fun i => ι ∘ b i) = β := funext fun i => funext fun u => (hab i u).2
  have ew : ι ∘ w' = w := funext hw
  have ez : ι ∘ z' = z := funext hz
  subst ea eb ew ez
  exact ⟨H₁, H₂, ι, h, hL, hwz⟩

end FloerAnalysis.Link.LinkPointed
