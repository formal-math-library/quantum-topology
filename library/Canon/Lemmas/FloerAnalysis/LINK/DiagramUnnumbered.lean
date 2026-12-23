/-
A numbered diagram of a link is a diagram of the manifold.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.LINK.DiagramOf

/-!
# Forgetting the numbering

The numbered basepoints of a diagram of a link are the basepoints of its pointed diagram in some
order, and the conditions on a diagram of a manifold do not see the order.

## Main results

* `FloerAnalysis.Link.isPointedHeegaardDiagram_reindex`: another order of the basepoints.
* `FloerAnalysis.Link.LinkPointed.IsDiagramOfLink.isDiagramOf`: the diagram of the manifold.
-/

open Set Function HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

/-- The basepoints of a pointed Heegaard diagram may be taken in another order. -/
theorem isPointedHeegaardDiagram_reindex {M : Type*} [TopologicalSpace M] [T2Space M] {g k : ℕ}
    {H₁ H₂ : Set M} {α β : Fin (g + k - 1) → Circle → M} {w : Fin k → M}
    (h : Manifold3.IsPointedHeegaardDiagram g k H₁ H₂ α β w) (e : Fin k ≃ Fin k) :
    Manifold3.IsPointedHeegaardDiagram g k H₁ H₂ α β (w ∘ e) where
  isHeegaardSplitting := h.isHeegaardSplitting
  lower_isEmbedding := h.lower_isEmbedding
  upper_isEmbedding := h.upper_isEmbedding
  lower_subset := h.lower_subset
  upper_subset := h.upper_subset
  lower_disjoint := h.lower_disjoint
  upper_disjoint := h.upper_disjoint
  lower_bounds := h.lower_bounds
  upper_bounds := h.upper_bounds
  transverse := h.transverse
  basepoint_pos := h.basepoint_pos
  basepoint_injective := h.basepoint_injective.comp e.injective
  basepoint_mem i := h.basepoint_mem (e i)
  lower_component x hx := by
    obtain ⟨i, hi, huniq⟩ := h.lower_component x hx
    exact ⟨e.symm i, by simpa using hi, fun j hj => e.injective (by simpa using huniq _ hj)⟩
  upper_component x hx := by
    obtain ⟨i, hi, huniq⟩ := h.upper_component x hx
    exact ⟨e.symm i, by simpa using hi, fun j hj => e.injective (by simpa using huniq _ hj)⟩

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {k r : ℕ}

/-- A pointed diagram that is the surface of a complex Heegaard diagram with its basepoints in
some order is a diagram of the manifold. -/
theorem isDiagramOf_of_range_eq {D : PointedDiagram} {n : ℕ} (hn : D.k = n) {H₁ H₂ : Set M}
    {v : Fin n → D.Surface} (hv : Injective v) (hvr : range v = range D.w) {ι : D.Surface → M}
    {c : Fin (D.genus + n - 1) → Fin D.d} (hc : ∀ i, (c i : ℕ) = i)
    (h : IsComplexHeegaardDiagram o D.genus n H₁ H₂ (fun i => ι ∘ D.lower (c i))
      (fun i => ι ∘ D.upper (c i)) (ι ∘ v) ι) :
    D.IsDiagramOf o := by
  subst hn
  obtain rfl : c = Fin.cast D.genus_add_k_sub_one := funext fun i => Fin.ext (hc i)
  choose e he using fun i => hvr.symm.subset (mem_range_self (f := D.w) i)
  have hinj : Injective e := fun i j hij => D.w_injective (by rw [← he i, hij, he j])
  refine ⟨H₁, H₂, ι, ?_, h.complexStructure, h.lower_isSmoothEmbedding, h.upper_isSmoothEmbedding,
    h.exists_crossing⟩
  have hp := isPointedHeegaardDiagram_reindex h.isPointed
    (Equiv.ofBijective e (Finite.injective_iff_bijective.1 hinj))
  convert hp using 1
  funext i
  exact congrArg ι (he i).symm

/-- **A numbered diagram of a link is a diagram of its manifold.** -/
theorem LinkPointed.IsDiagramOfLink.isDiagramOf {P : LinkPointed k}
    {L : Knot.Link (𝓡 3) M r} {comp : Fin k → Fin r} (h : P.IsDiagramOfLink o L comp) :
    P.D.IsDiagramOf o := by
  obtain ⟨H₁, H₂, ι, hC, -, -⟩ := h
  exact isDiagramOf_of_range_eq P.k_eq P.w_injective P.range_w
    (c := fun i => Fin.cast P.genus_add_sub_one i) (fun i => rfl) hC

end FloerAnalysis.Link
