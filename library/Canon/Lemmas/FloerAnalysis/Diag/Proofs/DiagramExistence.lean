/-
Admissible pointed diagrams from smooth diagrams.
-/
import Canon.Lemmas.FloerAnalysis.Diag.Assembly
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.GenericStructureExists

/-!
# Existence of admissible pointed diagrams

A smooth diagram with one basepoint and positive genus gives, after a choice of complex structure
on its surface, a singly pointed diagram of the manifold, a doubly pointed diagram of the knot
when it is one of a knot, admissible when the smooth diagram is.

## Main results

* `FloerAnalysis.Diag.IsSmoothDiagram.exists_isDiagramOf`.
* `FloerAnalysis.Diag.IsSmoothDiagram.exists_isKnotDiagramOf`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Diag.IsSmoothDiagram

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {g : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → M} {H₁ H₂ : Set M}
  {a b : Fin (g + 1 - 1) → Circle → X} {w : Fin 1 → X}

/-- An admissible smooth diagram of positive genus gives an admissible singly pointed diagram of
the manifold. -/
theorem exists_isDiagramOf (h : IsSmoothDiagram o g 1 oX C H₁ H₂ a b w) (hg : 0 < g)
    (hA : Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) (fun i => level C ∘ a i)
      (fun j => level C ∘ b j) (range (level C ∘ w))) :
    ∃ D : PointedDiagram, D.k = 1 ∧ D.genus = g ∧ D.IsDiagramOf o ∧ D.IsAdmissible := by
  obtain ⟨S, _, _, _, _, _, _, _, oS, Φ, hoS, -, hΦ, -⟩ :=
    exists_generic_complexStructure h.isOfType oX (finite_empty (α := X))
  exact ⟨h.toPointedDiagram hoS hΦ (by omega), rfl, rfl, h.isDiagramOf hoS hΦ (by omega),
    h.isAdmissible hoS hΦ (by omega) hA⟩

/-- A smooth diagram of a knot, of positive genus and admissible for the first basepoint, gives
an admissible doubly pointed diagram of the knot. -/
theorem exists_isKnotDiagramOf (h : IsSmoothDiagram o g 1 oX C H₁ H₂ a b w) (hg : 0 < g)
    {z : Fin 1 → X} {K : Knot.Link (𝓡 3) M 1}
    (hK : Manifold3.IsKnotDiagram g 1 H₁ H₂ (fun i => level C ∘ a i) (fun j => level C ∘ b j)
      (level C ∘ w) (level C ∘ z) K)
    (hA : Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) (fun i => level C ∘ a i)
      (fun j => level C ∘ b j) (range (level C ∘ w))) :
    ∃ (D : PointedDiagram) (z' : Fin D.k → D.Surface),
      D.k = 1 ∧ D.genus = g ∧ D.IsKnotDiagramOf o z' K ∧ D.IsAdmissible := by
  obtain ⟨S, _, _, _, _, _, _, _, oS, Φ, hoS, -, hΦ, -⟩ :=
    exists_generic_complexStructure h.isOfType oX (finite_empty (α := X))
  exact ⟨h.toPointedDiagram hoS hΦ (by omega), Φ.symm ∘ z, rfl, rfl,
    h.isKnotDiagramOf hoS hΦ (by omega) hK, h.isAdmissible hoS hΦ (by omega) hA⟩

end FloerAnalysis.Diag.IsSmoothDiagram

end
