/-
The operations on plane diagrams correspond to the operations on links.
-/
import Canon.Diagram.Projection
import Canon.Knot.Standard
import Canon.Lemmas.Diagram.PlaneUnique
import Canon.Lemmas.Knot.Isotopy

/-!
# Naturality of the projection of a link onto its diagram

The operations on plane diagrams are the shadows of the operations on links with the same names:
if the plane diagram `D` is the vertical projection of the link `L` in `ℝ³`, then

* the mirror diagram `D.mirror` is the projection of the mirror image `L.mirror` (the reflection of
  `L` in the horizontal plane);
* `D.reindex σ` is the projection of `L.reindex σ`;
* `D.reorient ε` is the projection of `L.reorient ε`, and `D.reverse` of `L.reverse`.

The same holds with "is a diagram of" in place of "is the projection of".
-/

open scoped Manifold ContDiff

namespace Diagram

namespace PlaneDiagram

variable {n : ℕ}

/-- The mirror diagram is the projection of the mirror image of the link. -/
theorem IsProjectionOf.mirror {D : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsProjectionOf L) : D.mirror.IsProjectionOf L.mirror := by
  have hap : ∀ i t, L.mirror i t = !₂[L i t 0, L i t 1, -L i t 2] := fun i t => rfl
  refine ⟨fun i t => ?_, fun i j s t hst hne => ?_⟩
  · show D i t = vertProj (L.mirror i t)
    rw [h.1 i t, hap]
    ext k
    fin_cases k <;> simp [vertProj]
  · have hst' : D i s = D j t := hst
    show ((∃ j t, D i s = D j t ∧ ¬ SameParam i j s t) ∧ ¬ D.IsOver i s) ↔
      L.mirror j t 2 < L.mirror i s 2
    have e1 : L.mirror j t 2 = -L j t 2 := by rw [hap]; simp
    have e2 : L.mirror i s 2 = -L i s 2 := by rw [hap]; simp
    rw [e1, e2, neg_lt_neg_iff]
    rcases h.height_lt_or hst' hne with ⟨ho, hz⟩ | ⟨ho, hz⟩
    · exact ⟨fun hc => absurd ho hc.2, fun hc => absurd hc (not_lt.2 hz.le)⟩
    · exact ⟨fun _ => hz, fun _ => ⟨⟨j, t, hst', hne⟩, ho⟩⟩

/-- The diagram with relabelled components is the projection of the link with relabelled
components. -/
theorem IsProjectionOf.reindex {D : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsProjectionOf L) (σ : Equiv.Perm (Fin n)) :
    (D.reindex σ).IsProjectionOf (L.reindex σ) :=
  ⟨fun i t => h.1 (σ i) t, fun i j s t hst hne =>
    h.2 (σ i) (σ j) s t hst fun hs => hne ⟨σ.injective hs.1, hs.2⟩⟩

/-- The diagram with some components reversed is the projection of the link with the same
components reversed. -/
theorem IsProjectionOf.reorient {D : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsProjectionOf L) (ε : Fin n → Bool) :
    (D.reorient ε).IsProjectionOf (L.reorient ε) :=
  ⟨fun i t => h.1 i (flipParam (ε i) t), fun i j s t hst hne =>
    h.2 i j (flipParam (ε i) s) (flipParam (ε j) t) hst
      fun hs => hne ((sameParam_flipParam ε).1 hs)⟩

/-- The reversed diagram is the projection of the reversed link. -/
theorem IsProjectionOf.reverse {D : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsProjectionOf L) : D.reverse.IsProjectionOf L.reverse :=
  h.reorient fun _ => true

/-- The mirror diagram is a diagram of the mirror image of the link. -/
theorem IsDiagramOf.mirror {D : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsDiagramOf L) : D.mirror.IsDiagramOf L.mirror := by
  obtain ⟨L', h1, h2⟩ := h
  exact ⟨L'.mirror, h1.map _ _ _ _, h2.mirror⟩

/-- The diagram with relabelled components is a diagram of the link with relabelled components. -/
theorem IsDiagramOf.reindex {D : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsDiagramOf L) (σ : Equiv.Perm (Fin n)) :
    (D.reindex σ).IsDiagramOf (L.reindex σ) := by
  obtain ⟨L', h1, h2⟩ := h
  exact ⟨L'.reindex σ, h1.reindex σ, h2.reindex σ⟩

/-- The diagram with some components reversed is a diagram of the link with the same components
reversed. -/
theorem IsDiagramOf.reorient {D : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsDiagramOf L) (ε : Fin n → Bool) :
    (D.reorient ε).IsDiagramOf (L.reorient ε) := by
  obtain ⟨L', h1, h2⟩ := h
  exact ⟨L'.reorient ε, h1.reorient ε, h2.reorient ε⟩

/-- The reversed diagram is a diagram of the reversed link. -/
theorem IsDiagramOf.reverse {D : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsDiagramOf L) : D.reverse.IsDiagramOf L.reverse :=
  h.reorient fun _ => true

end PlaneDiagram

end Diagram
