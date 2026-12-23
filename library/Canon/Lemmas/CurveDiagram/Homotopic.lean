/-
First properties of the homotopy of curve diagrams.
-/
import Canon.Skein.Diagram.Curve

/-!
# First properties of the homotopy of curve diagrams

* `CurveDiagram.homotopic_refl` : every curve diagram is homotopic to itself.
* `CurveDiagram.Homotopic.nA_eq`, `CurveDiagram.Homotopic.nL_eq` : homotopic diagrams have the
  same number of arcs and the same number of loops.
-/

open Set

namespace CurveDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S} {D D' : CurveDiagram I S P}

/-- Every curve diagram is homotopic to itself, by the constant family. -/
theorem homotopic_refl (D : CurveDiagram I S P) : D.Homotopic D :=
  ⟨{ F := fun c q ↦ D.path c q.2
     continuousOn := fun c ↦ (D.contMDiffOn c).continuousOn.comp continuous_snd.continuousOn
       fun _ hq ↦ hq.2
     zero := fun _ _ _ ↦ rfl
     one := ⟨Equiv.refl _, Equiv.refl _, fun c ↦ ⟨Homeomorph.refl ℝ, by
       rcases c with i | j
       · exact ⟨image_id _, fun _ ↦ Or.inl fun _ ↦ rfl, fun _ _ ↦ rfl⟩
       · exact ⟨image_id _, fun _ ↦ Or.inl fun _ ↦ rfl, fun _ _ ↦ rfl⟩⟩⟩
     periodic := fun j _ ↦ D.periodic j
     end_mem := fun i _ _ ↦ D.end_mem i
     notMem := fun c _ _ s hs h ↦ D.notMem c s hs (Or.inr h) }⟩

/-- Homotopic curve diagrams have the same number of arcs. -/
theorem Homotopic.nA_eq (h : D.Homotopic D') : D.nA = D'.nA := by
  obtain ⟨d⟩ := h
  obtain ⟨σA, -, -⟩ := d.one
  simpa using Fintype.card_congr σA

/-- Homotopic curve diagrams have the same number of loops. -/
theorem Homotopic.nL_eq (h : D.Homotopic D') : D.nL = D'.nL := by
  obtain ⟨d⟩ := h
  obtain ⟨-, σL, -⟩ := d.one
  simpa using Fintype.card_congr σL

end CurveDiagram
