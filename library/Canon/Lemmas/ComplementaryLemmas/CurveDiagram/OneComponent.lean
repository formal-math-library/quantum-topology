/-
Curve diagrams with one component.
-/
import Canon.Skein.Diagram.Curve

/-!
# Diagrams with one component

A curve diagram with one component covers the image of this component.
-/

open Set CurveDiagram

namespace ComplementaryLemmas.CurveBranches

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S} {D : CurveDiagram I S P}

/-- A diagram with one component covers the image of this component. -/
theorem image_eq_support (hD : D.Connected) (c : Fin D.nA ⊕ Fin D.nL) :
    D.path c '' dom c = D.support := by
  have hn : D.nA + D.nL = 1 := hD
  have : Subsingleton (Fin D.nA ⊕ Fin D.nL) := by
    rw [← Fintype.card_le_one_iff_subsingleton]
    simp [hn]
  exact Subset.antisymm (subset_iUnion (fun c ↦ D.path c '' dom c) c)
    (iUnion_subset fun d ↦ by rw [Subsingleton.elim d c])

end ComplementaryLemmas.CurveBranches
