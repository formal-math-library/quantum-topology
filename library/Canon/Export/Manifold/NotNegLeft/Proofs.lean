/-
Proof that a map preserves orientation at a point for at most one orientation of the source.
-/
import Canon.Export.Manifold.NotNegLeft.Statements
import Canon.Lemmas.Export.LocalDegreePreserves

/-!
# Preservation at a point fails for the reversed orientation: proof

Two windows at the point are compared on their intersection.
-/

universe u

namespace Export.Manifold

/-- A map which preserves orientation at a point does not preserve it there for the reversed
orientation of the source.

Route: departs from the older theorem `Canon.IsTopologicallyOrientationPreservingAt.not_neg_left`,
which is about C¹ manifolds: here directly in local homology. `Export.not_window_neg` compares the two
windows by excision, and the local homology at a chart point is infinite cyclic
(`Export.localOrientation_ne_neg`). -/
theorem preservesOrientationAt_not_neg_left_proved {n : ℕ} [NeZero n] {M N : Type u}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    (o : TopManifold.ROrientation ℤ n M) (o' : TopManifold.ROrientation ℤ n N)
    {f : M → N} {x : M} (_hf : ContinuousAt f x)
    (h : PreservesOrientationAt o o' f x) :
    ¬ PreservesOrientationAt (reverseOrientation o) o' f x := by
  obtain ⟨U, hU, hxU, gU, hgU, hneU, α, ha, hb⟩ :=
    (Export.preservesOrientationAt_iff_window o o' f x).1 h
  intro h'
  obtain ⟨V, hV, hxV, gV, hgV, hneV, β, ha', hb'⟩ :=
    (Export.preservesOrientationAt_iff_window _ o' f x).1 h'
  exact Export.not_window_neg ⟨chartAt _ (f x), mem_chart_source _ _⟩ hU hV hxU hxV hgU hgV hneU
    hneV _ α β ha hb ha' hb'

end Export.Manifold
