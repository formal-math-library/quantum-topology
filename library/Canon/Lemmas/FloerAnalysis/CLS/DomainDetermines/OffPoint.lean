/-
A point off the curves of a pointed diagram.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.BoundaryConstant
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves

/-!
# Points off the curves

Beside a point of one curve that is on no curve of the other family lie points off all the
curves.  In particular a pointed diagram has a basepoint.

## Main results

* `FloerAnalysis.DomainDetermines.exists_mem_offCurves`: points off two crossing families.
* `FloerAnalysis.DomainDetermines.one_le_k`: a pointed diagram has a basepoint.
-/

open Set Filter Topology HeegaardFloer

noncomputable section

namespace FloerAnalysis.DomainDetermines

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Circle → S}

omit [Nonempty S] in
/-- Two crossing families of curves do not cover the surface. -/
theorem exists_mem_offCurves (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
    (hab : CurveFamily.Crosses a b) (k : Fin d) :
    ∃ w, (∀ j, w ∉ range (a j)) ∧ ∀ j, w ∉ range (b j) := by
  obtain ⟨θ, hθ⟩ := exists_angle_notMem ha hb hab k
  obtain ⟨ε, h⟩ := (eventually_arguments ha hb k θ hθ).exists
  refine ⟨pencilPoint (a k (Circle.exp θ)) (ε * (Complex.I * velocity (a k) (Circle.exp θ))),
    fun j hj => ?_, fun j hj => ?_⟩
  · exact ((h _ rfl).1 _ ⟨j, Or.inl hj⟩).1 ((pencilForm_eq_zero_iff _ _).2 rfl)
  · exact ((h _ rfl).1 _ ⟨j, Or.inr hj⟩).1 ((pencilForm_eq_zero_iff _ _).2 rfl)

/-- A pointed diagram has a basepoint. -/
theorem one_le_k (D : PointedDiagram) : 1 ≤ D.k := by
  obtain ⟨w, hw, -⟩ := exists_mem_offCurves D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    ⟨0, D.d_pos⟩
  obtain ⟨m, -, -⟩ := D.lower_component w (by simpa using hw)
  exact m.pos

end FloerAnalysis.DomainDetermines
