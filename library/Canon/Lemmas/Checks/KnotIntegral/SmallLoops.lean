/-
The diagrams without small loops are those whose edges have directions.
-/
import Canon.Jacobi.KnotSeries
import Canon.Lemmas.Jacobi.LinkRelation

/-!
# Diagrams without small loops

The page sends a configuration of a diagram on a knot to the directions of the edges, and leaves
out the diagrams with a small loop.  These are the diagrams for which the map is not defined: an
edge has no direction when its two ends are one point.  The sum over all the diagrams loses nothing
by this, as a diagram with a small loop vanishes in `A(S¹)`.

## Main results

* `Checks.KnotIntegral.isLoopFree_iff_forall_ne`: the edges have directions at a configuration
  exactly when there is no small loop.
* `Checks.KnotIntegral.closedClass_eq_zero_of_not_isLoopFree`: a diagram with a small loop is zero.

## See more

* T. Ohtsuki (ed.), *Problems on invariants of knots and 3-manifolds*, §3.6
-/

open Jacobi Jacobi.Diagram Jacobi.TangleSpace

namespace Checks.KnotIntegral

variable {t s : ℕ} {D : Diagram (Fin t) (Fin s)}

/-- At a configuration of a diagram on a knot the two ends of every edge are different points, so
that every edge has a direction, exactly when the diagram has no small loop. -/
theorem isLoopFree_iff_forall_ne {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {c : (Fin s → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3))} (hc : c ∈ D.knotConfigurationDomain γ) :
    D.IsLoopFree ↔
      ∀ h, knotPosition γ c (vertexOf (D.pair h)) - knotPosition γ c (vertexOf h) ≠ 0 :=
  forall_congr' fun _ => (hc.2.2.ne_iff.symm.trans sub_ne_zero.symm)

/-- A diagram on the circle with a small loop vanishes, as the exchange of the two ends of the loop
changes the sign and not the diagram. -/
theorem closedClass_eq_zero_of_not_isLoopFree (k : Type*) [Field k] [CharZero k]
    (hD : ¬D.IsLoopFree) : D.closedClass k = 0 := by
  have : Invertible (2 : k) := invertibleOfNonzero two_ne_zero
  obtain ⟨h, hh⟩ := not_forall.1 hD
  rw [not_not] at hh
  rw [closedClass]
  split_ifs with hl
  · obtain ⟨v, i, j, hv⟩ : ∃ v i j, D.pair (Sum.inl (v, i)) = Sum.inl (v, j) := by
      rcases h with ⟨v, i⟩ | l <;> rcases hp : D.pair _ with ⟨w, j⟩ | m <;> rw [hp] at hh
      · exact ⟨v, i, j, hp.trans (congrArg (fun w => Sum.inl (w, j)) (Sum.inl.inj hh))⟩
      · cases hh
      · cases hh
      · exact absurd (hp.trans (congrArg Sum.inr (Sum.inr.inj hh))) (D.pair_ne _)
    have key := congrArg (ofGraph (k := k) (fun _ => SiteKind.circle) (D.toTangleDiagram hl))
      (cls_eq_zero_of_loop (R := k) D hv)
    exact (ofGraph_cls (k := k) _ (D.toTangleDiagram hl) _
      (D.toTangleDiagram hl).linked_leg).symm.trans (key.trans (map_zero _))
  · rfl

end Checks.KnotIntegral
