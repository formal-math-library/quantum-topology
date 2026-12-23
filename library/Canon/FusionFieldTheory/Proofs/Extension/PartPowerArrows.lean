/-
The vertex of the circle.
-/
import Canon.FusionFieldTheory.Proofs.Extension.PartArrows
import Canon.FusionFieldTheory.Proofs.Powers.Circle

/-!
# The vertex of the circle

The circle has one vertex, so what holds at the base point holds at every vertex.

## Main results

* `FusionFieldTheory.eq_circleBase`: the circle has one vertex.
-/

open CategoryTheory Simplicial Opposite Limits

noncomputable section

namespace FusionFieldTheory

/-- The circle has one vertex. -/
theorem eq_circleBase (k : circle _⦋0⦌) : k = circleBase := by
  obtain ⟨j, y, rfl⟩ := Types.jointly_surjective _
    (isColimitOfPreserves ((evaluation _ _).obj (op ⦋0⦌)) (colimit.isColimit (span _ _))) k
  rcases j with - | ⟨_ | _⟩
  · change (colimit.ι (span (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).ι
      (SSet.stdSimplex.isTerminalObj₀.from (∂Δ[1] : SSet.{0}))) WalkingSpan.zero).app (op ⦋0⦌) y =
        _
    rw [← colimit.w _ WalkingSpan.Hom.fst]
    obtain ⟨i, hi⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective
      (((∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).ι).app (op ⦋0⦌) y)
    exact (congrArg (fun z ↦ circleProj.app (op ⦋0⦌) z) hi.symm).trans (circleProj_app_vertex i)
  · obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective y
    exact circleProj_app_vertex i
  · obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective y
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    change (pushout.inr _ _ : (Δ[0] : SSet.{0}) ⟶ circle).app (op ⦋0⦌) _ = _
    rw [inr_eq_vertex_circleProj]
    exact circleProj_app_vertex 0

end FusionFieldTheory
