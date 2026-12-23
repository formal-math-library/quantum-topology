/-
Loops as maps out of the circle.
-/
import Canon.FusionFieldTheory.Proofs.Powers.Circle

/-!
# Loops as maps out of the circle

A path whose two ends are one point is the restriction of a map out of the circle.

## Main results

* `FusionFieldTheory.exists_circle_desc`
-/

open CategoryTheory Limits Simplicial Opposite HigherCat

namespace FusionFieldTheory

/-- **A loop is a map out of the circle**, based at its point. -/
theorem exists_circle_desc {K : SSet.{0}} (P : Δ[1] ⟶ K) {x : K _⦋0⦌}
    (h : ∀ i, intervalVertex i ≫ P = SSet.const x) :
    ∃ l : circle ⟶ K, circleProj ≫ l = P ∧ l.app (op ⦋0⦌) circleBase = x := by
  have w : (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).ι ≫ P =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.const x :=
    SSet.boundary.hom_ext fun i ↦ by
      rw [SSet.boundary.ι_ι_assoc, SSet.comp_const, SSet.comp_const]
      fin_cases i
      · exact (congrArg (· ≫ P) SSet.stdSimplex.δ_zero_eq_const).trans (h 1)
      · exact (congrArg (· ≫ P) SSet.stdSimplex.δ_one_eq_const).trans (h 0)
  refine ⟨pushout.desc P (SSet.const x) w, pushout.inl_desc _ _ _, ?_⟩
  have hb := congrArg SSet.yonedaEquiv (h 0)
  rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hb
  exact ((congrArg (fun k ↦ k.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0))
    (pushout.inl_desc P (SSet.const x) w)).trans hb)

end FusionFieldTheory
