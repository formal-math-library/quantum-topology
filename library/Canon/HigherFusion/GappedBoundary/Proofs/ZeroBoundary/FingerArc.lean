/-
The arc with two free ends as a composite with the half-interval as first factor.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.FingerArc

/-!
# The arc with two free ends as a composite

The arc is the long edge of a cell of two steps in the direction `0` whose first edge is, up to
paths, the half-interval.

## Main results

* `HigherFusion.FingerArc.exists_composite_arc`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open HigherBord CobordismProgram

noncomputable section

namespace HigherFusion.FingerArc

variable {κ m : ℝ} {J₁ J₂ : IntSimplex 0 0}

/-- **The arc is a composite with the half-interval as first factor.** -/
theorem exists_composite_arc (hκ : 0 < κ)
    (hε : ∀ y ∈ Set.Icc (J₁.a 0 (ExtSimplex.vertex 0)) (J₁.b 0 (ExtSimplex.vertex 0)),
      |y - m| ≤ κ / 16) :
    ∃ d : (((freeBoundaryBord 2).obj (1 : ℕ)).curry _⦋2⦌).Obj,
      objMap (((freeBoundaryBord 2).obj (1 : ℕ)).curry.δ 1) d =
          (BdryChart.cell (isCell_pair hκ hε (J₂ := J₂)) fun _ : Fin 1 => 0) ∧
        SSet.π₀.mk (objMap (((freeBoundaryBord 2).obj (1 : ℕ)).curry.δ 2) d) =
          SSet.π₀.mk (X := (((freeBoundaryBord 2).obj (1 : ℕ)).curry _⦋1⦌).core)
            (halfInterval 2) := by
  refine ⟨BdryChart.cell (isCell_triple hκ hε (J₂ := J₂)) fun _ : Fin 1 => 0, ?_, ?_⟩
  · refine Eq.trans (Eq.trans ?_ (BdryChart.cell_reindex (isCell_triple hκ hε (J₂ := J₂))
      (fun _ : Fin 1 => (0 : ℝ)) fun i => (longStep i).toOrderHom))
      (BdryChart.cell_eq_cell _ _ _ _ ?_ fun _ _ _ => ⟨rfl, fun _ => rfl⟩)
    · rfl
    · rw [reindex_longStep]
  · refine Eq.trans (congrArg _ ?_) (π₀_mk_half hκ hε (J₂ := J₂))
    refine Eq.trans (Eq.trans ?_ (BdryChart.cell_reindex (isCell_triple hκ hε (J₂ := J₂))
      (fun _ : Fin 1 => (0 : ℝ)) fun i => (firstStep i).toOrderHom))
      (BdryChart.cell_eq_cell _ _ _ _ ?_ fun s p _ => ?_)
    · rfl
    · rw [BdryChart.moving_zero, BdryChart.moving_zero]
    · rw [ExtSimplex.stepTime_zero, Circle.frame_at]
      exact ⟨rfl, fun _ => rfl⟩

end HigherFusion.FingerArc

end
