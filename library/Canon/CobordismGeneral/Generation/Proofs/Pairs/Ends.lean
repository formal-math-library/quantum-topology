import Canon.CobordismGeneral.Generation.Proofs.Pairs.Filtration
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.BendMiddle

/-!
# Moving cells meet a class only at their ends

A simplex of a cylinder over neither end passes the middle of the interval.  So when every moving
cell off the boundary is outside a class as soon as some of its members are at the middle of the
motion, the cylinder meets that class only over the boundary and at its ends.

## Main results

* `CobordismGeneral.Generation.mem_cylinderEnds_of_middle`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat CobordismLow CobordismLow.Local
open Canon.Bordism (edgeParam)

noncomputable section

namespace CobordismGeneral.Generation

variable {N : ℕ} {K F : Diagram N} {S : SSet.{0}} {Bd : Sub K} {U : Sub F}
  (H : (K ⋙ tensorRight S) ⋙ tensorRight Δ[1] ⟶ F)

/-- **Only at the ends.** When a cell off the boundary with a member at the middle of the motion
is outside `U`, the cylinder meets `U` only over the boundary and at its two ends. -/
theorem mem_cylinderEnds_of_middle
    (hmid : ∀ {d : Index N} {l : SimplexCategoryᵒᵖ}
      (z : (((K ⋙ tensorRight S) ⋙ tensorRight Δ[1]).obj d).obj l) (s), ¬ Bd.Mem z.1.1 →
      (edgeParam z.2 s : ℝ) = 1 / 2 → ¬ U.Mem ((H.app d).app l z))
    {d : Index N} {l : SimplexCategoryᵒᵖ}
    (z : (((K ⋙ tensorRight S) ⋙ tensorRight Δ[1]).obj d).obj l)
    (h : U.Mem ((H.app d).app l z)) :
    (Sub.cylinderEnds (Bd.boxSub (⊥ : S.Subcomplex))).Mem z := by
  by_contra hno
  obtain ⟨s, hs⟩ := CobordismLow.Sites.exists_edgeParam_eq_half z.2
    (fun h₀ ↦ hno (Or.inr (Or.inl h₀))) fun h₁ ↦ hno (Or.inr (Or.inr h₁))
  exact hmid z s (fun hb ↦ hno (Or.inl (Or.inl hb))) hs h

end CobordismGeneral.Generation
