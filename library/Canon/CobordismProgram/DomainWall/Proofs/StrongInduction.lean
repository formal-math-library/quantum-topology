import Canon.Bordism.Higher.CobordismHypothesis.Proofs
import Canon.CobordismProgram.DomainWall.Proofs.Constancy
import Canon.CobordismProgram.DomainWall.Proofs.DimensionTwo
import Canon.CobordismProgram.Wall.Proofs.Line.Evaluation

/-!
# The induction on the dimension of the wall

The step to a wall of dimension `j + 2` uses the framed cobordism hypothesis, evaluation at the
crossing for walls of every lower dimension and a description `P` of the theories with a wall one
dimension lower, as pairs of a theory with regular wall and a cap.  It is thus a strong induction
which carries `P` with evaluation at the crossing, walls of dimensions zero and one being known.
The theories always form an `∞`-groupoid.

## Main results

* `CobordismProgram.Wall.evalCrossing_and_property_of_step`: walls of positive dimension.
* `CobordismProgram.Wall.cobordism_hypothesis_framed_domain_wall_of_step`: every dimension.
-/

open CategoryTheory HigherCat HigherBord CobordismLow

namespace CobordismProgram.Wall

variable (P : ∀ (j : ℕ) (C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 2)),
  IsSymmetricMonoidalComplete C → Prop)
  (htwo : ∀ (C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)
    (hC : IsSymmetricMonoidalComplete C), HasDuals C → P 0 C hC)
  (hstep : ∀ j,
    (∀ m, 1 ≤ m → ∀ D : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} m,
      IsSymmetricMonoidalComplete D → HasDuals D →
        HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint m D)) →
    (∀ m, m ≤ j + 1 → ∀ D : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} (m + 1),
      IsSymmetricMonoidalComplete D → HasDuals D →
        HigherCat.IsWeakEquivalence (PBordFrWallGamma.evalCrossing m D)) →
    (∀ (D : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 2))
      (hD : IsSymmetricMonoidalComplete D), HasDuals D → P j D hD) →
    ∀ (C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 3))
      (hC : IsSymmetricMonoidalComplete C), HasDuals C →
        HigherCat.IsWeakEquivalence (PBordFrWallGamma.evalCrossing (j + 2) C) ∧ P (j + 1) C hC)

include htwo hstep

/-- **Walls of positive dimension.** If `P` holds for a wall of dimension one and the step gives
evaluation at the crossing and `P` one dimension higher, both hold in every positive dimension of
the wall. -/
theorem evalCrossing_and_property_of_step (j : ℕ)
    (C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 2))
    (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C) :
    HigherCat.IsWeakEquivalence (PBordFrWallGamma.evalCrossing (j + 1) C) ∧ P j C hC := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j with
    | 0 => exact ⟨(cobordism_hypothesis_framed_domain_wall_dimension_two hC hd).2, htwo C hC hd⟩
    | j + 1 =>
      refine hstep j (fun m _ D hD hD' ↦ ((cobordism_hypothesis_framed_proved m D hD).2 hD').2)
        (fun m hm D hD hD' ↦ ?_) (fun D hD hD' ↦ (ih j (Nat.lt_succ_self j) D hD hD').2) C hC hd
      match m with
      | 0 => exact Line.isWeakEquivalence_evalCrossing hD hD'
      | m + 1 => exact (ih m (by omega) D hD hD').1

/-- **Every dimension from the step.** If `P` holds for a wall of dimension one and the step gives
evaluation at the crossing and `P` one dimension higher, the cobordism hypothesis with domain
walls holds in every dimension. -/
theorem cobordism_hypothesis_framed_domain_wall_of_step (n : ℕ)
    (C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1))
    (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C) :
    IsEssentiallyConstant (symmMonoidalFun (PBordFrWallGamma n (n + 1)) C) ∧
      HigherCat.IsWeakEquivalence (PBordFrWallGamma.evalCrossing n C) := by
  refine ⟨isEssentiallyConstant_symmMonoidalFun_pBordFrWallGamma n C hC, ?_⟩
  match n with
  | 0 => exact Line.isWeakEquivalence_evalCrossing hC hd
  | n + 1 => exact (evalCrossing_and_property_of_step P htwo hstep n C hC hd).1

end CobordismProgram.Wall
