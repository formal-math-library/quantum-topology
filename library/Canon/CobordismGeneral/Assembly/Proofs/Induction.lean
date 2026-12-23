import Canon.CobordismGeneral.DimensionZero.Proofs.Point
import Canon.CobordismGeneral.DualPart.Proofs.Main
import Canon.CobordismLow.DimensionTwo.Proofs
import Canon.CobordismLow.GeneralFormOne.Proofs

/-!
# The induction on the dimension

The step to `j + 3` dimensions uses the framed cobordism hypothesis in every lower dimension, for
the halves of the hemispheres and their overlap, and the description of theories in the lower
dimensions at least two as pairs of a theory without critical points and a cap.  It is therefore a
strong induction carrying such a property `P` with the evaluation at the point in targets with
duals, dimensions one and two being known.  Other targets follow in each dimension through their
fully dualizable part, and the field theories then form an `∞`-groupoid by the equivalence for
all powers of the target.

## Main results

* `CobordismGeneral.Assembly.evalPoint_and_property_of_step`: targets with duals, in every
  dimension at least two.
* `CobordismGeneral.Assembly.cobordism_hypothesis_framed_of_step`: every target and dimension.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord CobordismLow

namespace CobordismGeneral.Assembly

-- The instance that the statement elaborates to; other imports would pick an equal one.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- **Both parts in one positive dimension** follow from evaluation at the point in the targets
with duals. -/
theorem cobordism_hypothesis_framed_at {n : ℕ} (hn : 1 ≤ n)
    (hduals : ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n, IsSymmetricMonoidalComplete C →
      HasDuals C → IsWeakEquivalence (PBordFrGamma.evalPoint n C))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (hC : IsSymmetricMonoidalComplete C) :
    (IsEssentiallyConstant (symmMonoidalFun (PBordFrGamma n n) C) ∧
      ∃ φ : (symmMonoidalFun (PBordFrGamma n n) C).core ⟶ (fullyDualizableCore C hC : SSet.{0}),
        φ ≫ (fullyDualizableCore C hC).ι = PBordFrGamma.evalPoint n C ∧ IsWeakEquivalence φ) ∧
    (HasDuals C →
      IsEssentiallyConstant (symmMonoidalFun (PBordFrGamma n n) C) ∧
        IsWeakEquivalence (PBordFrGamma.evalPoint n C)) :=
  have hpart := DualPart.exists_equivalence_fullyDualizableCore_of_hasDuals hn hduals
  have hconst := isEssentiallyConstant_symmMonoidalFun_pBordFrGamma n hpart C hC
  ⟨⟨hconst, hpart C hC⟩, fun hd ↦ ⟨hconst, hduals C hC hd⟩⟩

variable (P : ∀ (j : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 2)),
  IsSymmetricMonoidalComplete C → Prop)
  (htwo : ∀ (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (hC : IsSymmetricMonoidalComplete C),
    HasDuals C → P 0 C hC)
  (hstep : ∀ j,
    (∀ m, 1 ≤ m → m ≤ j + 2 → ∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{0} m,
      IsSymmetricMonoidalComplete D → HasDuals D →
        IsWeakEquivalence (PBordFrGamma.evalPoint m D)) →
    (∀ (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 2))
      (hD : IsSymmetricMonoidalComplete D), HasDuals D → P j D hD) →
    ∀ (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 3)) (hC : IsSymmetricMonoidalComplete C),
      HasDuals C → IsWeakEquivalence (PBordFrGamma.evalPoint (j + 3) C) ∧ P (j + 1) C hC)

include htwo hstep

/-- **Targets with duals, in every dimension at least two.** If `P` holds in dimension two and the
step gives evaluation and `P` one dimension higher from evaluation in all lower dimensions and `P`
in the one below, both hold in every dimension at least two. -/
theorem evalPoint_and_property_of_step (j : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 2))
    (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C) :
    IsWeakEquivalence (PBordFrGamma.evalPoint (j + 2) C) ∧ P j C hC := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j with
    | 0 => exact ⟨((cobordism_hypothesis_framed_dimension_two_proved C hC).2 hd).2, htwo C hC hd⟩
    | j + 1 =>
      refine hstep j (fun m hm hmj D hD hD' ↦ ?_)
        (fun D hD hD' ↦ (ih j (Nat.lt_succ_self j) D hD hD').2) C hC hd
      obtain rfl | ⟨i, rfl⟩ : m = 1 ∨ ∃ i, m = i + 2 := by
        rcases Nat.eq_or_lt_of_le hm with h | h
        exacts [Or.inl h.symm, Or.inr ⟨m - 2, by omega⟩]
      · exact ((cobordism_hypothesis_framed_general_form_one_proved D hD).2 hD').2
      · exact (ih i (by omega) D hD hD').1

/-- **Every target and dimension from the step.** If `P` holds in dimension two and the step gives
evaluation and `P` one dimension higher, both parts of the framed cobordism hypothesis hold in
every dimension. -/
theorem cobordism_hypothesis_framed_of_step (n : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (hC : IsSymmetricMonoidalComplete C) :
    (1 ≤ n →
      IsEssentiallyConstant (symmMonoidalFun (PBordFrGamma n n) C) ∧
        ∃ φ : (symmMonoidalFun (PBordFrGamma n n) C).core ⟶ (fullyDualizableCore C hC : SSet.{0}),
          φ ≫ (fullyDualizableCore C hC).ι = PBordFrGamma.evalPoint n C ∧
            IsWeakEquivalence φ) ∧
    (HasDuals C →
      IsEssentiallyConstant (symmMonoidalFun (PBordFrGamma n n) C) ∧
      IsWeakEquivalence (PBordFrGamma.evalPoint n C)) := by
  match n with
  | 0 =>
    refine ⟨fun h ↦ absurd h (by omega), fun _ ↦
      ⟨fun k ↦ ?_, DimensionZero.isWeakEquivalence_evalPoint C hC⟩⟩
    obtain rfl : k = zeroIndex 0 := funext fun i ↦ i.elim0
    rw [show toZero (zeroIndex 0) = 𝟙 _ from funext fun i ↦ i.elim0, op_id,
      CategoryTheory.Functor.map_id]
    exact isWeakEquivalence_id _
  | 1 =>
    have h := cobordism_hypothesis_framed_general_form_one_proved C hC
    exact ⟨fun _ ↦ h.1, h.2⟩
  | n + 2 =>
    have h := cobordism_hypothesis_framed_at (Nat.le_add_left 1 (n + 1))
      (fun D hD hD' ↦ (evalPoint_and_property_of_step P htwo hstep n D hD hD').1) C hC
    exact ⟨fun _ ↦ h.1, h.2⟩

end CobordismGeneral.Assembly
