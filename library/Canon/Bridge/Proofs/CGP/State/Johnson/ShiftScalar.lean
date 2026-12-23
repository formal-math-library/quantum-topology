import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.GradingShift
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DegreeShiftCalculus

/-!
# Shifts of a surface beside a grading sphere

Out of the empty surface a shift of a surface by one degree is the shift of everything by that
degree, which changes nothing, undone by the shift of the grading sphere beside it. So it acts
by a scalar.

## Main results

* `Canon.IsStatePairing.exists_vector_degreeShift_left`
-/

noncomputable section

namespace Canon

open DecoratedCobordism DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] {P : StatePairing r}

/-- The shift by one degree on all components of a surface beside a grading sphere multiplies
every state by one scalar. -/
theorem IsStatePairing.exists_vector_degreeShift_left (hP : IsStatePairing P) (hr : ¬ 4 ∣ r)
    {A : DecoratedSurface r} (n : ℤ) (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    ∃ q : ℂ, ∀ W : DecoratedCobordism (empty r) (A.disjointUnion (gradingSphere r n)),
      universalSpace.vector (P _) (W.degreeShift (Fin.append (fun _ ↦ a) 0)) =
        q • universalSpace.vector (P _) W := by
  obtain ⟨β, rfl⟩ := QuotientAddGroup.mk_surjective a
  refine ⟨(qPow r (-2 * (halfOrder r : ℂ) * n * β))⁻¹, fun W ↦ ?_⟩
  have h := hP.vector_degreeShift_gradingSphere_eq_smul hr A n β
    (W.degreeShift (Fin.append (fun _ ↦ QuotientAddGroup.mk β) 0))
  have e : (W.degreeShift (Fin.append (fun _ ↦ QuotientAddGroup.mk β) 0)).degreeShift
      (Fin.append 0 fun _ ↦ QuotientAddGroup.mk β) = W := by
    set b : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) := QuotientAddGroup.mk β
    refine (degreeShift_degreeShift W _ _).trans
      ((congrArg W.degreeShift (funext fun i ↦ ?_)).trans (degreeShift_const W b))
    show Fin.append (fun _ ↦ b) 0 i + Fin.append 0 (fun _ ↦ b) i = b
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · rw [Fin.append_left, Fin.append_left, Pi.zero_apply, add_zero]
    · rw [Fin.append_right, Fin.append_right, Pi.zero_apply, zero_add]
  rw [e] at h
  rw [h, smul_smul, inv_mul_cancel₀ (qPow_ne_zero r _), one_smul]

end Canon
