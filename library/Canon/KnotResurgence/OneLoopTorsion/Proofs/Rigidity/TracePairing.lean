/-
The trace pairing with a vector fixed by a parabolic element.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.TraceForm
import Canon.Lemmas.Hyperbolic.CuspBound
import Canon.Lemmas.Hyperbolic.FibreLift
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.CuspSystem
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.Equivariant

/-!
# Pairing with the fixed vector of a parabolic

The vectors fixed by the adjoint action of a non-trivial translation are the multiples of the
nilpotent `(1, 0, 0)`, so orthogonality to one of them at a translation in some coordinate is the
vanishing of the last coordinate there.

## Main results

* `SpineCalculus.InfinitesimalRigidity.adVec_inv_apply_two_eq_zero`
-/

noncomputable section

open Matrix Hyperbolic Hyperbolic.UpperHalfSpace
open scoped MatrixGroups

namespace SpineCalculus.InfinitesimalRigidity

/-- A vector orthogonal to a non-zero fixed vector of an element that is a non-trivial translation
in the coordinate of `H` has vanishing last coordinate there. -/
theorem adVec_inv_apply_two_eq_zero {H : SL(2, ℂ)} {l : ℂ} (hl : l ≠ 0)
    {q : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (hq : pslIsometry q = moebius H * translation l * (moebius H)⁻¹) {v P : Fin 3 → ℂ}
    (hP : adjointAct q P = P) (hP0 : P ≠ 0) (htr : traceForm v P = 0) :
    adVec H⁻¹ v 2 = 0 := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective q
  have hinj : (A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
      ((H * translationMatrix l * H⁻¹ : SL(2, ℂ)) :
        Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) := by
    exact pslIsometry_injective_of_moebius (hq.trans (cuspTranslation_eq_moebius H l))
  rw [hinj] at hP
  simp only [adjointAct_coe, adVec_mul] at hP
  set P' := adVec H⁻¹ P
  have hP' : adVec (translationMatrix l) P' = P' := by
    conv_rhs => rw [show P' = adVec H⁻¹ (adVec H (adVec (translationMatrix l) P')) by rw [hP]]
    rw [← adVec_mul H⁻¹ H, inv_mul_cancel, adVec_one]
  have h0 := congrFun hP' 0
  have h1 := congrFun hP' 1
  simp [adVec, adjointMatrixHom, translationMatrix, dotProduct, Fin.sum_univ_three] at h0 h1
  have h2 : P' 2 = 0 := h1.resolve_left hl
  rw [h2] at h0
  have h1' : P' 1 = 0 := by
    have : l * P' 1 = 0 := by linear_combination (-1 / 2 : ℂ) * h0
    exact (mul_eq_zero.1 this).resolve_left hl
  have hne : P' 0 ≠ 0 := fun h => hP0 <| by
    have hz : P' = 0 := funext fun i => by fin_cases i <;> assumption
    calc P = adVec H P' := by rw [← adVec_mul H H⁻¹, mul_inv_cancel, adVec_one]
      _ = 0 := by rw [hz]; exact mulVec_zero _
  have htr' : traceForm (adVec H⁻¹ v) P' = 0 := by
    rw [← htr]
    exact traceForm_adjoint (H⁻¹ : SL(2, ℂ)) v P
  rw [traceForm_apply, h1', h2] at htr'
  simpa [hne] using htr'

end SpineCalculus.InfinitesimalRigidity

end
