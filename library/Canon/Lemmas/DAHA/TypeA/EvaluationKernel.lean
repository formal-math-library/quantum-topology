import Canon.Lemmas.DAHA.TypeA.EvaluationSymmetry
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Torus

/-!
# The kernel of the evaluation pairing

The anti-involution that exchanges `X_j` and `Y_j⁻¹` does not change the evaluation, so Cherednik's
pairing is symmetric and its kernel on one side is that on the other, for all parameters.

## Main results

* `DAHA.TypeA.evaluationKernel_eq_ker`
-/

namespace DAHA.TypeA

variable {K : Type*} [Field K]

/-- The evaluation pairing is symmetric. -/
theorem flip_evaluationPairing (n : ℕ) (r v : Kˣ) :
    (evaluationPairing n r v).flip = evaluationPairing n r v := by
  refine LinearMap.ext₂ fun f g => ?_
  rw [LinearMap.flip_apply, evaluationPairing_apply, evaluationPairing_apply,
    ← evaluation_reverseHom_all]
  congr 1
  rw [map_mul, MulOpposite.unop_mul, reverseHom_ofLaurent, reverseHom_yLaurent,
    invertVars_invertVars]

/-- **The kernel of the evaluation pairing is its kernel on one side.** -/
theorem evaluationKernel_eq_ker (n : ℕ) (r v : Kˣ) :
    evaluationKernel n r v = LinearMap.ker (symmetricPairing n r v) := by
  have h : (symmetricPairing n r v).flip = symmetricPairing n r v :=
    LinearMap.ext₂ fun f g => LinearMap.congr_fun₂ (flip_evaluationPairing n r v) f g
  rw [evaluationKernel, h, inf_idem]

end DAHA.TypeA
