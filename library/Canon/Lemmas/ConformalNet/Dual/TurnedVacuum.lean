/-
Turned vacuum sectors.
-/
import Canon.Lemmas.ConformalNet.Dual.Turned
import Canon.Lemmas.VonNeumann.TransposeBimodule.Basic

/-!
# Turned vacuum sectors

The bimodule of a sector turned upside down is the conjugate bimodule, so turning keeps vacuum
sectors.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

universe u

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

namespace Sector

variable {A B : Net} {D E F : BicolouredNet A B} (H : Sector D E) {j : H.space ≃ₗᵢ⋆[ℂ] H.space}
  (hj : ∀ v, j (j v) = v)

/-- **The bimodule of the turned sector is the conjugate bimodule.** -/
theorem turned_toBimodule : (H.turned hj).toBimodule = H.toBimodule.conjugate j hj := by
  simp only [toBimodule, Bimodule.conjugate, Sector.turned]
  congr 1
  refine StarAlgHom.ext fun x => congrArg MulOpposite.op (congrArg (transpose j) ?_)
  show H.upper _ _ (D.map BiInterval.standard.reverse.flip (D.map BiInterval.standard.flip x)) =
    H.upper _ BiInterval.isUpper_standard x
  rw [← D.map_comp]
  exact congrArg (H.upper _ BiInterval.isUpper_standard) (D.map_id _ x)

variable {H}

/-- Turning a vacuum sector gives a vacuum sector. -/
theorem IsVacuum.turned {V : Sector D D} (h : V.IsVacuum) {v : V.space ≃ₗᵢ⋆[ℂ] V.space}
    (hv : ∀ u, v (v u) = u) : (V.turned hv).IsVacuum := by
  obtain ⟨S, U, hUl, hUr⟩ := h
  have key (W : S.space ≃ₗᵢ[ℂ] V.space) (a : S.space →L[ℂ] S.space) (b : V.space →L[ℂ] V.space)
      (u : S.space) (h : W (star a (S.J u)) = star b (W (S.J u))) :
      v (W (S.J (transpose S.J a u))) = transpose v b (v (W (S.J u))) := by
    simp only [transpose_apply, S.J_J, hv]
    exact congrArg v h
  unfold IsVacuum
  rw [turned_toBimodule]
  refine ⟨S, (S.J.trans U).trans v, fun x u => ?_, fun x u => ?_⟩
  · show v (U (S.J (S.rep x u))) = transpose v _ (v (U (S.J u)))
    rw [← S.transpose_right x]
    have h := hUr (star x) (S.J u)
    rw [map_star, map_star] at h
    exact key U _ _ u h
  · show v (U (S.J ((S.right x).unop u))) = transpose v _ (v (U (S.J u)))
    rw [← S.transpose_rep x]
    have h := hUl (star x) (S.J u)
    rw [map_star, map_star] at h
    exact key U _ _ u h

end Sector

end ConformalNet
