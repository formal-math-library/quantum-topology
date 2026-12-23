/-
The p₁-structure of a framing.
-/
import Canon.Lemmas.Manifold.P1Structure
import Canon.Lemmas.Manifold.TangentFramingContinuous
import Canon.Manifold.Framing

/-!
# The p₁-structure of a framing

A framing of an oriented three-manifold trivialises the tangent bundle, so also its
complexification.

* `Manifold.P1Lift.ofFraming`.
-/

open scoped Manifold Topology
open Module

noncomputable section

namespace Manifold.P1Lift

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {o : Orientation I M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}

/-- The p₁-structure of a framing `F`: a tangent vector goes to its coordinates in the frame. -/
def ofFraming (hF : IsFraming o F) : P1Lift o 0 where
  toFun x := (LinearMap.pi fun i => Complex.ofRealCLM.toLinearMap ∘ₗ
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap) ∘ₗ
      (F x).symm.toLinearMap ∘ₗ LinearMap.snd ℝ (Fin 0 → ℝ) (TangentSpace I x)
  continuous_toFun := by
    have h := (IsTangentFraming.of_continuous hF.1).2
    exact continuous_pi fun i => Complex.continuous_ofReal.comp
      ((EuclideanSpace.proj i).continuous.comp (continuous_snd.comp (h.comp continuous_snd)))
  add_finrank := by simp
  det_sign x := by
    let c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) :=
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
    refine det_sign_of_basis (by simp) _ (c.map (F x)) one_ne_zero (iff_of_true one_pos ?_) ?_
    · rw [← hF.2 x, Basis.orientation_map, Basis.orientation_reindex]
      rfl
    · rw [Complex.ofReal_one, ← Matrix.det_one (n := Fin 3)]
      congr 1
      ext i j
      have hj : stabilizedFrame (k := 0) (x := x) (by simp) (⇑(c.map (F x))) j =
          ((0 : Fin 0 → ℝ), F x (EuclideanSpace.single j 1)) :=
        Prod.ext (funext fun i => i.elim0) (by
          simp [stabilizedFrame, Fin.append, Fin.addCases, c])
      rw [Matrix.of_apply, hj]
      rcases eq_or_ne i j with h | h <;> simp [Matrix.one_apply, h]

/-- The values of the p₁-structure of a framing. -/
theorem ofFraming_toFun (hF : IsFraming o F) (x : M) (u : (Fin 0 → ℝ) × TangentSpace I x)
    (i : Fin 3) : (ofFraming hF).toFun x u i = (((F x).symm u.2) i : ℂ) := rfl

end Manifold.P1Lift
