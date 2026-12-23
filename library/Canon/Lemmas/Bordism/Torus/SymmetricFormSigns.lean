/-
Signs of nondegenerate symmetric forms.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.QuadraticForm.Real

/-!
# Nondegenerate symmetric forms in Euclidean space

Sylvester's law of inertia in the form used at a nondegenerate critical point.
-/

open Function

noncomputable section

namespace HigherBord

/-- Half of a nondegenerate symmetric bilinear form on Euclidean space is a sum of signed squares
in suitable linear coordinates. -/
theorem exists_equiv_apply_eq_sum {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (hs : ∀ a b, H a b = H b a) (hi : Injective H) :
    ∃ (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (w : Fin n → ℝ),
      (∀ i, w i = 1 ∨ w i = -1) ∧ ∀ u, (1 / 2) * H (A u) (A u) = ∑ i, w i * u i ^ 2 := by
  let B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin n)) :=
    LinearMap.mk₂ ℝ (fun a b => (1 / 2) * H a b) (fun a a' b => by simp; ring)
      (fun c a b => by simp; ring) (fun a b b' => by simp; ring) (fun c a b => by simp; ring)
  have hBs : ∀ a b, B a b = B b a := fun a b => by simp [B, hs a b]
  have hB : (QuadraticMap.associated (R := ℝ) B.toQuadraticMap).SeparatingLeft := by
    rw [QuadraticMap.associated_left_inverse ℝ hBs]
    intro a ha
    apply hi
    ext b
    have h : (1 / 2 : ℝ) * H a b = 0 := ha b
    simpa using h
  obtain ⟨w, hw, ⟨e⟩⟩ :=
    QuadraticForm.equivalent_one_neg_one_weighted_sum_squared B.toQuadraticMap hB
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  let A₀ : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    e.toLinearEquiv ≪≫ₗ LinearEquiv.funCongrLeft ℝ ℝ (finCongr hn.symm) ≪≫ₗ
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  refine ⟨A₀.symm.toContinuousLinearEquiv, fun i => w (finCongr hn.symm i),
    fun i => (hw _).symm, fun u => ?_⟩
  obtain ⟨v, rfl⟩ := A₀.surjective u
  have h : QuadraticMap.weightedSumSquares ℝ w (e v) = B.toQuadraticMap v := e.map_app v
  rw [LinearEquiv.coe_toContinuousLinearEquiv', A₀.symm_apply_apply]
  refine (show (1 / 2) * H v v = B.toQuadraticMap v from rfl).trans (h.symm.trans ?_)
  rw [QuadraticMap.weightedSumSquares_apply]
  refine (Fintype.sum_equiv (finCongr hn.symm) _ _ fun i => ?_).symm
  simp [A₀, pow_two]

end HigherBord
