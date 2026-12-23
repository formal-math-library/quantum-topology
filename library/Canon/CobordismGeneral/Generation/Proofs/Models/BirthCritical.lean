import Canon.CobordismGeneral.Generation.Proofs.Classes.Disjoint
import Canon.CobordismGeneral.Generation.Proofs.Models.BirthModel
import Canon.CobordismGeneral.Generation.Proofs.Models.FoldData
import Canon.CobordismGeneral.Generation.Proofs.Models.MarkedData
import Canon.CobordismGeneral.Generation.Proofs.Models.ProfileMap
import Canon.CobordismGeneral.Generation.Proofs.Steps.Reading

/-!
# The rows and second derivatives at the critical points of models of births

On the standard frame the Hessian at a critical point of a model of a birth is the second
derivative of the profile on the last vector of the framing plus twice the form, that is the
Hessian of a fold.  A fold has a Morse point of the upper index exactly where it is concave, and
there the rows read are the framing.

## Main results

* `CobordismGeneral.Generation.fderiv_fderiv_foldProfile`: the second derivative of the profile.
* `CobordismGeneral.Generation.IsFoldData.framingRows_of_neg`, `not_isMorse_of_nonneg`: the rows
  and the index.
-/

open Set Matrix Canon Canon.Bordism CobordismLow

noncomputable section

namespace CobordismGeneral.Generation

namespace IsFoldData

variable {n i : ℕ} {B : Fin (i + 1) → Coord n} {c : ℝ} {J : CriticalData n}

/-- **Where the fold is concave** the rows read are the framing. -/
theorem framingRows_of_neg (h : IsFoldData B c J) (hJ : J.IsRegular) (hc : c < 0) :
    J.framingRows (i + 1) = B := by
  obtain ⟨-, M, hM, hneg, -, -⟩ := (CriticalData.isMorse_iff hJ).1 (h.isMorse_of_neg hc)
  have hP : IsNegativeProjection J.hessianMatrix (i + 1)
      (LinearMap.toMatrix' (frameProjection B)) := by
    have horth : ∀ u w,
        J.hessian (frameProjection B u) (w - frameProjection B w) = 0 := fun u w ↦ by
      simp [h.hessian_apply, dotProduct_sub_frameProjection h.indep,
        frameProjection_idempotent h.indep u]
    refine (CriticalData.IsSplitting.isNegativeProjection hJ
      ⟨frameProjection_idempotent h.indep, dotProduct_frameProjection B,
        finrank_range_frameProjection h.indep,
        fun u w ↦ ⟨horth u w, h.symm _ _ ▸ horth u w⟩, fun u hu ↦ ?_⟩ fun u hu ↦ ?_).1
    · by_contra hge
      rw [h.hessian_self_of_fixed (frameProjection_idempotent h.indep u), not_lt] at hge
      have hs : 0 ≤ ∑ a : Fin i, (B a.castSucc ⬝ᵥ frameProjection B u) ^ 2 :=
        Finset.sum_nonneg fun a _ ↦ sq_nonneg _
      have hq := mul_nonpos_of_nonpos_of_nonneg hc.le
        (sq_nonneg (B (Fin.last i) ⬝ᵥ frameProjection B u))
      refine hu (eq_zero_of_fixed (frameProjection_idempotent h.indep u) ?_ fun a ↦ ?_)
      · simpa [hc.ne] using le_antisymm hq (by linarith)
      · exact pow_eq_zero_iff two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg
          fun b _ ↦ sq_nonneg _).1 (le_antisymm (by linarith) hs) a (Finset.mem_univ a))
    · have hrows : ∀ a, B a ⬝ᵥ u = 0 := fun a ↦
        congrFun ((frameProjection_eq_zero_iff h.indep).1 hu) a
      rw [h.hessian_self_of_init fun a ↦ hrows _, hrows, hu, sub_zero]
      have : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun a _ ↦ mul_self_nonneg _
      linarith
  funext a
  rw [CriticalData.framingRows_eq h.succ_le, CriticalData.framingProjection_eq hM (Or.inl hneg),
    ← hM.eq_of_isNegativeOn hP hneg, LinearMap.toMatrix'_mulVec]
  exact (congrArg _ (h.label_eq a _)).trans (frameProjection_framing h.indep a)

/-- **Where the fold is not concave** the point is not of the upper index. -/
theorem not_isMorse_of_nonneg (h : IsFoldData B c J) (hJ : J.IsRegular) (hc : 0 ≤ c) :
    ¬ J.IsMorse (i + 1) := fun hM ↦ by
  rcases hc.eq_or_lt with e | hlt
  · exact h.not_isBeforeBirths e.symm (hM.isBeforeBirths le_rfl)
  · exact Nat.succ_ne_self i (hM.eq_index hJ (h.isMorse_of_pos hlt))

end IsFoldData

variable {j : ℕ} {P : Type} [TopologicalSpace P] {μ : ℝ × P → ℝ}

/-- The standard frame gives the identity of the coordinates. -/
theorem frameMap_standardFrame {d : ℕ} {P : Type} [TopologicalSpace P]
    (q : Coord (d + 1) × P) (v : Coord (d + 1)) :
    frameMap (standardFrame d P q) v = v := by
  rw [frameMap_apply]
  funext i
  simp [standardFrame, Pi.single_apply, Finset.sum_apply]

/-- The second derivative of the profile of a fold. -/
theorem fderiv_fderiv_foldProfile (hμ : IsSmoothAlongFibres μ univ) (p : P)
    (w x y : Fin (j + 1) → ℝ) :
    fderiv ℝ (fderiv ℝ fun z ↦ foldProfile j μ (z, p)) w x y =
      deriv (deriv fun t ↦ μ (t, p)) (w (Fin.last j)) * (x (Fin.last j) * y (Fin.last j)) := by
  let g : ℝ → ℝ := fun t ↦ μ (t, p)
  have hg : ContDiff ℝ 2 g :=
    contDiff_iff_contDiffAt.2 fun z ↦ (hμ.1 (z, p) trivial).of_le (WithTop.coe_le_coe.2 le_top)
  let π : (Fin (j + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (Fin.last j)
  have h₁ : ∀ v, HasFDerivAt (fun z ↦ foldProfile j μ (z, p))
      (deriv g (π v) • π) v := fun v ↦
    ((hg.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt v π.hasFDerivAt).congr_fderiv rfl
  have h₂ : HasFDerivAt (fun v ↦ deriv g (π v) • π) ((deriv (deriv g) (π w) • π).smulRight π) w :=
    (((hg.differentiable_deriv_two _).hasDerivAt.comp_hasFDerivAt w π.hasFDerivAt).smul_const π)
  rw [funext fun v ↦ (h₁ v).fderiv, h₂.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, _root_.smul_apply, smul_eq_mul]
  exact mul_assoc _ _ _

end CobordismGeneral.Generation
