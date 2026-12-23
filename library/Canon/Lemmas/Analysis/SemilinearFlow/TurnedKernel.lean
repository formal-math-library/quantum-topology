/-
Variations of turned solutions and variations of flow lines.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.TurnedEquation
import Canon.Lemmas.Analysis.SemilinearFlow.VelocitySolution

/-!
# Variations of turned solutions

The circle acts on a semilinear equation.  Let `z` solve the equation with the term `⟪e, z⟫ J z`,
and let `θ` be the angles which turn it back into a solution of the first equation.  Then the
bounded solutions of the two linearised equations are the same up to motions along the circles.

## Main results

* `SemilinearFlow.IsCircleAction.exists_isLinearSolution_of_turned`: from turned solutions.
* `SemilinearFlow.IsCircleAction.existsUnique_turned`: back.
-/

open FarTopology.InstantonClosed.Cylinder (IsSolution)
open scoped BoundedContinuousFunction ContDiff RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H}
  {lam : ι → ℝ} {J : H →L[ℝ] H} {N : H → H} {U : Set H}
  (hJ : IsCircleAction b lam J) (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|)
  (hU : IsOpen U) (hN : ContDiffOn ℝ ∞ N U)
  (hNJ : ∀ θ, ∀ x ∈ U, rotate J θ x ∈ U ∧ N (rotate J θ x) = rotate J θ (N x))
  {e z : ℝ →ᵇ H} (hz : IsSolution b lam (fun t => -turnTerm J N (e t) (z t)) z)
  (hzU : ∀ t, z t ∈ U) {θ : ℝ → ℝ} (hθ : ∀ t, HasDerivAt θ ⟪e t, z t⟫ t)

include hJ hfin hU hN hNJ hzU hθ in
/-- The linearised turned equation after the rotations. -/
private theorem isSolution_turnDeriv_iff {u v : ℝ → H} (huv : ∀ t, v t = rotate J (θ t) (u t)) :
    IsSolution b lam (fun t => -turnDeriv J N (e t) (z t) (u t)) u ↔
      IsSolution b lam (fun t => -(fderiv ℝ N (rotate J (θ t) (z t)) (v t) +
        innerSL ℝ (rotate J (θ t) (e t)) (v t) • J (rotate J (θ t) (z t)))) v := by
  have hN' := hN.differentiableOn (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  refine ⟨fun hu => ?_, fun hv => ?_⟩
  · convert hJ.isSolution_rotate hfin hu hθ using 1
    · funext t
      rw [huv, fderiv_rotate hU hN' hNJ (hzU t), innerSL_apply_apply, hJ.inner_rotate,
        turnDeriv_apply]
      simp only [map_neg, map_add, map_smul, hJ.rotate_comm]
      module
    · exact funext huv
  · convert hJ.isSolution_rotate hfin hv (θ := fun t => -θ t) fun t => (hθ t).neg using 1
    · funext t
      rw [huv, fderiv_rotate hU hN' hNJ (hzU t), innerSL_apply_apply, hJ.inner_rotate,
        turnDeriv_apply]
      simp only [map_neg, map_add, map_smul, hJ.rotate_neg_rotate, hJ.rotate_comm]
      module
    · exact funext fun t => by rw [huv, hJ.rotate_neg_rotate]

/-- The functionals which make the directions of the circles stable are bounded. -/
private theorem norm_innerSL_le (J : H →L[ℝ] H) (y ε : ℝ →ᵇ H) (t : ℝ) :
    ‖innerSL ℝ (ε t)‖ ≤ ‖ε‖ + ‖J‖ * ‖y‖ ∧ ‖innerSL ℝ (J (y t))‖ ≤ ‖ε‖ + ‖J‖ * ‖y‖ := by
  rw [innerSL_apply_norm, innerSL_apply_norm]
  exact ⟨(ε.norm_coe_le_norm t).trans (le_add_of_nonneg_right (by positivity)),
    (J.le_opNorm_of_le (y.norm_coe_le_norm t)).trans (le_add_of_nonneg_left (norm_nonneg _))⟩

variable {a : ℝ} (ha : 0 < a) (hea : ∀ t, a ≤ ⟪e t, J (z t)⟫)

include hJ ha hea in
/-- The circles through the turned solution do not shrink. -/
private theorem exists_le_norm_apply_rotate :
    ∃ c > 0, ∀ t, c ≤ ‖J (rotate J (θ t) (z t))‖ := by
  have h1 (t : ℝ) : a ≤ ‖e‖ * ‖J (z t)‖ := (hea t).trans ((real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (e.norm_coe_le_norm t) (norm_nonneg _)))
  have h2 : 0 < ‖e‖ := (norm_nonneg e).lt_of_ne' fun h => by
    have h3 := h1 0
    rw [h, zero_mul] at h3
    exact ha.not_ge h3
  refine ⟨a / ‖e‖, by positivity, fun t => ?_⟩
  rw [← hJ.rotate_comm, hJ.norm_rotate, div_le_iff₀' h2]
  exact h1 t

include hJ hfin hU hN hNJ hz hzU ha hea hθ

/-- **Variations of turned solutions**, turned back, are variations of the flow line up to motions
along the circles. -/
theorem IsCircleAction.exists_isLinearSolution_of_turned {u : ℝ →ᵇ H}
    (hu : IsSolution b lam (fun t => -turnDeriv J N (e t) (z t) (u t)) u) :
    ∃ (w : ℝ →ᵇ H) (τ : ℝ → ℝ),
      IsLinearSolution b lam J N (fun t => rotate J (θ t) (z t)) (fun _ => 0) w ∧
        ∀ t, rotate J (θ t) (u t) = w t + τ t • J (rotate J (θ t) (z t)) := by
  have hθc : Continuous θ := continuous_iff_continuousAt.2 fun t => (hθ t).continuousAt
  obtain ⟨y, hy⟩ := hJ.exists_rotatePath hθc z
  obtain ⟨ε, hε⟩ := hJ.exists_rotatePath hθc e
  obtain ⟨v, hv⟩ := hJ.exists_rotatePath hθc u
  have hN' := hN.differentiableOn (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  obtain ⟨c, hc, hyc⟩ := exists_le_norm_apply_rotate hJ ha hea (θ := θ)
  have h1 := hJ.isSolution_unturn hfin hNJ hz hzU hθ
  have h2 := (isSolution_turnDeriv_iff hJ hfin hU hN hNJ hzU hθ hv).1 hu
  simp only [← hy, ← hε] at h1 h2 hyc ⊢
  have h3 (t : ℝ) : c ^ 2 ≤ innerSL ℝ (J (y t)) (J (y t)) := by
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
    exact pow_le_pow_left₀ hc.le (hyc t) 2
  obtain ⟨w, τ, hw, h4⟩ := hJ.exists_isSolution_add_smul hfin hU hN' hNJ y.continuous h1
    (fun t => hy t ▸ (hNJ _ _ (hzU t)).1) (κ := fun t => innerSL ℝ (ε t))
    (κ' := fun t => innerSL ℝ (J (y t))) (by fun_prop) (by fun_prop) (pow_pos hc 2)
    (fun t => J.le_opNorm_of_le (y.norm_coe_le_norm t)) (norm_innerSL_le J y ε) h3 (g := fun _ => 0)
    (by simpa using h2)
  refine ⟨w, -τ, h4, fun t => ?_⟩
  rw [← hv, hw, Pi.neg_apply, neg_smul, add_neg_cancel_right]

/-- **Variations of flow lines**, turned, come from exactly one variation of the turned solution, up
to motions along the circles. -/
theorem IsCircleAction.existsUnique_turned {w : ℝ →ᵇ H}
    (hw : IsLinearSolution b lam J N (fun t => rotate J (θ t) (z t)) (fun _ => 0) w) :
    ∃! u : ℝ →ᵇ H, IsSolution b lam (fun t => -turnDeriv J N (e t) (z t) (u t)) u ∧
      ∃ τ : ℝ → ℝ, ∀ t, rotate J (θ t) (u t) = w t + τ t • J (rotate J (θ t) (z t)) := by
  have hθc : Continuous θ := continuous_iff_continuousAt.2 fun t => (hθ t).continuousAt
  obtain ⟨y, hy⟩ := hJ.exists_rotatePath hθc z
  obtain ⟨ε, hε⟩ := hJ.exists_rotatePath hθc e
  have hN' := hN.differentiableOn (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  obtain ⟨c, hc, hyc⟩ := exists_le_norm_apply_rotate hJ ha hea (θ := θ)
  have h1 := hJ.isSolution_unturn hfin hNJ hz hzU hθ
  have hyU (t : ℝ) : y t ∈ U := hy t ▸ (hNJ _ _ (hzU t)).1
  have h2 (u v : ℝ →ᵇ H) (huv : ∀ t, v t = rotate J (θ t) (u t)) :=
    isSolution_turnDeriv_iff hJ hfin hU hN hNJ hzU hθ huv
  have hεy (t : ℝ) : a ≤ innerSL ℝ (ε t) (J (y t)) := by
    rw [innerSL_apply_apply, hε, hy, ← hJ.rotate_comm, hJ.inner_rotate]
    exact hea t
  simp only [← hy, ← hε] at h1 h2 hyc hw ⊢
  refine existsUnique_of_exists_of_unique ?_ fun u u' ⟨hu, τ, hτ⟩ ⟨hu', τ', hτ'⟩ => ?_
  · obtain ⟨v, τ, hv, h3⟩ := hJ.exists_isSolution_add_smul hfin hU hN' hNJ y.continuous h1 hyU
      (κ := fun t => innerSL ℝ (J (y t))) (κ' := fun t => innerSL ℝ (ε t)) (by fun_prop)
      (by fun_prop) ha (fun t => J.le_opNorm_of_le (y.norm_coe_le_norm t))
      (fun t => (norm_innerSL_le J y ε t).symm) hεy (g := fun _ => 0)
      (by simpa [IsLinearSolution, linearTerm] using hw)
    obtain ⟨u, hu⟩ := hJ.exists_rotatePath hθc.neg v
    have hu' (t : ℝ) : v t = rotate J (θ t) (u t) := by
      rw [hu, Pi.neg_apply, hJ.rotate_rotate_neg]
    exact ⟨u, (h2 u v hu').2 (by simpa using h3), τ, fun t => by rw [← hu', hv]⟩
  · obtain ⟨v, hv⟩ := hJ.exists_rotatePath hθc (u - u')
    have h3 : v = 0 := hJ.eq_zero_of_smul_of_le hfin hU hN hNJ h1 hyU hc hyc
      (κ := fun t => innerSL ℝ (ε t)) ha hεy (r := fun t => τ t - τ' t) ((h2 _ v hv).1 ?_)
      fun t => ?_
    · ext t
      have h4 := hv t
      rw [h3, BoundedContinuousFunction.coe_zero, Pi.zero_apply] at h4
      rw [← sub_eq_zero, ← norm_eq_zero, ← hJ.norm_rotate (θ t)]
      exact norm_eq_zero.2 h4.symm
    · convert hu.sub hu' using 1
      · funext t
        simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply, map_sub]
        abel
      · rfl
    · rw [hv, BoundedContinuousFunction.coe_sub, Pi.sub_apply, map_sub, hτ, hτ', sub_smul]
      abel

end SemilinearFlow
