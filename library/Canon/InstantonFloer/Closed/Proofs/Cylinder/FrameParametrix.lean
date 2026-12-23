/-
The gain of one order for the Hessians along a path of frames.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.FrameVariation
import Canon.InstantonFloer.Closed.Proofs.Cylinder.OrderParametrix
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.JetNorm
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FrameFields

/-!
# The parametrix along a path of frames

Along a smooth path of frames fixed outside a compact interval the extended Hessians of the
trivial connection control one order of jets uniformly in the time, so on the scale of the base
frame they have a continuous bounded left inverse up to the inclusion, gaining one order.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_jetNorm_succ_le_frameHessian_uniform`: the estimate
  uniform in the time.
* `FarTopology.InstantonClosed.Cylinder.exists_frameParametrix`: the left inverse.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  (F : ℝ → OrientedFrame o) (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j)
  {a : ℝ} (hFc : ∀ t, F t = F (max (-a) (min a t)))

include hF hFc in
/-- **The elliptic estimate uniform in the time.** -/
theorem exists_jetNorm_succ_le_frameHessian_uniform (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ∀ v : PairFields e, jetNorm e.toFun (m + 1) ⇑v ≤
      C * (jetNorm e.toFun m ⇑(frameHessian e (F t) v) + jetNorm e.toFun m ⇑v) := by
  have hloc : ∀ s, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 s, ∀ v : PairFields e,
      jetNorm e.toFun (m + 1) ⇑v ≤
        C * (jetNorm e.toFun m ⇑(frameHessian e (F t) v) + jetNorm e.toFun m ⇑v) := fun s => by
    obtain ⟨C, hC, hle⟩ := exists_jetNorm_succ_le_frameHessian e (F s) m
    refine ⟨2 * C, by positivity, ?_⟩
    filter_upwards [eventually_jetNorm_frameHessian_sub_le F hF m s
      (ε := 1 / (2 * (C + 1))) (by positivity)] with t ht v
    have h1 : jetNorm e.toFun m ⇑(frameHessian e (F s) v) ≤
        jetNorm e.toFun m ⇑(frameHessian e (F t) v) +
          1 / (2 * (C + 1)) * jetNorm e.toFun (m + 1) ⇑v := by
      refine le_trans ?_ (add_le_add le_rfl (ht v))
      refine (le_of_eq (congrArg _ ?_)).trans
        (jetNorm_sub_le e.isFrame m (frameHessian e (F t) v).contMDiff
          (frameHessian e (F t) v - frameHessian e (F s) v).contMDiff)
      rw [← FrameFields.coe_sub, sub_sub_cancel]
    have h2 : C * (1 / (2 * (C + 1)) * jetNorm e.toFun (m + 1) ⇑v) ≤
        1 / 2 * jetNorm e.toFun (m + 1) ⇑v := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (jetNorm_nonneg _ _)
      rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
      linarith
    nlinarith [hle v, mul_le_mul_of_nonneg_left h1 hC]
  choose C hC hCev using hloc
  obtain ⟨s, -, hs⟩ := (isCompact_Icc (a := -|a|) (b := |a|)).elim_nhds_subcover _
    fun s _ => hCev s
  refine ⟨∑ x ∈ s, C x, Finset.sum_nonneg fun x _ => hC x, fun t v => ?_⟩
  have hmem : max (-a) (min a t) ∈ Icc (-|a|) |a| :=
    ⟨(neg_le_neg (le_abs_self a)).trans (le_max_left _ _),
      max_le (neg_le_abs a) ((min_le_left _ _).trans (le_abs_self a))⟩
  obtain ⟨x, hx, hxt⟩ := mem_iUnion₂.1 (hs hmem)
  rw [hFc t]
  exact (hxt v).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun y _ => hC y) hx)
    (add_nonneg (jetNorm_nonneg _ _) (jetNorm_nonneg _ _)))

/-- The square of the Hessian of a frame plus one is surjective on the fields of another. -/
theorem exists_frameHessian_frameHessian_add_eq (f : OrientedFrame o) (w : PairFields e) :
    ∃ u, frameHessian e f (frameHessian e f u) + u = w := by
  obtain ⟨Y, hY, hD⟩ := exists_extendedHessianEnd_eq_systemApply (e := f)
    (isConnection_trivial (M := M))
  obtain ⟨u, hu⟩ := exists_apply_apply_add_eq
    (solvableOperator_extendedHessianEnd (e := f) isConnection_trivial)
    (fun x hx => exists_coe_eq_of_forall_mem_range inner_imaginarySymbol imaginarySymbol_clifford
      hY hD _ hx) ((frameFields e f).symm w)
  exact ⟨frameFields e f u, by
    simp only [frameHessian_apply, LinearIsometryEquiv.symm_apply_apply, ← map_add, hu,
      LinearIsometryEquiv.apply_symm_apply]⟩

include hF hFc in
/-- **The left inverse along a path of frames**, gaining one order, for the moving operator
`-(Hessian of F t)` read from each order to the one below. -/
theorem exists_frameParametrix
    {As : ℕ → ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hAs : ∀ k t u, As k t ((solvableOperator_extendedHessianEnd (e := e)
        isConnection_trivial).embed (k + 1) u) =
      (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed k
        (-frameHessian e (F t) u))
    (hAc : ∀ k, Continuous (As k)) :
    ∃ P U : ℕ → ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e),
      (∀ k, IsBddSmooth 0 (P k) ∧ IsBddSmooth 0 (U k)) ∧
      (∀ k t x, (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion
            (P (k + 1) t x) =
          P k t ((solvableOperator_extendedHessianEnd (e := e)
            isConnection_trivial).inclusion x) ∧
        (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion
            (U (k + 1) t x) =
          U k t ((solvableOperator_extendedHessianEnd (e := e)
            isConnection_trivial).inclusion x)) ∧
      ∀ k t x, P k t (As k t x) +
        U k t ((solvableOperator_extendedHessianEnd (e := e)
          isConnection_trivial).inclusion x) = x := by
  obtain ⟨Y, hY, hD⟩ := exists_extendedHessianEnd_eq_systemApply (e := e)
    (isConnection_trivial (M := M))
  set hT := solvableOperator_extendedHessianEnd (e := e) (isConnection_trivial (M := M))
  refine exists_orderParametrix hT (D := fun t => -frameHessian e (F t)) (fun t u v => ?_)
    (fun t w => ?_) (fun k => ?_) hAs hAc
  · simp only [LinearMap.neg_apply, inner_neg_left, inner_neg_right, inner_frameHessian]
  · obtain ⟨u, hu⟩ := exists_frameHessian_frameHessian_add_eq (F t) w
    exact ⟨u, by simpa using hu⟩
  · obtain ⟨C, hC, hle⟩ := exists_jetNorm_succ_le_frameHessian_uniform F hF hFc k
    obtain ⟨a, ha, hup⟩ := exists_norm_shiftEquiv_pow_le_jetNorm hY hD hT (k + 1)
    obtain ⟨b, hb, hdown⟩ := exists_jetNorm_le_norm_shiftEquiv_pow inner_imaginarySymbol
      imaginarySymbol_clifford hY hD hT k
    refine ⟨a * (C * b), fun t u => ?_⟩
    simp only [hT.norm_embed, LinearMap.neg_apply, map_neg, norm_neg]
    rw [mul_assoc, mul_assoc, mul_add b]
    refine (hup u).trans (mul_le_mul_of_nonneg_left ((hle t u).trans ?_) ha)
    exact mul_le_mul_of_nonneg_left (add_le_add (hdown _) (hdown u)) hC

end FarTopology.InstantonClosed.Cylinder

end
