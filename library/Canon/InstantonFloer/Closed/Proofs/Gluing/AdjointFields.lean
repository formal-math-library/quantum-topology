/-
Bounded solutions of a moving equation with fields of compact support as right hand sides.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.FrameOrders
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingScale
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingSectionTransfer
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.MovingCokernel
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.WeightedRegularity

/-!
# Strong solutions of moving equations

Along frames that rest early and late, with gaps around zero at both ends, a bounded solution of
the weak moving equation whose right hand side is a bounded smooth path of fields of compact
support is an exponentially small smooth path of fields which solves the equation in the norm.
Without right hand side it is a strong path.

## Main results

* `FarTopology.InstantonClosed.exists_strongFields_of_isWeakPath`: the fields.
* `FarTopology.InstantonClosed.isStrongPath_of_isWeakPath`: solutions of the homogeneous equation.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {F : ℝ → OrientedFrame o} (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
  {a : ℝ} (ha : 0 ≤ a) (hFl : ∀ t, t ≤ -a → F t = F (-a)) (hFr : ∀ t, a ≤ t → F t = F a)
  {K : ℝ → End ℝ (PairFields e)}
  {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  (hK : IsZeroOrderPath isConnection_trivial K B)
  {Bp Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)} {κ C μp μm : ℝ}
  (hκ : 0 < κ) (hKp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ C * Real.exp (-κ * t))
  (hKm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * Real.exp (κ * t))
  (hp : IsEndGap toCompletion (movingHessian e F a) Bp μp)
  (hm : IsEndGap toCompletion (movingHessian e F (-a)) Bm μm)

include hF ha hFl hFr hK hκ hKp hKm hp hm

/-- **Bounded solutions are exponentially small strong ones.** -/
theorem exists_strongFields_of_isWeakPath {g : ℝ → PairFields e}
    (hg : IsBddFieldPath (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial) g)
    {R : ℝ} (hgs : ∀ t, R ≤ |t| → g t = 0) {x : ℝ →ᵇ Completion (PairFields e)}
    (hw : IsWeakPath toCompletion (movingHessian e F) B
      (fun t => (g t : Completion (PairFields e))) x) :
    ∃ (r : ℝ) (p : ℝ → PairFields e), 0 < r ∧
      IsBddFieldPath (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial)
        (fun t => Real.exp (weightExponent (-r) r t) • p t) ∧
      (∀ t, (p t : Completion (PairFields e)) = x t) ∧ IsDecayingPath r x ∧
      ∀ t, HasDerivAt x ((g t + (frameHessian e (F t) (p t) - K t (p t)) : PairFields e) :
        Completion (PairFields e)) t := by
  set hT := solvableOperator_extendedHessianEnd (e := e) (isConnection_trivial (M := M))
  have hFc : ∀ t, F t = F (max (-a) (min a t)) := fun t => by
    rcases le_total t (-a) with h | h
    · rw [hFl t h, max_eq_left ((min_le_right _ _).trans h)]
    rcases le_total a t with h' | h'
    · rw [hFr t h', min_eq_left h', max_eq_right (by linarith)]
    · rw [min_eq_right h', max_eq_right h]
  obtain ⟨As, hAs, hAj, -⟩ := exists_orderPaths F hF hFc
  have heig := exists_eigenScale_movingHessian (e := e) F
  have hgw : ∀ r, IsBddFieldPath hT fun t => Real.exp (weightExponent (-r) r t) • g t :=
    fun r n j => by
    simp only [map_smul]
    exact isBddSmooth_exp_smul_of_support
      (fun t => ((contDiff_weightExponent (-r) r).differentiable (by simp) t).hasDerivAt)
      (isBddSmooth_deriv_weightExponent (-r) r) (hg n) (fun t ht => by rw [hgs t ht, map_zero]) j
  have hgb : (fun t => (g t : Completion (PairFields e))) ∈
      weightedBounded (weightExponent (-1) 1) := by
    obtain ⟨D, hD⟩ := (hgw 1 0 0).exists_bound
    simp only [SolvableOperator.embed_zero, Completion.coe_smul] at hD
    exact ⟨by simpa only [SolvableOperator.embed_zero] using (hg 0 0).continuous, D, hD⟩
  obtain ⟨r, hr, -, hxr⟩ := exists_decay_path
    (fun t ht => by rw [movingHessian, movingHessian, hFr t ht])
    (fun t ht => by rw [movingHessian, movingHessian, hFl t ht]) B.continuous hKp hKm hκ hp hm hw
    x.continuous x.norm_coe_le_norm one_pos hgb
  obtain ⟨p, hpb, hpx⟩ := exists_weightedFieldPath_of_isWeakPath hFl hFr hAs hAj heig hK
    (hgw r) hxr hw
  obtain ⟨-, ⟨C₀, hC₀⟩, C₁, hC₁⟩ := mem_weightedBounded_weightExponent_iff.1 hxr
  refine ⟨r, p, hr, hpb, hpx, ⟨max C₀ C₁, fun t => ?_⟩, fun t => ?_⟩
  · rcases le_total t 0 with ht | ht
    · rw [abs_of_nonpos ht, mul_neg, ← neg_mul, neg_neg]
      exact (hC₀ t ht).trans (le_trans (by rw [neg_neg])
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
    · rw [abs_of_nonneg ht]
      exact (hC₁ t ht).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  obtain ⟨q, -, hqd, -⟩ := hpb.exists_deriv hT (exists_jetNorm_le_extendedHessian _)
  have hE : ∀ s, HasDerivAt (fun s => Real.exp (-weightExponent (-r) r s))
      (-deriv (weightExponent (-r) r) s * Real.exp (-weightExponent (-r) r s)) s := fun s =>
    ((((contDiff_weightExponent (-r) r).differentiable (by simp) s).hasDerivAt).neg.exp).congr_deriv
      (mul_comm _ _)
  have hback : ∀ s, x s = Real.exp (-weightExponent (-r) r s) •
      ((Real.exp (weightExponent (-r) r s) • p s : PairFields e) : Completion (PairFields e)) :=
    fun s => by rw [Completion.coe_smul, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      one_smul, hpx]
  have hd := ((hE t).smul (show HasDerivAt
    (fun s => ((Real.exp (weightExponent (-r) r s) • p s : PairFields e) :
      Completion (PairFields e))) (q t : Completion (PairFields e)) t by
        simpa only [SolvableOperator.embed_zero] using hqd 0 t)).congr_of_eventuallyEq
    (.of_forall hback)
  refine hd.congr_deriv (Completion.denseRange_coe.eq_of_inner_left ℝ fun φ => ?_)
  have h := hw φ t
  simp only [movingHessian, LinearMap.neg_apply, LinearMap.comp_apply, toCompletion_apply,
    ← hpx, inner_neg_right, hK.apply_coe, Completion.inner_coe] at h
  have h' := hd.inner ℝ (hasDerivAt_const t (φ : Completion (PairFields e)))
  simp only [inner_zero_right, zero_add] at h'
  have hfun : (fun s => ⟪x s, (φ : Completion (PairFields e))⟫) = fun s => ⟪p s, φ⟫ := by
    funext s
    rw [← hpx, Completion.inner_coe]
  rw [hfun] at h'
  refine h'.unique (h.congr_deriv ?_)
  rw [Completion.inner_coe, inner_add_left, inner_sub_left, inner_frameHessian]
  ring

/-- **Solutions of the homogeneous equation are strong paths.** -/
theorem isStrongPath_of_isWeakPath {x : ℝ →ᵇ Completion (PairFields e)}
    (hw : IsWeakPath toCompletion (movingHessian e F) B 0 x) :
    IsStrongPath toCompletion (movingHessian e F) B x := by
  obtain ⟨r, p, hr, -, hpx, hdec, hd⟩ := exists_strongFields_of_isWeakPath hF ha hFl hFr hK hκ
    hKp hKm hp hm (g := 0) (fun n j => by simpa using isBddSmooth_const (0 : Completion _) j)
    (R := 0) (fun t _ => rfl) (x := x) (by simpa [Completion.coe_zero, Pi.zero_def] using hw)
  refine ⟨⟨r, hr, hdec⟩, p, hpx, fun t => (hd t).congr_deriv ?_⟩
  simp only [Pi.zero_apply, zero_add, movingHessian, LinearMap.neg_apply, LinearMap.comp_apply,
    toCompletion_apply, ← hpx, hK.apply_coe, Completion.coe_sub]
  abel

end FarTopology.InstantonClosed

end
