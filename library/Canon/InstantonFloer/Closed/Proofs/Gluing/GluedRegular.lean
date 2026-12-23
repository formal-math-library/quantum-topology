/-
Weighted corrections of spliced paths are decaying sections.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.FrameParametrix
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingOrder
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingScale
import Canon.InstantonFloer.Closed.Proofs.Cylinder.SmoothKernel
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.WeightedRegularity

/-!
# Regularity of glued solutions

In an order of the scale of a frame `e` let a bounded path solve the equation of the moving Hessian
with a smooth term and a linear term in its difference from a path `P` with data in every order,
and let that difference be bounded after a weight growing linearly at both ends.  Then the
difference is a decaying section, bounded smooth in every order after the weight.

## Main results

* `FarTopology.InstantonClosed.inner_inclusion_pow_frameOrder`: the moving operators of the orders
  are the moving Hessian.
* `FarTopology.InstantonClosed.exists_lift_order_succ`: the gain of one order.
* `FarTopology.InstantonClosed.exists_mem_sections_of_weight`: sections from weighted lifts.
* `FarTopology.InstantonClosed.exists_mem_sections_gluedRegular`: the decaying section.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction
open FarTopology.InstantonClosed.Cylinder

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- **The moving operators of the orders are the moving Hessian**: an operator which is minus the
Hessian of the frame from the order `k + 1` to the order `k` is the moving Hessian after the
inclusions in the order zero. -/
theorem inner_inclusion_pow_frameOrder (F : ℝ → OrientedFrame o) {k : ℕ} {t : ℝ}
    {L : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hL : ∀ u, L ((solvableOperator_extendedHessianEnd (e := e)
        isConnection_trivial).embed (k + 1) u) =
      (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed k
        (-frameHessian e (F t) u))
    (x : Completion (PairFields e)) (φ : PairFields e) :
    ⟪((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ k) (L x),
        toCompletion φ⟫ =
      ⟪((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ (k + 1)) x,
        movingHessian e F t φ⟫ := by
  set hT := solvableOperator_extendedHessianEnd (e := e) isConnection_trivial
  induction x using (hT.denseRange_embed (k + 1)).induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih u =>
    rw [hL, inclusion_pow_embed_self, inclusion_pow_embed_self, ← toCompletion_apply u,
      ← inner_movingHessian]
    simp [movingHessian, Completion.coe_neg]

/-- **The gain of one order along a path of frames constant outside an interval.** -/
theorem exists_lift_order_succ {a : ℝ} (F : ℝ → OrientedFrame o)
    (hFc : ∀ t, F t = F (max (-a) (min a t)))
    {As : ℕ → ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hAs : ∀ k t u, As k t ((solvableOperator_extendedHessianEnd (e := e)
        isConnection_trivial).embed (k + 1) u) =
      (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed k
        (-frameHessian e (F t) u))
    (hAsc : ∀ k, Continuous (As k)) (k : ℕ)
    {B B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB : ∀ t x, (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion
        (B' t x) =
      B t ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion x))
    {y f : ℝ →ᵇ Completion (PairFields e)}
    (hy : IsWeakPath toCompletion (movingHessian e F) 0
      (fun t => ((solvableOperator_extendedHessianEnd (e := e)
          isConnection_trivial).inclusion ^ k)
        ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion (f t) -
          B t (y t)))
      fun t => ((solvableOperator_extendedHessianEnd (e := e)
        isConnection_trivial).inclusion ^ k) (y t)) :
    ∃ y' : ℝ →ᵇ Completion (PairFields e), ∀ t,
      (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion (y' t) =
        y t := by
  have hord : ∀ n, IsOrderPath toCompletion (movingHessian e F)
      (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion n (As n) :=
    fun n => ⟨hAsc n, fun t x φ => inner_inclusion_pow_frameOrder F (hAs n t) x φ⟩
  have hr : ∀ t, |a| ≤ t → F t = F |a| := fun t ht => by
    rw [hFc t, hFc |a|, min_eq_left ((le_abs_self a).trans ht), min_eq_left (le_abs_self a)]
  have hl : ∀ t, t ≤ -|a| → F t = F (-|a|) := fun t ht => by
    rw [hFc t, hFc (-|a|), max_eq_left (show min a t ≤ -a by
      linarith [min_le_right a t, neg_abs_le a, le_abs_self a]), max_eq_left (show min a (-|a|) ≤ -a
        by linarith [min_le_right a (-|a|), le_abs_self a])]
  obtain ⟨y', hy'⟩ := exists_lift_movingHessian F hr hl (hord 0) (p := k) (q := 1)
    (Nat.eq_zero_or_pos k |>.imp_right fun _ => ⟨⟨_, hord (k - 1)⟩, _, hord k⟩)
    (.inr ⟨⟨_, hord (k + 1 - 1)⟩, _, hord (k + 1)⟩) (B := B) (B' := B')
    (by simpa only [pow_one] using hB) (f := f) (y := y) (by simpa only [pow_one] using hy)
  exact ⟨y', by simpa only [pow_one] using hy'⟩

variable [ConnectedSpace M]

/-- **Sections from weighted lifts**: a path which has in every order a lift bounded smooth after a
weight growing linearly at both ends is a decaying section, with those lifts. -/
theorem exists_mem_sections_of_weight {x : ℝ → Completion (PairFields e)}
    {v : ℕ → ℝ → Completion (PairFields e)}
    (hv : ∀ n t, ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ n)
      (v n t) = x t)
    {φ d : ℝ → ℝ} (hφ : ∀ t, HasDerivAt φ (d t) t) (hd : ∀ j, IsBddSmooth j d) {δ c : ℝ}
    (hδ : 0 < δ) (hφδ : ∀ t, δ * |t| - c ≤ φ t)
    (hW : ∀ n j, IsBddSmooth j fun t => Real.exp (φ t) • v n t) :
    ∃ q : ℝ → PairFields e,
      (∀ n t, (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n (q t) =
        v n t) ∧ (fun t => toPair (q t)) ∈ sections e := by
  have hφs : ContDiff ℝ ∞ φ := contDiff_infty_iff_deriv.2 ⟨fun t => (hφ t).differentiableAt, by
    rw [show deriv φ = d from funext fun t => (hφ t).deriv]
    exact contDiff_of_forall_isBddSmooth hd⟩
  have hsm : ∀ n, ContDiff ℝ ∞ (v n) := fun n => by
    rw [show v n = fun t => Real.exp (-φ t) • Real.exp (φ t) • v n t from
      funext fun t => by simp [smul_smul, ← Real.exp_add]]
    exact hφs.neg.exp.smul (contDiff_of_forall_isBddSmooth (hW n))
  obtain ⟨q, hq, hqs⟩ := exists_mem_sections_of_lifts _
    (fun m => exists_jetNorm_le_extendedHessian isConnection_trivial m) hv hsm hδ fun n j => by
      obtain ⟨C, hC⟩ := exists_norm_iteratedDeriv_le_exp hφ hd (hW n) j
      refine ⟨|C| * Real.exp c, fun t => ?_⟩
      rw [mul_assoc, ← Real.exp_add]
      exact (hC t).trans (mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 (by linarith [hφδ t]))
        (Real.exp_pos _).le (abs_nonneg C))
  exact ⟨q, fun n t => (solvableOperator_extendedHessianEnd (e := e)
    isConnection_trivial).injective_inclusion_pow n (by rw [inclusion_pow_embed_self, hq, hv]),
    hqs⟩

variable
  (F : ℝ → OrientedFrame o) (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j)
  {a₀ : ℝ} (hFc : ∀ t, F t = F (max (-a₀) (min a₀ t))) {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
  {As E : ℕ → ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
  {g P a : ℕ → ℝ → Completion (PairFields e)}
  {G : ℕ → ℝ × Completion (PairFields e) → Completion (PairFields e)}
  {φ d : ℝ → ℝ} {δ c : ℝ} {u₀ : ℝ →ᵇ Completion (PairFields e)}
  (hAs : ∀ k t u, As k t ((solvableOperator_extendedHessianEnd (e := e)
      isConnection_trivial).embed (k + 1) u) =
    (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed k
      (-frameHessian e (F t) u))
  (hAsb : ∀ k j, IsBddSmooth j (As k))
  (hg : ∀ k, k₀ ≤ k → ∀ j, IsBddSmooth j (g k))
  (hgR : ∀ k, k₀ ≤ k → ∀ t, (solvableOperator_extendedHessianEnd (e := e)
    isConnection_trivial).inclusion (g (k + 1) t) = g k t)
  (hG : ∀ k, k₀ ≤ k → ContDiff ℝ ∞ (G k))
  (hGb : ∀ k, k₀ ≤ k → ∀ (l : ℕ) (r : ℝ), ∃ C, ∀ z : ℝ × Completion (PairFields e), ‖z.2‖ ≤ r →
    ‖iteratedFDeriv ℝ l (G k) z‖ ≤ C)
  (hGR : ∀ k, k₀ ≤ k → ∀ t x, (solvableOperator_extendedHessianEnd (e := e)
      isConnection_trivial).inclusion (G (k + 1) (t, x)) =
    G k (t, (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion x))
  (hE : ∀ k, k₀ ≤ k → ∀ j, IsBddSmooth j (E k))
  (hER : ∀ k, k₀ ≤ k → ∀ t x, (solvableOperator_extendedHessianEnd (e := e)
      isConnection_trivial).inclusion (E (k + 1) t x) =
    E k t ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion x))
  (hP : ∀ k, k₀ ≤ k → ∀ j, IsBddSmooth j (P k))
  (hPR : ∀ k, k₀ ≤ k → ∀ t, (solvableOperator_extendedHessianEnd (e := e)
    isConnection_trivial).inclusion (P (k + 1) t) = P k t)
  (hPd : ∀ k, k₀ ≤ k → ∀ t,
    HasDerivAt (P k) (g k t - G k (t, P k t) - As k t (P (k + 1) t) - a k t) t)
  (hφ : ∀ t, HasDerivAt φ (d t) t) (hd : ∀ j, IsBddSmooth j d)
  (ha : ∀ k, k₀ ≤ k → ∀ j, IsBddSmooth j fun t => Real.exp (φ t) • a k t)
  (hδ : 0 < δ) (hφδ : ∀ t, δ * |t| - c ≤ φ t)

include hF hFc hk₀ hAs hAsb hg hgR hG hGb hGR hE hER hP hPR hPd hφ hd ha hδ hφδ in
/-- **Regularity of a glued solution.**  A bounded solution `u` of
`v' + A v + G(t, v) + E (v - P) = g` in the order `k₀ + 1`, whose difference from `P` is bounded
there after the weight, is `P` plus a decaying section which is bounded smooth in every order
after the weight. -/
theorem exists_mem_sections_gluedRegular
    (hu : IsWeakPath toCompletion (movingOrderHessian e F (k₀ + 1)) 0
      (fun t => g (k₀ + 1) t - G (k₀ + 1) (t, u₀ t) - E (k₀ + 1) t (u₀ t - P (k₀ + 1) t)) u₀)
    (hw : ∃ C, ∀ t, Real.exp (φ t) * ‖u₀ t - P (k₀ + 1) t‖ ≤ C) :
    ∃ p : ℝ → PairFields e,
      (∀ t, (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed (k₀ + 1)
        (p t) = u₀ t - P (k₀ + 1) t) ∧
      (fun t => toPair (p t)) ∈ sections e ∧
      ∀ k j, IsBddSmooth j fun t => Real.exp (φ t) •
        (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed k (p t) := by
  set hT := solvableOperator_extendedHessianEnd (e := e) isConnection_trivial
  set R := hT.inclusion
  have hsucc : ∀ m x, (R ^ m) (R x) = (R ^ (m + 1)) x := fun m x => by
    rw [pow_succ, mul_apply_eq_comp]
  obtain ⟨T, U, hTU, hTR, hTU'⟩ := exists_frameParametrix F hF hFc hAs
    fun k => (hAsb k 0).continuous
  -- the equation in the order zero
  have hu' : IsWeakPath toCompletion (movingHessian e F) 0
      (fun t => (R ^ k₀) (g k₀ t - G k₀ (t, R (u₀ t)) - E k₀ t (R (u₀ t) - P k₀ t)))
      fun t => (R ^ (k₀ + 1)) (u₀ t) := by
    have h := (isWeakPath_orderOperator_iff (n := k₀ + 1) hT (D := fun t => -(frameHessian e (F t)))
      (B := 0) (B' := 0) fun t x => map_zero _).1 hu
    intro ψ t
    refine (h ψ t).congr_deriv ?_
    simp only [← hsucc, map_sub, hgR k₀ le_rfl, hGR k₀ le_rfl, hER k₀ le_rfl, hPR k₀ le_rfl,
      movingHessian, LinearMap.comp_neg, R]
  -- the orders
  have hsol := exists_weighted_smooth_lift (R := R)
    (show DenseRange (toCompletion (S := PairFields e)) from Completion.denseRange_coe)
    (show Function.Injective R by simpa using hT.injective_inclusion_pow 1) hk₀
    (A := movingHessian e F) (fun k _ t x ψ =>
      inner_inclusion_pow_frameOrder F (hAs k t) x ψ) (fun k _ => hAsb k)
    (fun k _ => hTU k) (fun k _ => hTR k) (fun k _ => hTU' k)
    (fun k _ _ _ hB _ _ hy =>
      exists_lift_order_succ F hFc hAs (fun n => (hAsb n 0).continuous) k hB hy)
    hg hgR hG hGb hGR hE hER hP
    hPR hPd hφ hd ha hu' hw
  choose u p hu₁ hp₁ hus hW using hsol
  have hv : ∀ n t, (R ^ n) (u n t - p n t) = (R ^ (k₀ + 1)) (u₀ t - P (k₀ + 1) t) := fun n t => by
    simp only [map_sub, hu₁, hp₁]
  obtain ⟨q, he, hqs⟩ :=
    exists_mem_sections_of_weight (v := fun n t => u n t - p n t) hv hφ hd hδ hφδ hW
  exact ⟨q, fun t => (he _ t).trans (hT.injective_inclusion_pow (k₀ + 1) (hv (k₀ + 1) t)), hqs,
    fun k j => by simpa only [he] using hW k j⟩

end FarTopology.InstantonClosed

end
