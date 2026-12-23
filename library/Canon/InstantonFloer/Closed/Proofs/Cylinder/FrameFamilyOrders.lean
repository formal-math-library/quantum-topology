/-
The orders of a family of paths of frames.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingScale

/-!
# Families of moving Hessians between the orders

For paths of frames smooth in a parameter of a normed space, the time and the point, constant
before and after a bounded interval, the moving Hessians form order families: between two orders
they are continuous in operator norm in parameter and time, uniformly in the time.  So near each
parameter bounded solutions gain orders with one constant.

## Main results

* `FarTopology.InstantonClosed.Cylinder.isOrderFamily_orderHessian`: the order families.
* `FarTopology.InstantonClosed.Cylinder.eventually_norm_orderHessian_sub_le`: uniformity in time.
* `FarTopology.InstantonClosed.Cylinder.exists_lift_movingHessian_bound`: the gain of orders with
  one constant.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (F : P → ℝ → OrientedFrame o)
  (hF : ∀ i j, ContMDiff (𝓘(ℝ, P × ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
    fun q : (P × ℝ) × M => e.transition (F q.1.1 q.1.2) q.2 i j)

include hF

/-- **The order families** of the moving Hessians. -/
theorem isOrderFamily_orderHessian (n : ℕ) :
    IsOrderFamily toCompletion (fun p => movingHessian e (F p)) (trivialScale e).inclusion n
      fun p t => -orderHessian e (F p t) n := by
  refine ⟨(continuous_orderHessian (fun z : P × ℝ => F z.1 z.2) hF n).neg, fun p t v φ => ?_⟩
  simp only [movingHessian, _root_.neg_apply, map_neg, LinearMap.neg_apply, LinearMap.comp_apply,
    inner_neg_left, inner_neg_right, inner_inclusion_orderHessian]

variable {a : ℝ} (hFp : ∀ p t, a ≤ t → F p t = F p a) (hFm : ∀ p t, t ≤ -a → F p t = F p (-a))

include hFp hFm

/-- **Uniformity in the time**: near a parameter the operators between two orders are near those
of that parameter at all times. -/
theorem eventually_norm_orderHessian_sub_le (n : ℕ) (p₀ : P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 p₀, ∀ t, ‖orderHessian e (F p t) n - orderHessian e (F p₀ t) n‖ ≤ ε := by
  have hc := continuous_orderHessian (fun z : P × ℝ => F z.1 z.2) hF n
  have hd : Continuous fun z : P × ℝ =>
      ‖orderHessian e (F z.1 z.2) n - orderHessian e (F p₀ z.2) n‖ :=
    (hc.sub (hc.comp ((continuous_const (y := p₀)).prodMk continuous_snd))).norm
  have h : ∀ᶠ p in 𝓝 p₀, ∀ t ∈ Icc (-|a|) |a|,
      ‖orderHessian e (F p t) n - orderHessian e (F p₀ t) n‖ ≤ ε := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ =>
      (hd.tendsto (p₀, t)).eventually (eventually_le_nhds ?_)
    simpa using hε
  filter_upwards [h] with p hp t
  rcases le_total a t with ht | ht
  · rw [hFp p t ht, hFp p₀ t ht]
    exact hp a ⟨neg_abs_le a, le_abs_self a⟩
  rcases le_total t (-a) with ht' | ht'
  · rw [hFm p t ht', hFm p₀ t ht']
    exact hp (-a) ⟨neg_le_neg (le_abs_self a), neg_le_abs a⟩
  · exact hp t ⟨(neg_le_neg (le_abs_self a)).trans ht', ht.trans (le_abs_self a)⟩

/-- **Gain of orders with one constant** near a parameter: a bounded solution in the order `p`
whose right hand side and term of order zero lie in the order `p + q` lies in that order, with a
bound that depends only on the sizes of the terms. -/
theorem exists_lift_movingHessian_bound (x₀ : P) (p q : ℕ) :
    ∃ W ∈ 𝓝 x₀, ∀ β : ℝ, ∃ C, ∀ x ∈ W,
      ∀ B B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      ‖B‖ ≤ β → ‖B'‖ ≤ β → (∀ t v, ((trivialScale e).inclusion ^ q) (B' t v) =
        B t (((trivialScale e).inclusion ^ q) v)) →
      ∀ f y : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (movingHessian e (F x)) 0
        (fun t =>
          ((trivialScale e).inclusion ^ p) (((trivialScale e).inclusion ^ q) (f t) - B t (y t)))
        (fun t => ((trivialScale e).inclusion ^ p) (y t)) →
      ∃ y' : ℝ →ᵇ Completion (PairFields e),
        (∀ t, ((trivialScale e).inclusion ^ q) (y' t) = y t) ∧ ‖y'‖ ≤ C * (‖f‖ + ‖y‖) := by
  have h := fun n => isOrderFamily_orderHessian F hF n
  exact exists_lift_moving_bound (a := a) (A := fun x => movingHessian e (F x))
    Completion.denseRange_coe
    (fun x => inner_movingHessian (F x)) (A₁ := fun x t => -orderHessian e (F x t) 0)
    (h 0).1 (fun x t v φ => by simpa using (h 0).2 x t v φ)
    (fun x t ht => by simp only [movingHessian, hFp x t ht])
    (fun x t ht => by simp only [movingHessian, hFm x t ht])
    (exists_eigenScale_movingHessian (F x₀)) (Or.inr ⟨⟨_, h (p - 1)⟩, _, h p⟩)
    (Or.inr ⟨⟨_, h (p + q - 1)⟩, _, h (p + q)⟩) ((trivialScale e).injective_inclusion_pow p)

end FarTopology.InstantonClosed.Cylinder
