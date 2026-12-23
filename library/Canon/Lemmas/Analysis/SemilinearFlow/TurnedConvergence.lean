/-
Solutions of equations which turn their solutions converge at both ends.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.Brake
import Canon.Lemmas.Analysis.SemilinearFlow.Reversal
import Canon.Lemmas.Analysis.SemilinearFlow.TurnedEquation

/-!
# Convergence at both ends

The circle acts on the flow lines of a semilinear equation, and the solutions are turned by the
angles of `SemilinearFlow.brake`.  A turned solution which is near a hyperbolic point `x` early and
near a hyperbolic point `x'` late converges to these points, not only to their circles.

## Main results

* `SemilinearFlow.exists_isBigO_of_near_brake`: the convergence.
* `SemilinearFlow.IsHyperbolicAt.not_isEigenvalueAt_turnDeriv_neg`: the early limit operator.
-/

open Asymptotics Filter Topology
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open FurtherProofs.InstantonKnot (IsDiagonal IsEigenvalueAt)
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H}
  {lam : ι → ℝ} {J : H →L[ℝ] H} {N : H → H} {x x' : H}

/-- The limit operator of the turned equation at a point. -/
theorem IsCircleAction.turnDeriv_self (hJ : IsCircleAction b lam J) :
    turnDeriv J N (J x) x = linearTerm J N x := by
  rw [turnDeriv, hJ.inner_self, zero_smul, zero_add, linearTerm]

/-- **The early limit operator** of the turned equation. -/
theorem IsHyperbolicAt.not_isEigenvalueAt_turnDeriv_neg (hJ : IsCircleAction b lam J)
    (h : IsHyperbolicAt b lam J N x) (hN : fderiv ℝ N x (J x) = J (N x)) (τ : ℝ) :
    ¬ IsEigenvalueAt b lam (turnDeriv J N (-J x) x) 0 τ := fun h1 => by
  have h2 : -turnDeriv J N (-J x) x = linearTerm J (-N) x := by
    ext w
    rw [← hJ.turnDeriv_self, _root_.neg_apply, turnDeriv_apply, turnDeriv_apply, fderiv_neg,
      _root_.neg_apply, inner_neg_left, inner_neg_left]
    module
  have h3 := isEigenvalueAt_reverse h1
  rw [neg_zero, h2] at h3
  exact (h.reverse hJ hN).2.2 _ h3

/-- The operators of the linearised equation along a path with limits. -/
theorem tendsto_turnDeriv_brake {U : Set H} (hU : IsOpen U) (hN : ContDiffOn ℝ ∞ N U) (T : ℝ)
    {z : ℝ → H} (hz : Continuous z) (hzU : ∀ t, z t ∈ U) (hx : x ∈ U) (hx' : x' ∈ U)
    (hzx : Tendsto z atBot (𝓝 x)) (hzx' : Tendsto z atTop (𝓝 x')) :
    Continuous (fun t => turnDeriv J N (brake J x x' T t) (z t)) ∧
      Tendsto (fun t => turnDeriv J N (brake J x x' T t) (z t)) atBot (𝓝 (turnDeriv J N (-J x) x)) ∧
      Tendsto (fun t => turnDeriv J N (brake J x x' T t) (z t)) atTop
        (𝓝 (turnDeriv J N (J x') x')) := by
  have h {e p : H} (hp : p ∈ U) := continuousAt_turnDeriv (J := J) hU hN (e := e) hp
  exact ⟨continuous_iff_continuousAt.2 fun t => (h (hzU t)).comp
    (f := fun t => (brake J x x' T t, z t)) (by fun_prop),
    (h hx).tendsto.comp (tendsto_brake_atBot.prodMk_nhds hzx),
    (h hx').tendsto.comp (tendsto_brake_atTop.prodMk_nhds hzx')⟩

/-- Slower exponential decay. -/
theorem isBigO_exp_of_le {δ δ' : ℝ} (h : δ ≤ δ') :
    (fun t => Real.exp (-δ' * t)) =O[atTop] fun t => Real.exp (-δ * t) := by
  refine .of_bound 1 ((eventually_ge_atTop 0).mono fun t ht => ?_)
  rw [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.exp_le_exp]
  nlinarith

/-- **Turned solutions converge** at both ends, exponentially. -/
theorem exists_isBigO_of_near_brake [CompleteSpace H]
    (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|) (hJ : IsCircleAction b lam J)
    {U : Set H} (hU : IsOpen U) (hN : ContDiffOn ℝ ∞ N U) (hx : x ∈ U) (hx' : x' ∈ U)
    (hxJ : fderiv ℝ N x (J x) = J (N x)) (h : IsHyperbolicAt b lam J N x)
    (h' : IsHyperbolicAt b lam J N x') :
    ∃ r > 0, ∃ δ > 0, ∀ {T : ℝ} {z : ℝ → H}, Continuous z → (∀ t, z t ∈ U) →
      IsSolution b lam (fun t => -turnTerm J N (brake J x x' T t) (z t)) z →
        (∀ᶠ t in atTop, ‖z t - x'‖ ≤ r) → (∀ᶠ t in atBot, ‖z t - x‖ ≤ r) →
          ((fun t => z t - x') =O[atTop] fun t => Real.exp (-δ * t)) ∧
            (fun t => z t - x) =O[atBot] fun t => Real.exp (δ * t) := by
  obtain ⟨r₁, hr₁, δ₁, hδ₁, h₁⟩ := exists_isBigO_of_near (J := J) hfin hU hN hx' h'.1
    (hJ.inner_self x') (by
      rw [hJ.turnDeriv_self]
      exact h'.2.2)
  have hr := h.reverse hJ hxJ
  obtain ⟨r₀, hr₀, δ₀, hδ₀, h₀⟩ := exists_isBigO_of_near (J := J) (lam := -lam) (N := -N)
    (by simpa using hfin) hU hN.neg hx hr.1 (hJ.inner_self x) (by
      rw [hJ.reverse.turnDeriv_self]
      exact hr.2.2)
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, min δ₀ δ₁, lt_min hδ₀ hδ₁,
    fun {T z} hz hzU hs hx' hx => ⟨?_, ?_⟩⟩
  · exact (h₁ (brake J x x' T).continuous hz hzU hs brake_eventually_atTop
      (hx'.mono fun t ht => ht.trans (min_le_right _ _))).trans
        (isBigO_exp_of_le (min_le_right _ _))
  · have h2 : IsSolution b (-lam) (fun t => -turnTerm J (-N) (brake J x' x T t) (z (-t)))
        fun t => z (-t) := by
      convert isSolution_reverse hs using 2 with t
      rw [turnTerm, turnTerm, brake_apply, brake_apply, neg_neg t, ← neg_sub, inner_neg_left,
        Pi.neg_apply]
      module
    have h3 := (h₀ (brake J x' x T).continuous (hz.comp continuous_neg) (fun t => hzU _) h2
      brake_eventually_atTop ((tendsto_neg_atTop_atBot.eventually hx).mono
        fun t ht => ht.trans (min_le_left _ _))).trans (isBigO_exp_of_le (min_le_left δ₀ δ₁))
    simpa [Function.comp_def] using h3.comp_tendsto tendsto_neg_atBot_atTop

omit [InnerProductSpace ℝ H] in
/-- The limits of a path which converges exponentially at both ends. -/
theorem tendsto_of_isBigO_exp {z : ℝ → H} {δ : ℝ} (hδ : 0 < δ)
    (h' : (fun t => z t - x') =O[atTop] fun t => Real.exp (-δ * t))
    (h : (fun t => z t - x) =O[atBot] fun t => Real.exp (δ * t)) :
    Tendsto z atBot (𝓝 x) ∧ Tendsto z atTop (𝓝 x') :=
  ⟨tendsto_sub_nhds_zero_iff.1 (h.trans_tendsto
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hδ))),
    tendsto_sub_nhds_zero_iff.1 (h'.trans_tendsto
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))))⟩

end SemilinearFlow
