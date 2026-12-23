/-
Semilinear equations with a term which turns the solutions.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.SmallTerms
import Canon.Lemmas.Analysis.SemilinearFlow.Rotation
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Equations which turn their solutions

The circle acts on a semilinear equation `y' + D y + N y = 0`, so its rest points are degenerate.
The equation `z' + D z + N z + ⟪e(t), z⟫ J z = 0` has the same solutions up to rotations by angles
which depend on the time.  If `e(t)` is constant late, solutions which stay near a hyperbolic point
converge to it exponentially.

## Main definitions

* `SemilinearFlow.turnTerm J N e z`: the term `N z + ⟪e, z⟫ J z`.
* `SemilinearFlow.turnDeriv J N e z`: its derivative in `z`.

## Main results

* `SemilinearFlow.IsCircleAction.isSolution_turn`: flow lines as solutions of the new equation.
* `SemilinearFlow.IsCircleAction.isSolution_unturn`: solutions as flow lines.
* `SemilinearFlow.exists_isBigO_of_near`: convergence.
-/

open Asymptotics Filter Topology
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open FurtherProofs.InstantonKnot
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H}
  {lam : ι → ℝ} (J : H →L[ℝ] H) (N : H → H)

/-- The term of an equation which turns its solutions. -/
def turnTerm (e z : H) : H :=
  N z + ⟪e, z⟫ • J z

/-- The derivative of the term in the solution. -/
def turnDeriv (e z : H) : H →L[ℝ] H :=
  fderiv ℝ N z + (⟪e, z⟫ • J + (innerSL ℝ e).smulRight (J z))

variable {J N}

theorem hasFDerivAt_turnTerm (e : H) {z : H} (hN : DifferentiableAt ℝ N z) :
    HasFDerivAt (turnTerm J N e) (turnDeriv J N e z) z :=
  hN.hasFDerivAt.add ((innerSL ℝ e).hasFDerivAt.smul J.hasFDerivAt)

theorem turnDeriv_apply (e z u : H) :
    turnDeriv J N e z u = fderiv ℝ N z u + (⟪e, z⟫ • J u + ⟪e, u⟫ • J z) := rfl

/-- The derivative depends continuously on the path. -/
theorem continuousAt_turnDeriv {U : Set H} (hU : IsOpen U) (hN : ContDiffOn ℝ ∞ N U) {e z : H}
    (hz : z ∈ U) : ContinuousAt (fun p : H × H => turnDeriv J N p.1 p.2) (e, z) := by
  have h1 : ContinuousAt (fun p : H × H => fderiv ℝ N p.2) (e, z) :=
    ((hN.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt (hU.mem_nhds hz)).comp
      (f := fun p : H × H => p.2) continuousAt_snd
  have h2 : Continuous fun p : H × H => (innerSL ℝ p.1).smulRight (J p.2) :=
    (ContinuousLinearMap.smulRightL ℝ H H).continuous₂.comp
      (((innerSL ℝ).continuous.comp continuous_fst).prodMk (J.continuous.comp continuous_snd))
  exact h1.add (ContinuousAt.add (by fun_prop) h2.continuousAt)

namespace IsCircleAction

variable (hJ : IsCircleAction b lam J) (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|)
  {U : Set H} (hNJ : ∀ θ, ∀ x ∈ U, rotate J θ x ∈ U ∧ N (rotate J θ x) = rotate J θ (N x))
include hJ hfin hNJ

/-- **Flow lines, turned**, solve the new equation. -/
theorem isSolution_turn {e y : ℝ → H} (hy : IsSolution b lam (fun t => -N (y t)) y)
    (hyU : ∀ t, y t ∈ U) {θ : ℝ → ℝ}
    (hθ : ∀ t, HasDerivAt θ (-⟪e t, rotate J (θ t) (y t)⟫) t) :
    IsSolution b lam (fun t => -turnTerm J N (e t) (rotate J (θ t) (y t)))
      fun t => rotate J (θ t) (y t) := by
  convert hJ.isSolution_rotate hfin hy hθ using 2 with t
  rw [turnTerm, (hNJ _ _ (hyU t)).2, map_neg]
  module

/-- **Solutions of the new equation**, turned back, are flow lines. -/
theorem isSolution_unturn {e z : ℝ → H}
    (hz : IsSolution b lam (fun t => -turnTerm J N (e t) (z t)) z) (hzU : ∀ t, z t ∈ U)
    {θ : ℝ → ℝ} (hθ : ∀ t, HasDerivAt θ ⟪e t, z t⟫ t) :
    IsSolution b lam (fun t => -N (rotate J (θ t) (z t))) fun t => rotate J (θ t) (z t) := by
  convert hJ.isSolution_rotate hfin hz hθ using 2 with t
  rw [turnTerm, (hNJ _ _ (hzU t)).2, map_neg, map_add, map_smul, hJ.rotate_comm]
  module

end IsCircleAction

/-- **Solutions near a hyperbolic point converge** to it exponentially. -/
theorem exists_isBigO_of_near [CompleteSpace H]
    (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|) {U : Set H} (hU : IsOpen U)
    (hN : ContDiffOn ℝ ∞ N U) {x e₀ : H} (hx : x ∈ U) (hxN : IsDiagonal b lam x (-N x))
    (he₀ : ⟪e₀, x⟫ = 0) (hE : ∀ τ, ¬ IsEigenvalueAt b lam (turnDeriv J N e₀ x) 0 τ) :
    ∃ r > 0, ∃ δ > 0, ∀ {e z : ℝ → H}, Continuous e → Continuous z → (∀ t, z t ∈ U) →
      IsSolution b lam (fun t => -turnTerm J N (e t) (z t)) z → (∀ᶠ t in atTop, e t = e₀) →
        (∀ᶠ t in atTop, ‖z t - x‖ ≤ r) →
          (fun t => z t - x) =O[atTop] fun t => Real.exp (-δ * t) := by
  have := countable_of_eigenvalues hfin
  obtain ⟨c, hc, h1⟩ := exists_isClear hfin (isCompact_singleton (x := (0 : ℝ))) fun m hm τ => by
    rw [Set.mem_singleton_iff.1 hm]
    exact hE τ
  have h2 := h1 0 rfl
  rw [zero_smul, sub_zero] at h2
  obtain ⟨η, hη, δ, hδ, h3⟩ := exists_isBigO_of_norm_le h2 hc
  have hd := hasFDerivAt_turnTerm (J := J) e₀ ((hN.contDiffAt (hU.mem_nhds hx)).differentiableAt
    (by simp))
  obtain ⟨r, hr, h4⟩ := Metric.eventually_nhds_iff.1 (hd.isLittleO.bound hη)
  refine ⟨r / 2, half_pos hr, δ, hδ, fun {e z} he hz hzU hs hee hzr => ?_⟩
  have hNz : Continuous fun t => N (z t) := continuous_iff_continuousAt.2 fun t =>
    (hN.continuousOn.continuousAt (hU.mem_nhds (hzU t))).comp (f := z) hz.continuousAt
  refine h3 (f := fun t => -(turnTerm J N (e t) (z t) - N x - turnDeriv J N e₀ x (z t - x)))
    ?_ (by fun_prop) ?_ ?_ ?_
  · exact (((hNz.add ((he.inner hz).smul (J.continuous.comp hz))).sub continuous_const).sub
      ((turnDeriv J N e₀ x).continuous.comp (hz.sub continuous_const))).neg
  · have h5 : IsSolution b lam (fun _ => -N x) fun _ => x := fun k t => by
      rw [hxN k, sub_self]
      exact hasDerivAt_const t _
    convert hs.sub h5 using 1
    · funext t
      simp only [Pi.sub_apply]
      abel
    · rfl
  · filter_upwards [hee, hzr] with t ht ht'
    have h5 := h4 (y := z t) (by
      rw [dist_eq_norm]
      exact ht'.trans_lt (half_lt_self hr))
    rw [norm_neg, ht]
    rwa [turnTerm, turnTerm, he₀, zero_smul, add_zero] at h5
  · exact .of_bound (r / 2) (hzr.mono fun t ht => by simpa using ht)

end SemilinearFlow
