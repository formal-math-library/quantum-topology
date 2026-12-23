/-
Smooth families of contractions and maps near the identity.
-/
import Canon.Lemmas.Brouwer.FixedPoint
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Fixed points of contractions with parameters

## Main results

* `HolomorphicDisc.exists_contraction_fixedPoint`: the fixed points of a smooth family of
  contractions of a ball of a Banach space are a smooth family, on the whole parameter space.
* `HolomorphicDisc.exists_eq_of_norm_sub_le`: a continuous map at distance at most `δ` from the
  identity on the ball of radius `δ` takes the centre as a value.
-/

open Metric Set Filter
open scoped ContDiff Topology NNReal

namespace HolomorphicDisc

/-- **Fixed points of smooth families of contractions.** -/
theorem exists_contraction_fixedPoint {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {S : Set X}
    (hS : IsOpen S) {Φ : X × Y → Y} {r : ℝ} {κ : ℝ≥0} (hr : 0 < r) (hκ : κ ≤ 1 / 2)
    (hΦ : ContDiffOn ℝ ∞ Φ (S ×ˢ ball 0 r))
    (hm : ∀ q ∈ S ×ˢ ball (0 : Y) r, ‖Φ q‖ ≤ r / 2)
    (hL : LipschitzOnWith κ Φ (S ×ˢ ball 0 r)) :
    ∃ φ : X → Y, ContDiffOn ℝ ∞ φ S ∧ LipschitzOnWith κ φ S ∧ ∀ x ∈ S, ‖φ x‖ ≤ r / 2 ∧
      Φ (x, φ x) = φ x ∧ ∀ y, ‖y‖ < r → Φ (x, y) = y → y = φ x := by
  have hκ1 : (κ : ℝ) ≤ 1 / 2 := by exact_mod_cast hκ
  have hmem : ∀ {x : X} {y : Y}, x ∈ S → ‖y‖ ≤ r / 2 → (x, y) ∈ S ×ˢ ball (0 : Y) r :=
    fun hx hy => ⟨hx, mem_ball_zero_iff.2 (by linarith)⟩
  have hex : ∀ x ∈ S, ∃ y, ‖y‖ ≤ r / 2 ∧ Φ (x, y) = y := fun x hx => by
    have hmaps : MapsTo (fun y => Φ (x, y)) (closedBall 0 (r / 2)) (closedBall 0 (r / 2)) :=
      fun y hy => mem_closedBall_zero_iff.2 (hm _ (hmem hx (mem_closedBall_zero_iff.1 hy)))
    have hc : ContractingWith κ (hmaps.restrict _ _ _) := by
      refine ⟨lt_of_le_of_lt hκ (by norm_num), LipschitzWith.of_dist_le_mul fun y y' => ?_⟩
      have h := hL.dist_le_mul _ (hmem hx (mem_closedBall_zero_iff.1 y.2)) _
        (hmem hx (mem_closedBall_zero_iff.1 y'.2))
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] at h
      exact h
    obtain ⟨y, hy, hfix, -⟩ := hc.exists_fixedPoint' isClosed_closedBall.isComplete hmaps
      (mem_closedBall_self (half_pos hr).le) (edist_ne_top _ _)
    exact ⟨y, mem_closedBall_zero_iff.1 hy, hfix⟩
  choose! φ hφn hφe using hex
  have hlip : ∀ x ∈ S, ∀ x' ∈ S, ∀ y, ‖y‖ < r → Φ (x', y) = y → dist (φ x) y ≤ κ * dist x x' := by
    intro x hx x' hx' y hy he
    have h := hL.dist_le_mul _ (hmem hx (hφn x hx)) (x', y) ⟨hx', mem_ball_zero_iff.2 hy⟩
    rw [hφe x hx, he, Prod.dist_eq] at h
    rcases le_total (dist x x') (dist (φ x) y) with h' | h'
    · rw [max_eq_right h'] at h
      have h0 : dist (φ x) y ≤ 0 := by nlinarith [dist_nonneg (x := φ x) (y := y)]
      exact h0.trans (by positivity)
    · rwa [max_eq_left h'] at h
  have hLφ : LipschitzOnWith κ φ S := LipschitzOnWith.of_dist_le_mul fun x hx x' hx' =>
    hlip x hx x' hx' _ ((hφn x' hx').trans_lt (by linarith)) (hφe x' hx')
  refine ⟨φ, fun x₀ hx₀ => ContDiffAt.contDiffWithinAt ?_, hLφ, fun x hx => ⟨hφn x hx, hφe x hx,
    fun y hy he => ?_⟩⟩
  · have hmem₀ := hmem hx₀ (hφn x₀ hx₀)
    have hnhds := (hS.prod isOpen_ball).mem_nhds hmem₀
    have hF : ContDiffAt ℝ ∞ (fun q : X × Y => q.2 - Φ q) (x₀, φ x₀) :=
      contDiffAt_snd.sub (hΦ.contDiffAt hnhds)
    have hd := ((hΦ.contDiffAt hnhds).differentiableAt (by simp)).hasFDerivAt
    have hn : ‖fderiv ℝ Φ (x₀, φ x₀) ∘L .inr ℝ X Y‖ < 1 := by
      refine lt_of_le_of_lt ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
        (norm_fderiv_le_of_lipschitzOn ℝ hnhds hL)
        (ContinuousLinearMap.norm_inr_le_one ℝ X Y) (norm_nonneg _) κ.2)) ?_
      linarith
    have hinv : (fderiv ℝ (fun q : X × Y => q.2 - Φ q) (x₀, φ x₀) ∘L .inr ℝ X Y).IsInvertible := by
      have h1 : fderiv ℝ (fun q : X × Y => q.2 - Φ q) (x₀, φ x₀) ∘L .inr ℝ X Y =
          1 - fderiv ℝ Φ (x₀, φ x₀) ∘L .inr ℝ X Y := by
        have h0 : HasFDerivAt (fun q : X × Y => q.2 - Φ q) _ (x₀, φ x₀) := hasFDerivAt_snd.sub hd
        rw [h0.fderiv]
        ext
        simp
      rw [h1]
      exact ⟨ContinuousLinearEquiv.unitsEquiv ℝ Y (Units.oneSub _ hn), rfl⟩
    have h2 := hF.eventually_apply_eq_iff_implicitFunction (by simp) hinv
    have h3 : Tendsto (fun x => (x, φ x)) (𝓝 x₀) (𝓝 (x₀, φ x₀)) :=
      continuousAt_id.prodMk (hLφ.continuousOn.continuousAt (hS.mem_nhds hx₀))
    refine (hF.contDiffAt_implicitFunction (by simp) hinv).congr_of_eventuallyEq ?_
    filter_upwards [h3.eventually h2, hS.mem_nhds hx₀] with x h4 hx
    refine (h4.1 ?_).symm
    simp only [hφe x hx, hφe x₀ hx₀, sub_self]
  · have h := hlip x hx x hx y hy he
    rw [dist_self, mul_zero] at h
    exact (dist_le_zero.1 h).symm

/-- **A map near the identity** takes the centre of the ball as a value. -/
theorem exists_eq_of_norm_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {N : E → E} {y₀ : E} {δ : ℝ} (hδ : 0 < δ)
    (hN : ContinuousOn N (closedBall y₀ δ)) (h : ∀ y ∈ closedBall y₀ δ, ‖N y - y‖ ≤ δ) :
    ∃ y ∈ closedBall y₀ δ, N y = y₀ := by
  let Λ : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := toEuclidean
  let c : E → E := fun y => y₀ + (δ / max δ ‖y‖) • y
  have hm : ∀ y : E, 0 < max δ ‖y‖ := fun y => hδ.trans_le (le_max_left _ _)
  have hc : Continuous c := continuous_const.add
    ((continuous_const.div (continuous_const.max continuous_norm) fun y => (hm y).ne').smul
      continuous_id)
  have hcm : ∀ y, c y ∈ closedBall y₀ δ := fun y => by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, norm_div,
      Real.norm_of_nonneg hδ.le, Real.norm_of_nonneg (hm y).le, div_mul_eq_mul_div,
      div_le_iff₀ (hm y)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hδ.le
  let T : E → E := fun y => c y - N (c y)
  have hT : Continuous T := hc.sub (hN.comp_continuous hc hcm)
  have hTn : ∀ y, ‖T y‖ ≤ δ := fun y => by
    rw [norm_sub_rev]
    exact h _ (hcm y)
  let A : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := Λ
  obtain ⟨R, hR, hAR⟩ : ∃ R > 0, ‖A‖ * δ ≤ R := ⟨‖A‖ * δ + 1, by positivity, by linarith⟩
  obtain ⟨x, -, hx⟩ := Brouwer.exists_fixedPoint_closedBall
    (f := fun x => R⁻¹ • Λ (T (Λ.symm (R • x)))) (Continuous.continuousOn (by fun_prop))
    fun x _ => by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR.le,
        inv_mul_le_iff₀ hR, mul_one]
      exact ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hTn _) (norm_nonneg A))).trans hAR
  rw [inv_smul_eq_iff₀ hR.ne'] at hx
  generalize R • x = w at hx
  have hy : T (Λ.symm w) = Λ.symm w := (Λ.eq_symm_apply).2 hx
  have hn := hTn (Λ.symm w)
  rw [hy] at hn
  refine ⟨c (Λ.symm w), hcm _, ?_⟩
  have h1 : c (Λ.symm w) = y₀ + Λ.symm w := by
    simp only [c]
    rw [max_eq_left hn, div_self hδ.ne', one_smul]
  have h2 : c (Λ.symm w) - N (c (Λ.symm w)) = Λ.symm w := hy
  rw [h1] at h2 ⊢
  exact add_left_cancel ((sub_eq_iff_eq_add.1 h2).symm.trans (add_comm _ _))

end HolomorphicDisc
