/-
Translates of bounded paths.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.BoundedSmooth
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Translates of bounded paths

The translates of a bounded path are bounded paths.  They depend continuously on the translation if
the path has limits at both ends, and smoothly if the path has bounded derivatives of all orders.

## Main definition

* `SemilinearFlow.translate p τ`: the path `t ↦ p (t + τ)`.

## Main results

* `SemilinearFlow.continuous_translate`: continuity.
* `SemilinearFlow.contDiff_translate`: smoothness.
-/

open Filter Topology
open FarTopology.InstantonClosed.Cylinder (IsBddSmooth forall_isBddSmooth_deriv)
open scoped BoundedContinuousFunction ContDiff

noncomputable section

namespace SemilinearFlow

/-- The translate of a bounded path. -/
def translate {X : Type*} [PseudoMetricSpace X] (p : ℝ →ᵇ X) (τ : ℝ) : ℝ →ᵇ X :=
  p.compContinuous ⟨fun t => t + τ, continuous_add_const τ⟩

@[simp]
theorem translate_apply {X : Type*} [PseudoMetricSpace X] (p : ℝ →ᵇ X) (τ t : ℝ) :
    translate p τ t = p (t + τ) := rfl

/-- Paths with limits at both ends are uniformly continuous. -/
theorem uniformContinuous_of_tendsto {X : Type*} [PseudoMetricSpace X] {y : ℝ → X}
    (hy : Continuous y) {a b : X} (ha : Tendsto y atBot (𝓝 a)) (hb : Tendsto y atTop (𝓝 b)) :
    UniformContinuous y := by
  have h1 : UniformContinuous fun t => y |t| :=
    (hy.comp continuous_abs).uniformContinuous_of_tendsto_cocompact
      (hb.comp tendsto_norm_cocompact_atTop)
  have h2 : UniformContinuous fun t => y (-|t|) :=
    (hy.comp continuous_abs.neg).uniformContinuous_of_tendsto_cocompact
      (ha.comp (tendsto_neg_atTop_atBot.comp tendsto_norm_cocompact_atTop))
  refine Metric.uniformContinuous_iff.2 fun ε hε => ?_
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.uniformContinuous_iff.1 h1 _ (half_pos hε)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.uniformContinuous_iff.1 h2 _ (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s t hst => ?_⟩
  wlog h : s ≤ t generalizing s t
  · rw [dist_comm]
    exact this _ _ (by rwa [dist_comm]) (le_of_not_ge h)
  obtain ⟨hst₁, hst₂⟩ := lt_min_iff.1 hst
  have h3 (r : ℝ) (hr : 0 ≤ r) : y |r| = y r := by rw [abs_of_nonneg hr]
  have h4 (r : ℝ) (hr : r ≤ 0) : y (-|r|) = y r := by rw [abs_of_nonpos hr, neg_neg]
  obtain hs | hs := le_total 0 s
  · have h5 := h1 hst₁
    rw [h3 s hs, h3 t (hs.trans h)] at h5
    linarith
  obtain ht | ht := le_total t 0
  · have h5 := h2 hst₂
    rw [h4 s hs, h4 t ht] at h5
    linarith
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 h)] at hst₁ hst₂
  have h5 := h2 (a := s) (b := 0) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonpos hs]
    linarith)
  have h6 := h1 (a := 0) (b := t) (by
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg ht]
    linarith)
  rw [h4 s hs, h4 0 le_rfl] at h5
  rw [h3 t ht, h3 0 le_rfl] at h6
  linarith [dist_triangle (y s) (y 0) (y t)]

/-- **Translates of a path with limits** depend continuously on the translation. -/
theorem continuous_translate {X : Type*} [PseudoMetricSpace X] {y : ℝ →ᵇ X} {a b : X}
    (ha : Tendsto y atBot (𝓝 a)) (hb : Tendsto y atTop (𝓝 b)) : Continuous (translate y) := by
  refine Metric.continuous_iff.2 fun τ ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1
    (uniformContinuous_of_tendsto y.continuous ha hb) _ (half_pos hε)
  refine ⟨δ, hδ, fun σ hσ => lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  refine (BoundedContinuousFunction.dist_le (half_pos hε).le).2 fun t => (h ?_).le
  exact (dist_add_left t σ τ).trans_lt hσ

/-- Limits of translates. -/
theorem tendsto_translate {X α : Type*} [PseudoMetricSpace X] {y : ℝ →ᵇ X}
    (hy : Continuous (translate y)) {l : Filter α} {z : α → ℝ →ᵇ X} (hz : Tendsto z l (𝓝 y))
    {τ : α → ℝ} {τ₀ : ℝ} (hτ : Tendsto τ l (𝓝 τ₀)) :
    Tendsto (fun a => translate (z a) (τ a)) l (𝓝 (translate y τ₀)) := by
  refine ((hy.tendsto τ₀).comp hτ).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun a => ?_)
    (tendsto_iff_dist_tendsto_zero.1 hz))
  refine (BoundedContinuousFunction.dist_le dist_nonneg).2 fun t => ?_
  rw [dist_comm (z a)]
  exact BoundedContinuousFunction.dist_coe_le_dist (f := y) (t + τ a)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The derivative of the translates. -/
theorem hasDerivAt_translate {p p' : ℝ →ᵇ X} (hp : ∀ t, HasDerivAt p (p' t) t)
    (hp' : IsBddSmooth 1 p') (τ : ℝ) : HasDerivAt (translate p) (translate p' τ) τ := by
  obtain ⟨C, hC0, hC⟩ := hp'.exists_norm_sub_le
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (.of_bound C (.of_forall fun h => ?_))
    (Asymptotics.isLittleO_pow_id (𝕜 := ℝ) one_lt_two)
  rw [norm_pow, Real.norm_eq_abs]
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun t => ?_
  have h1 := (convex_uIcc (t + τ) (t + (τ + h))).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => p s - (s - (t + τ)) • p' (t + τ)) (f' := fun s => p' s - (1 : ℝ) • p' (t + τ))
    (C := C * |h|) (fun s _ => ((hp s).sub
      (((hasDerivAt_id s).sub_const (t + τ)).smul_const _)).hasDerivWithinAt)
    (fun s hs => ?_) Set.left_mem_uIcc Set.right_mem_uIcc
  · have h2 : t + (τ + h) - (t + τ) = h := by ring
    rw [h2, sub_self, zero_smul, sub_zero, Real.norm_eq_abs, mul_assoc, ← sq] at h1
    refine (le_of_eq ?_).trans h1
    simp only [BoundedContinuousFunction.coe_sub, BoundedContinuousFunction.coe_smul,
      Pi.sub_apply, translate_apply]
    congr 1
    abel
  · rw [one_smul]
    refine (hC _ _).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    have h2 := Set.abs_sub_left_of_mem_uIcc hs
    rwa [add_sub_add_left_eq_sub, add_sub_cancel_left] at h2

/-- The derivative of a path with bounded derivatives. -/
theorem exists_derivPath {p : ℝ →ᵇ X} (hp : ∀ j, IsBddSmooth j p) :
    ∃ q : ℝ →ᵇ X, (∀ t, HasDerivAt p (q t) t) ∧ ∀ j, IsBddSmooth j q := by
  have h1 := forall_isBddSmooth_deriv hp
  obtain ⟨C, hC⟩ := (h1 0).exists_bound
  obtain ⟨-, p', hd, -⟩ := hp 1
  exact ⟨.ofNormedAddCommGroup (deriv p) (h1 0).continuous C hC,
    fun t => (hd t).differentiableAt.hasDerivAt, h1⟩

/-- **Translates of a path with bounded derivatives** depend smoothly on the translation. -/
theorem contDiff_translate {p : ℝ →ᵇ X} (hp : ∀ j, IsBddSmooth j p) :
    ContDiff ℝ ∞ (translate p) := by
  refine contDiff_infty.2 fun n => ?_
  induction n generalizing p with
  | zero =>
    obtain ⟨q, hq, hqs⟩ := exists_derivPath hp
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun τ =>
      (hasDerivAt_translate hq (hqs 1) τ).continuousAt)
  | succ n ih =>
    obtain ⟨q, hq, hqs⟩ := exists_derivPath hp
    have h1 := hasDerivAt_translate hq (hqs 1)
    rw [Nat.cast_succ, contDiff_succ_iff_deriv, funext fun τ => (h1 τ).deriv]
    exact ⟨fun τ => (h1 τ).differentiableAt, fun h => by simp at h, ih hqs⟩

end SemilinearFlow
