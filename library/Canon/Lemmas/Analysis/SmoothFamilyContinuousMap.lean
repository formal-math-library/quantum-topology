/-
Smooth one-parameter families of continuous functions on a compact space.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Smooth curves in the space of continuous functions

A one-parameter family of continuous functions on a compact space whose derivatives in the
parameter of every order are jointly continuous is a smooth curve for the norm of uniform
convergence.  In particular a smooth function of the parameter and of finitely many continuous
coefficients gives such a curve.

## Main results

* `ContinuousMap.hasDerivAt_of_hasDerivAt_apply`: the derivative of a curve of functions.
* `ContinuousMap.contDiff_of_hasDerivAt_apply`: smoothness.
* `ContinuousMap.exists_contDiff_comp`: composition with continuous coefficients.
-/

open Set Filter
open scoped Topology ContDiff

noncomputable section

namespace ContinuousMap

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A curve of functions whose pointwise derivative is a continuous curve of functions has it as
derivative. -/
theorem hasDerivAt_of_hasDerivAt_apply {G G' : ℝ → C(K, W)} (hG' : Continuous G')
    (h : ∀ s x, HasDerivAt (fun r => G r x) (G' s x) s) (s : ℝ) : HasDerivAt G (G' s) s := by
  rw [hasDerivAt_iff_isLittleO]
  refine Asymptotics.isLittleO_iff.2 fun c hc => ?_
  obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.1 (hG'.continuousAt (x := s)) c hc
  filter_upwards [Metric.ball_mem_nhds s hδ] with r hr
  refine (ContinuousMap.norm_le _ (mul_nonneg hc.le (norm_nonneg _))).2 fun x => ?_
  have hd : ∀ y ∈ Metric.ball s δ, HasDerivWithinAt (fun y => G y x - y • G' s x)
      (G' y x - G' s x) (Metric.ball s δ) y := fun y _ => by
    have h1 := (h y x).sub ((hasDerivAt_id y).smul_const (G' s x))
    rw [one_smul] at h1
    exact h1.hasDerivWithinAt
  have hbound : ∀ y ∈ Metric.ball s δ, ‖G' y x - G' s x‖ ≤ c := fun y hy => by
    refine le_trans ?_ (hb hy).le
    rw [dist_eq_norm, ← ContinuousMap.sub_apply]
    exact ContinuousMap.norm_coe_le_norm _ x
  have hmv := (convex_ball s δ).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbound
    (Metric.mem_ball_self hδ) hr
  simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply]
  refine (le_of_eq (congrArg _ ?_)).trans hmv
  rw [sub_smul]
  abel

/-- **A family of functions with jointly continuous derivatives of every order in the parameter is
a smooth curve.** -/
theorem contDiff_of_hasDerivAt_apply {G : ℕ → ℝ → C(K, W)} (hG : ∀ n, Continuous (G n))
    (h : ∀ n s x, HasDerivAt (fun r => G n r x) (G (n + 1) s x) s) (n : ℕ) :
    ContDiff ℝ ∞ (G n) := by
  have hd : ∀ n s, HasDerivAt (G n) (G (n + 1) s) s := fun n =>
    hasDerivAt_of_hasDerivAt_apply (hG (n + 1)) (h n)
  refine contDiff_infty.2 fun m => ?_
  induction m generalizing n with
  | zero => exact contDiff_zero.2 (hG n)
  | succ m ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun s => (hd n s).differentiableAt, fun hω => absurd hω (by simp), ?_⟩
    rw [show deriv (G n) = G (n + 1) from funext fun s => (hd n s).deriv]
    exact ih (n + 1)

/-- **Composition with continuous coefficients.**  A smooth function of a real parameter and of
coefficients which depend continuously on a point of a compact space gives a smooth curve of
continuous functions. -/
theorem exists_contDiff_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set F}
    (hU : IsOpen U) {Ψ : ℝ × F → W} (hΨ : ContDiffOn ℝ ∞ Ψ (univ ×ˢ U)) {κ : K → F}
    (hκ : Continuous κ) (hκU : ∀ x, κ x ∈ U) :
    ∃ G : ℝ → C(K, W), ContDiff ℝ ∞ G ∧ ∀ s x, G s x = Ψ (s, κ x) := by
  set P : ℕ → ℝ × F → W := fun n => Nat.rec Ψ (fun _ f z => fderiv ℝ f z (1, 0)) n with hP
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hU
  have hsm : ∀ n, ContDiffOn ℝ ∞ (P n) (univ ×ˢ U) := fun n => by
    induction n with
    | zero => exact hΨ
    | succ n ih => exact (ih.fderiv_of_isOpen hopen (by simp)).clm_apply contDiffOn_const
  have hmem : ∀ s x, (s, κ x) ∈ (univ : Set ℝ) ×ˢ U := fun s x => ⟨mem_univ _, hκU x⟩
  have hc : ∀ n, Continuous fun p : ℝ × K => P n (p.1, κ p.2) := fun n =>
    (hsm n).continuousOn.comp_continuous (continuous_fst.prodMk (hκ.comp continuous_snd))
      fun p => hmem p.1 p.2
  let G : ℕ → ℝ → C(K, W) := fun n s =>
    ⟨fun x => P n (s, κ x), (hc n).comp (Continuous.prodMk_right s)⟩
  have hG : ∀ n, Continuous (G n) := fun n =>
    ContinuousMap.continuous_of_continuous_uncurry _ (hc n)
  refine ⟨G 0, contDiff_of_hasDerivAt_apply hG (fun n s x => ?_) 0, fun s x => rfl⟩
  have h1 := (((hsm n).differentiableOn (by simp)).differentiableAt
    (hopen.mem_nhds (hmem s x))).hasFDerivAt
  exact h1.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s (κ x)))

end ContinuousMap
