/-
Smooth functions on a wide strip determine the operators on it.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.PlanePaths
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Cores
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.StaticTests
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# Smooth functions on a wide strip

Smooth functions that are real on the edges are a core of the operators on a wide strip.

## Main results

* `FloerAnalysis.isKnownOn_stripTest`: the derivatives on the strip.
* `FloerAnalysis.isKnownOn_wideOperator`: **the operators on a wide strip.**
-/

open MeasureTheory Set Filter Complex
open scoped BoundedContinuousFunction RealInnerProductSpace ContDiff
open FurtherProofs.InstantonKnot (SquarePaths IsKnownOn greenOperator timeGreen wallField
  dense_of_product_mem)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FloerAnalysis

variable {d : ℕ} {α β : ℝ} {a : ℂ → EuclideanSpace ℂ (Fin d)}

/-- A function on the plane has one path. -/
theorem IsPlanePath.unique {u v : SquarePaths (IntervalFunctions d α β)} (hu : IsPlanePath a u)
    (hv : IsPlanePath a v) : u = v := by
  refine Lp.ext ?_
  filter_upwards [hu, hv] with t h1 h2
  exact Lp.ext (h1.trans h2.symm)

/-- Sums of functions. -/
theorem IsPlanePath.add {a' : ℂ → EuclideanSpace ℂ (Fin d)}
    {u v : SquarePaths (IntervalFunctions d α β)} (hu : IsPlanePath a u) (hv : IsPlanePath a' v) :
    IsPlanePath (fun z => a z + a' z) (u + v) := by
  filter_upwards [hu, hv, Lp.coeFn_add u v] with t h1 h2 h3
  rw [h3, Pi.add_apply]
  filter_upwards [h1, h2, Lp.coeFn_add (u t) (v t)] with s h4 h5 h6
  rw [h6, Pi.add_apply, h4, h5]

/-- The derivatives of functions on the strip. -/
private def stripDerivs (α β : ℝ) (a : ℂ → EuclideanSpace ℂ (Fin d)) (z : ℂ) :
    EuclideanSpace ℂ (Fin d) :=
  fderiv ℝ a z I + ((intervalMass α β : ℂ) • a z - I • fderiv ℝ a z 1)

/-- Right-hand sides with smooth solutions are dense. -/
private theorem dense_solutions (hαβ : α < β) : Dense {g : IntervalFunctions d α β |
    ∃ b : ℝ → EuclideanSpace ℂ (Fin d), ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
      conjVector d (b α) = b α ∧ conjVector d (b β) = b β ∧ g =ᵐ[volume.restrict (Icc α β)]
        fun s => (intervalMass α β : ℂ) • b s - I • deriv b s} := by
  refine (Lp.dense_hasCompactSupport_contDiff (E := ℝ) (by simp)).mono fun g hg => ?_
  obtain ⟨g₀, h1, -, h2⟩ := hg
  obtain ⟨u, h3, h4, h5, -⟩ := exists_intervalInverse_eq hαβ subset_rfl h2.continuous h1
  have h6 : ContDiff ℝ ∞ u := by
    refine contDiff_infty.2 fun n => ?_
    induction n with
    | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun s => (h3 s).continuousAt)
    | succ n ih =>
      refine (contDiff_succ_iff_deriv (n := n)).2 ⟨fun s => (h3 s).differentiableAt, by simp, ?_⟩
      rw [funext fun s => (h3 s).deriv]
      exact ((h2.of_le (by exact_mod_cast le_top)).sub (ih.const_smul _)).const_smul _
  let χ : ContDiffBump ((α + β) / 2) := ⟨β - α, 2 * (β - α), by linarith, by linarith⟩
  have h7 {s : ℝ} (hs : s ∈ Icc α β) : (fun s => χ s • u s) =ᶠ[nhds s] u := by
    filter_upwards [χ.eventuallyEq_one_of_mem_ball (x := s) (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2])] with s' h
    rw [h, Pi.one_apply, one_smul]
  refine ⟨fun s => χ s • u s, χ.contDiff.smul h6, χ.hasCompactSupport.smul_right, ?_, ?_, ?_⟩
  · have h8 := (h7 (left_mem_Icc.2 hαβ.le)).eq_of_nhds
    exact (congrArg _ h8).trans (h4.trans h8.symm)
  · have h8 := (h7 (right_mem_Icc.2 hαβ.le)).eq_of_nhds
    exact (congrArg _ h8).trans (h5.trans h8.symm)
  · filter_upwards [h1, ae_restrict_mem measurableSet_Icc] with s k1 k2
    rw [k1, (h7 k2).deriv_eq, (h7 k2).eq_of_nhds, (h3 s).deriv, smul_smul, I_mul_I, neg_one_smul]
    abel

/-- Products of functions of the time and solutions. -/
private theorem exists_product (hαβ : α < β) {g : IntervalFunctions d α β}
    {b : ℝ → EuclideanSpace ℂ (Fin d)} (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (hbα : conjVector d (b α) = b α) (hbβ : conjVector d (b β) = b β)
    (hg : g =ᵐ[volume.restrict (Icc α β)] fun s => (intervalMass α β : ℂ) • b s - I • deriv b s)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ f : SquarePaths (IntervalFunctions d α β),
      (∃ a, IsStripTest α β a ∧ IsPlanePath (stripDerivs α β a) f) ∧
        f =ᵐ[volume] fun t => deriv φ t • intervalInverse α β g + φ t • g := by
  have h1 (z : ℂ) : HasFDerivAt (fun z : ℂ => φ z.im • b z.re)
      (φ z.im • (.toSpanSingleton ℝ (deriv b z.re) ∘L reCLM) +
        (deriv φ z.im • imCLM).smulRight (b z.re)) z :=
    ((hφ.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt z imCLM.hasFDerivAt).smul
      ((hb.differentiable (by simp) _).hasDerivAt.hasFDerivAt.comp z reCLM.hasFDerivAt)
  have h2 : MemLp (fun t => deriv φ t • intervalInverse α β g + φ t • g) 2 volume := by
    have h3 := hφ.continuous_deriv (by simp)
    have h4 := hφ.continuous
    refine Continuous.memLp_of_hasCompactSupport (by fun_prop) ?_
    exact (hc.deriv.smul_right (f' := fun _ => intervalInverse α β g)).add
      (hc.smul_right (f' := fun _ => g))
  have h3 : IsStripTest α β fun z => φ z.im • b z.re := by
    refine ⟨(hφ.comp imCLM.contDiff).smul (hb.comp reCLM.contDiff), .intro
      (hbc.isCompact.reProdIm hc.isCompact) fun z hz => ?_, fun t => ?_, fun t => ?_⟩
    · by_contra h4
      refine hz ⟨subset_tsupport _ fun h5 => h4 ?_, subset_tsupport _ fun h5 => h4 ?_⟩
      · rw [h5, smul_zero]
      · rw [h5, zero_smul]
    · rw [map_smul, hbα]
    · rw [map_smul, hbβ]
  have h4 : intervalInverse α β g =ᵐ[volume.restrict (Icc α β)] b :=
    (intervalInverse_eq hαβ subset_rfl hb.continuous.continuousOn
      (hb.continuous_deriv (by simp)).continuousOn
      (fun s _ => (hb.differentiable (by simp) s).hasDerivAt) hbα hbβ
      ((ae_restrict_iff' measurableSet_Icc).1 hg)).trans
      (indicator_ae_eq_restrict measurableSet_Icc)
  refine ⟨h2.toLp _, ⟨_, h3, ?_⟩, h2.coeFn_toLp⟩
  filter_upwards [h2.coeFn_toLp] with t k1
  rw [k1]
  filter_upwards [Lp.coeFn_add (deriv φ t • intervalInverse α β g) (φ t • g),
    Lp.coeFn_smul (deriv φ t) (intervalInverse α β g), Lp.coeFn_smul (φ t) g, h4, hg]
    with s k2 k3 k4 k5 k6
  rw [k2, Pi.add_apply, k3, k4, Pi.smul_apply, Pi.smul_apply, k5, k6, stripDerivs, (h1 _).fderiv]
  simp [smul_sub, smul_comm (φ t)]

/-- The paths of the derivatives of smooth functions are dense. -/
private theorem dense_stripDerivs (hαβ : α < β) :
    Dense {f : SquarePaths (IntervalFunctions d α β) |
      ∃ a, IsStripTest α β a ∧ IsPlanePath (stripDerivs α β a) f} := by
  have h0 {a : ℂ → EuclideanSpace ℂ (Fin d)} (ha : IsStripTest α β a) : Differentiable ℝ a :=
    ha.contDiff.differentiable (by simp)
  let P : Submodule ℝ (SquarePaths (IntervalFunctions d α β)) :=
    { carrier := {f | ∃ a, IsStripTest α β a ∧ IsPlanePath (stripDerivs α β a) f}
      add_mem' := by
        rintro f f' ⟨a, ha, hf⟩ ⟨a', ha', hf'⟩
        refine ⟨a + a', ⟨ha.contDiff.add ha'.contDiff, ha.hasCompactSupport.add
          ha'.hasCompactSupport, fun t => ?_, fun t => ?_⟩, ?_⟩
        · rw [Pi.add_apply, map_add, ha.left, ha'.left]
        · rw [Pi.add_apply, map_add, ha.right, ha'.right]
        · refine (iff_of_eq (congrArg (IsPlanePath · _) (funext fun z => ?_))).2 (hf.add hf')
          rw [stripDerivs, stripDerivs, stripDerivs, fderiv_add (h0 ha _) (h0 ha' _)]
          simp only [Pi.add_apply, add_apply, smul_add]
          abel
      zero_mem' := ⟨0, ⟨contDiff_const, .zero, fun t => map_zero _, fun t => map_zero _⟩, by
        filter_upwards [Lp.coeFn_zero (IntervalFunctions d α β) 2 volume] with t k1
        rw [k1, Pi.zero_apply]
        filter_upwards [Lp.coeFn_zero (EuclideanSpace ℂ (Fin d)) 2
          (volume.restrict (Icc α β))] with s k2
        rw [k2, stripDerivs]
        simp⟩
      smul_mem' := by
        rintro c f ⟨a, ha, hf⟩
        refine ⟨c • a, ⟨ha.contDiff.const_smul c, ha.hasCompactSupport.smul_left (f := fun _ => c),
          fun t => ?_, fun t => ?_⟩, ?_⟩
        · rw [Pi.smul_apply, map_smul, ha.left]
        · rw [Pi.smul_apply, map_smul, ha.right]
        · filter_upwards [hf, Lp.coeFn_smul c f] with t k1 k3
          rw [k3, Pi.smul_apply]
          filter_upwards [k1, Lp.coeFn_smul c (f t)] with s k4 k6
          rw [k6, Pi.smul_apply, k4, stripDerivs, stripDerivs, fderiv_const_smul (h0 ha _)]
          simp only [Pi.smul_apply, smul_apply, smul_add, smul_sub, smul_comm c] }
  refine dense_of_product_mem (P := P) (isSymmetric_intervalInverse hαβ subset_rfl)
    (dense_solutions hαβ) fun g ⟨b, hb, hbc, hbα, hbβ, hg⟩ φ hφ hc =>
      exists_product hαβ hb hbc hbα hbβ hg hφ hc

variable {x ℓ : {a : ℂ → EuclideanSpace ℂ (Fin d) // IsStripTest α β a} →
  SquarePaths (IntervalFunctions d α β)}

/-- **Smooth functions on the strip** are a core of the derivatives. -/
theorem isKnownOn_stripTest (hαβ : α < β) (hx : ∀ a, IsPlanePath a.1 (x a))
    (hℓ : ∀ a, IsPlanePath (fun z => fderiv ℝ a.1 z I +
      ((intervalMass α β : ℂ) • a.1 z - I • fderiv ℝ a.1 z 1)) (ℓ a)) :
    IsKnownOn (timeGreen (intervalInverse α β)) (.id ℝ _) 0 x ℓ := by
  refine ⟨ℓ, ?_, fun a => ⟨?_, by simp⟩⟩
  · refine (dense_stripDerivs hαβ).mono ?_
    rintro f ⟨a, ha, hf⟩
    exact ⟨⟨a, ha⟩, (hℓ ⟨a, ha⟩).unique hf⟩
  · obtain ⟨u, u', y, h1, h2, h3, h4, h5⟩ := a.2.exists_path hαβ
    rw [(hℓ a).unique (h2.add h3), h4.timeGreen_eq (isSymmetric_intervalInverse hαβ subset_rfl) h5]
    exact h1.unique (hx a)

/-- **The operators on a wide strip** are known on smooth functions. -/
theorem isKnownOn_wideOperator (hα : α ≤ 0) (hβ : 1 ≤ β)
    {S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
    {m c : Fin d → ℝ × ℝ →ᵇ ℝ} (hx : ∀ a, IsPlanePath a.1 (x a))
    (hℓ : ∀ a, IsPlanePath (wideOperator S m c a.1) (ℓ a)) :
    IsKnownOn (timeGreen (intervalInverse α β)) (greenOperator (timeGreen (intervalInverse α β))
      (sliceTerm α β (wallField m c) + pageStripTerm α β S)) 0 x ℓ := by
  have hαβ : α < β := by linarith
  choose u u' y h1 h2 h3 h4 h5 using fun a : {a : ℂ → EuclideanSpace ℂ (Fin d) //
    IsStripTest α β a} => a.2.exists_path hαβ
  have h6 : ℓ = fun a => u' a + y a + fibreMul volume 2
      (sliceTerm α β (wallField m c) + pageStripTerm α β S) (x a) := funext fun a => by
    rw [(hℓ a).unique (isPlanePath_wideOperator hα hβ (h1 a) (h2 a) (h3 a)),
      (hx a).unique (h1 a), add_assoc]
  rw [h6]
  exact (isKnownOn_stripTest hαβ hx fun a => (h2 a).add (h3 a)).add_comp _

end FloerAnalysis
