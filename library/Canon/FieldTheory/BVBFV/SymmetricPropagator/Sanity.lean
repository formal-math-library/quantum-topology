/-
Tests for propagators that are symmetric under the exchange of the two points.
-/
import Canon.FieldTheory.BVBFV.Models.Disc.GaugeFixing
import Canon.FieldTheory.BVBFV.Models.Disc.Symmetric
import Canon.FieldTheory.BVBFV.SymmetricPropagator
import Canon.Lemmas.FieldTheory.BVBFV.IntervalPropagator
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.SymmetrySign
import Canon.Lemmas.QuantisationTheory.BVBFV.SymmetricRepresentatives
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Tests for `BVBFV.IsSymmetricUpToSmooth`

* every polarised manifold has a gauge fixing whose propagator is symmetric up to a smooth form;
* for a propagator in dimension `d` no sign other than `(-1) ^ d` is possible;
* the propagator of the disc is symmetric up to a smooth form, as the angle at `z` of the direction
  of `w` and of its image in the circle changes under the exchange by the argument of a function
  without zeros;
* the propagators of the interval are symmetric up to smooth functions, `H (x - y) + H (y - x)`
  being `1` off the diagonal;
* `|x - y|` and its odd powers are not: a derivative of twice the power jumps on the diagonal;
* a form made equal to its signed transpose is symmetric, and the property is kept by linear
  combinations.
-/

noncomputable section

open Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

namespace BVBFV.SymmetricPropagatorSanity

open Manifold IntervalForms IntervalModel IntervalPropagator

/-- **Every polarised manifold has a gauge fixing whose propagator is symmetric up to a smooth
form.** -/
theorem exists_gaugeFixing_isSymmetricUpToSmooth {n : ℕ} (P : PolarisedManifold n) :
    ∃ G : GaugeFixing P, IsSymmetricUpToSmooth G.propagator := by
  choose repA hA hA0 using fun p => P.exists_representatives P.isClopen_aPart p
  choose repB hB hB0 using fun p => P.exists_representatives P.isClopen_aPart.compl p
  obtain ⟨η, hη, hs⟩ :=
    FieldTheoryResults.BVBFV.exists_isPropagator_isSymmetricUpToSmooth P hA hB hA0 hB0
  exact ⟨⟨repA, hA, repB, hB, η, hη⟩, hs⟩

/-- **The sign `(-1) ^ d` is the only one**: if `η` is a propagator in dimension `d` and `η - c T*η`
is smooth at a point of the diagonal of the interior, then `c = (-1) ^ d`. -/
theorem eq_neg_one_pow_of_contDiffAt {n : ℕ} {P : PolarisedManifold n} (G : GaugeFixing P)
    {x : P.M} (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) {c : ℝ} {D : P.PairForm n}
    (hD : ContDiffAt ℝ ∞ (formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x, x) D)
      (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x, x) (x, x)))
    (hval : ∀ z : P.M × P.M, z.1 ≠ z.2 → ∀ w, D z w =
      G.propagator z w - c * G.propagator z.swap fun i => ((w i).2, (w i).1)) :
    c = (-1) ^ (n + 1) :=
  G.isPropagator.eq_neg_one_pow hx hD hval

/-- **The propagator of the disc is symmetric up to a smooth form.** -/
theorem isSymmetricUpToSmooth_disc : IsSymmetricUpToSmooth ClosedDisc.gauge.propagator :=
  ClosedDisc.isSymmetricUpToSmooth_kernel isClopen_univ

/-- The step and an affine function are symmetric up to a smooth function. -/
theorem isSymmetricUpToSmooth_kernel (s : Set Ends) (a b c : ℝ) :
    IsSymmetricUpToSmooth (P := interval s) (kernel s a b c) := by
  set f : unitInterval × unitInterval → ℝ := fun x =>
    1 + ((a + b) * x.1 + (a + b) * x.2 + (c + c)) with hf
  refine ⟨pairFun f, fun x hx => ?_, fun x hx w => ?_⟩
  · have hs : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ f :=
      contMDiff_const.add (((contMDiff_const.mul
        (contMDiff_subtypeVal_Icc.comp contMDiff_fst)).add (contMDiff_const.mul
          (contMDiff_subtypeVal_Icc.comp contMDiff_snd))).add contMDiff_const)
    have hsmooth : IsSmoothForm ((𝓡∂ 1).prod (𝓡∂ 1)) (pairFun f) :=
      (isSmoothForm_constOfIsEmpty_iff f).2 hs
    have hnhds : (extChartAt ((𝓡∂ 1).prod (𝓡∂ 1))
        ((show unitInterval from x), (show unitInterval from x))).target ∈
        𝓝 (extChartAt ((𝓡∂ 1).prod (𝓡∂ 1)) ((show unitInterval from x), (show unitInterval from x))
          ((show unitInterval from x), (show unitInterval from x))) := by
      refine mem_interior_iff_mem_nhds.1 ((ModelWithCorners.isInteriorPoint_iff).1 ?_)
      show _ ∈ ((𝓡∂ 1).prod (𝓡∂ 1)).interior (unitInterval × unitInterval)
      rw [ModelWithCorners.interior_prod]
      exact ⟨hx, hx⟩
    exact (hsmooth _).contDiffAt hnhds
  · have hne : ((show unitInterval from x.1) : ℝ) ≠ (show unitInterval from x.2) := fun h =>
      hx (Subtype.ext h)
    show f x = stepAffine a b c x - (-1) ^ (0 + 1) * stepAffine a b c x.swap
    rw [hf]
    rcases lt_or_gt_of_ne hne with h | h
    · simp only [stepAffine, Prod.fst_swap, Prod.snd_swap, if_pos h, if_neg (not_lt.2 h.le)]
      ring
    · simp only [stepAffine, Prod.fst_swap, Prod.snd_swap, if_pos h, if_neg (not_lt.2 h.le)]
      ring

/-- The propagators of the two gauge fixings are symmetric up to smooth functions. -/
theorem isSymmetricUpToSmooth_gauges :
    IsSymmetricUpToSmooth mixedGauge.propagator ∧ IsSymmetricUpToSmooth gaugeA.propagator :=
  ⟨isSymmetricUpToSmooth_kernel _ _ _ _, isSymmetricUpToSmooth_kernel _ _ _ _⟩

/-- An odd power of `|t|` is not smooth at `0`. -/
theorem not_contDiffAt_of_eventuallyEq_abs_pow (k : ℕ) {g : ℝ → ℝ}
    (h : g =ᶠ[𝓝[≠] 0] fun t => 2 * |t| ^ (2 * k + 1)) : ¬ ContDiffAt ℝ ∞ g 0 := fun hg => by
  have hc : ContinuousAt (iteratedDeriv (2 * k + 1) g) 0 := by
    have := (hg.iteratedFDeriv_right (m := 0) (i := 2 * k + 1) (by
      rw [zero_add]; exact WithTop.coe_le_coe.2 le_top)).continuousAt
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (2 * k + 1) => ℝ) ℝ
      (fun _ => 1)).continuous.continuousAt.comp this
  have h' := eventually_eventually_nhdsWithin.2 h
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), iteratedDeriv (2 * k + 1) g t = 2 * (2 * k + 1).factorial := by
    filter_upwards [h'.filter_mono (nhdsWithin_mono _ fun t ht => ne_of_gt ht), self_mem_nhdsWithin]
      with t ht ht0
    rw [isOpen_compl_singleton.nhdsWithin_eq (ne_of_gt (mem_Ioi.1 ht0))] at ht
    have e : g =ᶠ[𝓝 t] fun s => 2 * s ^ (2 * k + 1) := by
      filter_upwards [ht, lt_mem_nhds ht0] with s hs hs0
      rw [hs, abs_of_pos hs0]
    rw [e.iteratedDeriv_eq, iteratedDeriv_const_mul_field, iteratedDeriv_pow,
      Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
  have hm : ∀ᶠ t in 𝓝[<] (0 : ℝ), iteratedDeriv (2 * k + 1) g t = -2 * (2 * k + 1).factorial := by
    filter_upwards [h'.filter_mono (nhdsWithin_mono _ fun t ht => ne_of_lt ht), self_mem_nhdsWithin]
      with t ht ht0
    rw [isOpen_compl_singleton.nhdsWithin_eq (ne_of_lt (mem_Iio.1 ht0))] at ht
    have e : g =ᶠ[𝓝 t] fun s => -2 * s ^ (2 * k + 1) := by
      filter_upwards [ht, gt_mem_nhds ht0] with s hs hs0
      rw [hs, abs_of_neg hs0, Odd.neg_pow ⟨k, rfl⟩]
      ring
    rw [e.iteratedDeriv_eq, iteratedDeriv_const_mul_field, iteratedDeriv_pow,
      Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
  have h1 := tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (hp.mono fun _ h => h.symm))
  have h2 := tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (hm.mono fun _ h => h.symm))
  have := (2 * k + 1).factorial_pos
  have h3 : (0 : ℝ) < (2 * k + 1).factorial := by exact_mod_cast this
  linarith

/-- **No odd power of `|x - y|` is symmetric up to a smooth function**: a derivative of twice this
power jumps on the diagonal. -/
theorem not_isSymmetricUpToSmooth_abs_pow (s : Set Ends) (k : ℕ) :
    ¬ IsSymmetricUpToSmooth (P := interval s)
      (pairFun fun x => |((x.1 : ℝ) - (x.2 : ℝ))| ^ (2 * k + 1)) := by
  rintro ⟨D, hD, hval⟩
  set m : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩ with hm
  have hint : (𝓡∂ (0 + 1)).IsInteriorPoint (M := (interval s).M) m := by
    obtain ⟨-, -, hrange, -, -⟩ := (interval s).isBoundary
    refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h => ?_
    have h' : (show (interval s).M from m) ∈ range (interval s).incl := hrange.symm ▸ h
    obtain ⟨z | z, hz⟩ := h'
    · have h2 := congrArg (fun x : unitInterval => (x : ℝ)) hz
      change (0 : ℝ) = 1 / 2 at h2
      norm_num at h2
    · have h2 := congrArg (fun x : unitInterval => (x : ℝ)) hz
      change (1 : ℝ) = 1 / 2 at h2
      norm_num at h2
  set f : unitInterval × unitInterval → ℝ := fun x => D x ![] with hf
  have hd : ContDiffAt ℝ ∞ (fun z => f ((extChartAt ((𝓡∂ 1).prod (𝓡∂ 1)) (m, m)).symm z))
      (extChartAt ((𝓡∂ 1).prod (𝓡∂ 1)) (m, m) (m, m)) := by
    refine ((ContinuousAlternatingMap.apply ℝ
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ℝ
      (![] : Fin 0 → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))).contDiff.contDiffAt.comp
      _ (hD m hint)).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    show _ = D _ _
    exact congrArg (D _) (Subsingleton.elim _ _)
  obtain ⟨δ, β, -, hone, hchart⟩ := exists_chart_affine m
  obtain ⟨rfl, rfl⟩ := hone (by rw [hm]; norm_num)
  set e := extChartAt (𝓡∂ 1) m with he
  -- the second point moves, the first stays in the middle
  set γ : ℝ → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
    fun t => (e m, e m + t • EuclideanSpace.single 0 1) with hγ
  have hγd : ContDiffAt ℝ ∞ γ 0 :=
    contDiffAt_const.prodMk (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  have hγ0 : γ 0 = extChartAt ((𝓡∂ 1).prod (𝓡∂ 1)) (m, m) (m, m) := by
    rw [extChartAt_prod]
    simp [hγ, he]
  set g : ℝ → ℝ := fun t => f ((extChartAt ((𝓡∂ 1).prod (𝓡∂ 1)) (m, m)).symm (γ t)) with hg
  have hgd : ContDiffAt ℝ ∞ g 0 := (hγ0 ▸ hd).comp (0 : ℝ) hγd
  have htgt : ∀ᶠ t in 𝓝 (0 : ℝ), e m + t • EuclideanSpace.single 0 1 ∈ e.target := by
    have hn : e.target ∈ 𝓝 (e m) :=
      mem_interior_iff_mem_nhds.1 ((ModelWithCorners.isInteriorPoint_iff).1 hint)
    have hc : Tendsto (fun t : ℝ => e m + t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
        (𝓝 0) (𝓝 (e m)) := by
      have hc' : Continuous fun t : ℝ => e m + t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
        continuous_const.add (continuous_id.smul continuous_const)
      simpa using hc'.tendsto (0 : ℝ)
    exact hc.eventually hn
  have hvm : (m : ℝ) = 0 + 1 * e m 0 := by
    have h0 := hchart (e m) (mem_extChartAt_target m)
    rwa [extChartAt_to_inv] at h0
  have hne : g =ᶠ[𝓝[≠] (0 : ℝ)] fun t => 2 * |t| ^ (2 * k + 1) := by
    filter_upwards [nhdsWithin_le_nhds htgt, self_mem_nhdsWithin] with t ht ht0
    have h2 : ((e.symm (e m + t • EuclideanSpace.single 0 1) : unitInterval) : ℝ) = m + t := by
      rw [hchart _ ht]
      have h1 : (e m + t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = e m 0 + t := by simp
      rw [h1, hvm]
      ring
    have hpt : (extChartAt ((𝓡∂ 1).prod (𝓡∂ 1)) (m, m)).symm (γ t) =
        (m, e.symm (e m + t • EuclideanSpace.single 0 1)) := by
      rw [extChartAt_prod]
      exact Prod.ext (extChartAt_to_inv m) rfl
    have hdiff : m ≠ e.symm (e m + t • EuclideanSpace.single 0 1) := fun h => by
      have h3 := congrArg (fun x : unitInterval => (x : ℝ)) h
      simp only [h2] at h3
      exact (show t ≠ 0 from ht0) (by linarith)
    have hD0 : f (m, e.symm (e m + t • EuclideanSpace.single 0 1)) =
        |(m : ℝ) - (e.symm (e m + t • EuclideanSpace.single 0 1) : unitInterval)| ^ (2 * k + 1) -
          (-1) ^ (0 + 1) *
            |((e.symm (e m + t • EuclideanSpace.single 0 1) : unitInterval) : ℝ) - m| ^
              (2 * k + 1) :=
      hval (m, e.symm (e m + t • EuclideanSpace.single 0 1)) hdiff (fun i => i.elim0)
    show f _ = 2 * |t| ^ (2 * k + 1)
    rw [hpt, hD0, h2, show (m : ℝ) - (m + t) = -t by ring, show (m : ℝ) + t - m = t by ring,
      abs_neg]
    ring
  exact not_contDiffAt_of_eventuallyEq_abs_pow k hne hgd

/-- **`|x - y|` is not symmetric up to a smooth function.** -/
theorem not_isSymmetricUpToSmooth_abs (s : Set Ends) :
    ¬ IsSymmetricUpToSmooth (P := interval s)
      (pairFun fun x => |((x.1 : ℝ) - (x.2 : ℝ))|) := by
  simpa using not_isSymmetricUpToSmooth_abs_pow s 0

/-- A form made equal to its signed transpose is symmetric. -/
theorem isSymmetricUpToSmooth_add_transpose {n : ℕ} {P : PolarisedManifold n}
    (η η' : P.PairForm n)
    (h : ∀ x w, η' x w = η x w + (-1) ^ (n + 1) * η x.swap fun i => ((w i).2, (w i).1)) :
    IsSymmetricUpToSmooth η' := by
  refine ⟨0, fun x _ => ?_, fun x _ w => ?_⟩
  · rw [show formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x, x) (0 : P.PairForm n) = 0 from
      funext fun z => by ext v; rfl]
    exact contDiffAt_const
  · have hs : ((-1 : ℝ) ^ (n + 1)) * (-1) ^ (n + 1) = 1 := by
      rw [← mul_pow]; norm_num
    have h2 : η' x.swap (fun i => ((w i).2, (w i).1)) =
        η x.swap (fun i => ((w i).2, (w i).1)) + (-1) ^ (n + 1) * η x w := h x.swap _
    show (0 : ℝ) = _
    rw [h x w, h2]
    linear_combination (η x w) * hs

/-- Linear combinations of symmetric forms are symmetric. -/
theorem isSymmetricUpToSmooth_linear {n : ℕ} {P : PolarisedManifold n} {η η' : P.PairForm n}
    (h : IsSymmetricUpToSmooth η) (h' : IsSymmetricUpToSmooth η') (a b : ℝ) :
    IsSymmetricUpToSmooth (fun x => a • η x + b • η' x) := by
  obtain ⟨D, hD, hv⟩ := h
  obtain ⟨D', hD', hv'⟩ := h'
  refine ⟨fun x => a • D x + b • D' x, fun x hx => ?_, fun x hx w => ?_⟩
  · rw [show formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x, x) (fun y => a • D y + b • D' y) =
      fun z => a • formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x, x) D z +
        b • formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x, x) D' z from
      funext fun z => by ext v; rfl]
    exact ((hD x hx).const_smul a).add ((hD' x hx).const_smul b)
  · show a * D x w + b * D' x w = a * η x w + b * η' x w -
      (-1) ^ (n + 1) * (a * (η x.swap fun i => ((w i).2, (w i).1)) +
        b * (η' x.swap fun i => ((w i).2, (w i).1)))
    rw [hv x hx w, hv' x hx w]
    ring

end BVBFV.SymmetricPropagatorSanity

end
