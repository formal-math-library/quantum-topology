/-
Weak solutions of the Cauchy-Riemann equation on the strip with real values on the edges.
-/
import Canon.Lemmas.FloerAnalysis.LP.EdgeReflection
import Canon.Lemmas.FloerAnalysis.LP.Embedding
import Canon.Lemmas.FloerAnalysis.LP.HalfPlaneEstimate
import Canon.Lemmas.FloerAnalysis.LP.PlaneDensity
import Canon.Lemmas.FloerAnalysis.LP.WeakMultiplier
import Canon.Lemmas.FloerAnalysis.LP.WeakRegularity
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Weak solutions on the strip with real values on the edges

A map of the strip in `L^q` that is a weak solution of `∂f/∂s + i ∂f/∂t = h`, with `h` in `L^q` and
real values on the edges in the weak sense, has weak partial derivatives in `L^q`. Cut off at an
edge it is reflected to a weak solution on the plane. For `q = 2` it is in `L⁴`, by the inequality
of Ladyzhenskaya.

## Main definition

* `FloerAnalysis.LP.IsRealWeakSolution`: weak solutions with real values on the edges.

## Main results

* `FloerAnalysis.LP.IsRealWeakSolution.exists_weakPartials`: the partial derivatives.
* `FloerAnalysis.LP.IsRealWeakSolution.im_eq_zero`: the values on the edges.
-/

open Complex (I)
open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal NNReal Topology

noncomputable section

namespace FloerAnalysis.LP

/-- The inequality of Ladyzhenskaya for test functions. -/
private theorem exists_eLpNorm_four_sq_le : ∃ C : ℝ≥0, ∀ a : ℝ × ℝ → ℂ, ContDiff ℝ ∞ a →
    HasCompactSupport a →
    eLpNorm a 4 volume ^ 2 ≤ C * (eLpNorm a 2 volume * eLpNorm (fderiv ℝ a) 2 volume) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := isAddHaarMeasure_volume_plane
  refine ⟨eLpNormLESNormFDerivOneConst (volume : Measure (ℝ × ℝ)) 2 * 2, fun a ha hac => ?_⟩
  have ha1 : ContDiff ℝ 1 a := ha.of_le (by simp)
  have h1 : eLpNorm (fun x => a x * a x) 2 volume = eLpNorm a 4 volume ^ 2 := by
    have h2 := eLpNorm_norm_rpow (μ := (volume : Measure (ℝ × ℝ))) (p := 2) a (q := 2) two_pos
    rw [show (2 : ℝ≥0∞) * ENNReal.ofReal 2 = 4 by norm_num, ENNReal.rpow_ofNat] at h2
    rw [← h2]
    exact eLpNorm_congr_norm_ae (.of_forall fun x => by simp [pow_two])
  have h2 := eLpNorm_le_eLpNorm_fderiv_one (volume : Measure (ℝ × ℝ)) (u := fun x => a x * a x)
    (ha1.mul ha1) hac.mul_right (p := 2) (by
      rw [finrank_prod, finrank_self]
      exact NNReal.HolderConjugate.two_two)
  have h3 : fderiv ℝ (fun x => a x * a x) = fun x => a x • fderiv ℝ a x + a x • fderiv ℝ a x :=
    funext fun x => fderiv_fun_mul (ha1.differentiable one_ne_zero x)
      (ha1.differentiable one_ne_zero x)
  have h4 : eLpNorm (fderiv ℝ fun x => a x * a x) 1 volume ≤
      (2 : ℝ≥0) * eLpNorm a 2 volume * eLpNorm (fderiv ℝ a) 2 volume := by
    rw [h3]
    refine eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm ha.continuous.aestronglyMeasurable
      (ha.continuous_fderiv (by simp)).aestronglyMeasurable
      (fun (z : ℂ) (L : ℝ × ℝ →L[ℝ] ℂ) => z • L + z • L) 2 (.of_forall fun x => ?_)
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul]
    simp
    ring
  rw [← h1]
  refine h2.trans ((mul_le_mul_right h4 _).trans_eq ?_)
  push_cast
  ring

/-- **A map of the plane in `L²`** with weak partial derivatives in `L²` is in `L⁴`. -/
theorem memLp_four_of_memLp_two {d : ℕ} {u u₁ u₂ : ℝ × ℝ → Fin d → ℂ}
    (hu : MemLp u 2 volume) (hu₁ : MemLp u₁ 2 volume) (hu₂ : MemLp u₂ 2 volume)
    (h₁ : HasWeakPartial univ (1, 0) u u₁) (h₂ : HasWeakPartial univ (0, 1) u u₂) :
    MemLp u 4 volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_four_sq_le
  obtain ⟨a, ha, h3, h4, h5⟩ := exists_contDiff_tendsto_plane one_le_two (by simp) hu hu₁ hu₂ h₁ h₂
  have hm (n : ℕ) : AEStronglyMeasurable (a n) volume := (ha n).1.continuous.aestronglyMeasurable
  have hd (n : ℕ) : Continuous (fderiv ℝ (a n)) := (ha n).1.continuous_fderiv (by simp)
  -- a bound for the maps and their derivatives
  have key {f : ℕ → ℝ × ℝ → Fin d → ℂ} {g : ℝ × ℝ → Fin d → ℂ} (hg : MemLp g 2 volume)
      (hf : ∀ n, AEStronglyMeasurable (f n) volume)
      (h : Tendsto (fun n => eLpNorm (f n - g) 2 volume) atTop (𝓝 0)) :
      ∀ᶠ n in atTop, eLpNorm (f n) 2 volume ≤ 1 + eLpNorm g 2 volume := by
    filter_upwards [h.eventually (ge_mem_nhds one_pos)] with n hn
    calc eLpNorm (f n) 2 volume = eLpNorm (f n - g + g) 2 volume := by rw [sub_add_cancel]
      _ ≤ _ := (eLpNorm_add_le ((hf n).sub hg.1) hg.1 one_le_two).trans (by gcongr)
  obtain ⟨ns, hns, hlim⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hm hu.1
    h3).exists_seq_tendsto_ae
  refine .of_eval fun k => ⟨(hu.eval k).1, ?_⟩
  set B : ℝ≥0∞ := C * ((1 + eLpNorm u 2 volume) *
    ((1 + eLpNorm u₁ 2 volume) + (1 + eLpNorm u₂ 2 volume))) with hB
  have hBt : B ≠ ⊤ := by
    have h6 := hu.eLpNorm_ne_top
    have h7 := hu₁.eLpNorm_ne_top
    have h8 := hu₂.eLpNorm_ne_top
    finiteness
  have hev : ∀ᶠ n in atTop, eLpNorm (fun x => a n x k) 4 volume ≤ B ^ (1 / 2 : ℝ) := by
    filter_upwards [key hu hm h3,
      key hu₁ (fun n => ((hd n).clm_apply continuous_const).aestronglyMeasurable) h4,
      key hu₂ (fun n => ((hd n).clm_apply continuous_const).aestronglyMeasurable) h5]
      with n h6 h7 h8
    have h9 : ContDiff ℝ ∞ fun x => a n x k := contDiff_pi.1 (ha n).1 k
    have h10 (x : ℝ × ℝ) : fderiv ℝ (fun x => a n x k) x =
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℂ) k).comp (fderiv ℝ (a n) x) :=
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℂ) k).hasFDerivAt).comp x
        ((ha n).1.differentiable (by simp) x).hasFDerivAt).fderiv
    have h11 : eLpNorm (fderiv ℝ fun x => a n x k) 2 volume ≤
        (1 + eLpNorm u₁ 2 volume) + (1 + eLpNorm u₂ 2 volume) := by
      refine le_trans ?_ (add_le_add h7 h8)
      refine le_trans (eLpNorm_mono_real (g := fun x => ‖fderiv ℝ (a n) x (1, 0)‖ +
        ‖fderiv ℝ (a n) x (0, 1)‖) fun x => ?_) ((eLpNorm_add_le
          ((hd n).clm_apply continuous_const).norm.aestronglyMeasurable
          ((hd n).clm_apply continuous_const).norm.aestronglyMeasurable one_le_two).trans_eq
          (by rw [eLpNorm_norm, eLpNorm_norm]))
      rw [h10]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      have h12 : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by simp
      calc ‖fderiv ℝ (a n) x v k‖ ≤ ‖fderiv ℝ (a n) x v‖ := norm_le_pi_norm _ k
        _ = ‖v.1 • fderiv ℝ (a n) x (1, 0) + v.2 • fderiv ℝ (a n) x (0, 1)‖ := by
          rw [← map_smul, ← map_smul, ← map_add, ← h12]
        _ ≤ ‖v‖ * ‖fderiv ℝ (a n) x (1, 0)‖ + ‖v‖ * ‖fderiv ℝ (a n) x (0, 1)‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul]
          · exact mul_le_mul_of_nonneg_right (norm_fst_le v) (norm_nonneg _)
          · exact mul_le_mul_of_nonneg_right (norm_snd_le v) (norm_nonneg _)
        _ = _ := by ring
    have h12 := (hC _ h9 ((ha n).2.comp_left (g := fun v : Fin d → ℂ => v k) rfl)).trans
      (mul_le_mul_right (mul_le_mul' ((eLpNorm_mono fun x => norm_le_pi_norm (a n x) k).trans h6)
        h11) _)
    calc _ = (eLpNorm (fun x => a n x k) 4 volume ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
          norm_num
      _ ≤ _ := ENNReal.rpow_le_rpow h12 (by norm_num)
  have h6 : eLpNorm (fun x => u x k) 4 volume ≤ B ^ (1 / 2 : ℝ) :=
    (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => ((continuous_apply k).comp
      (ha (ns n)).1.continuous).aestronglyMeasurable) _ (hlim.mono fun x hx =>
        ((continuous_apply k).tendsto _).comp hx)).trans
      (liminf_le_of_frequently_le' (hns.tendsto_atTop.eventually hev).frequently)
  exact h6.trans_lt (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hBt)

variable {d : ℕ} {f h : ℝ × ℝ → Fin d → ℂ} {q : ℝ≥0∞}

/-- The map `f` on the strip solves `∂f/∂s + i ∂f/∂t = h` weakly, with real values on the edges:
the integral against a test function is real, and it is zero for tests inside. -/
def IsRealWeakSolution (f h : ℝ × ℝ → Fin d → ℂ) : Prop :=
  ∀ w : ℝ × ℝ → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w →
    let e : Fin d → ℂ := ∫ x in Icc (0 : ℝ) 1 ×ˢ univ,
      (w x • h x + fderiv ℝ w x (1, 0) • f x + I • (fderiv ℝ w x (0, 1) • f x))
    (∀ k, (e k).im = 0) ∧ (tsupport w ⊆ Ioo 0 1 ×ˢ univ → e = 0)

/-- Cut off at one edge, a weak solution with real values on the edges is reflected to a map of the
plane with weak partial derivatives. -/
theorem IsRealWeakSolution.exists_reflected (H : IsRealWeakSolution f h) (hq : 2 ≤ q)
    (hq' : q ≠ ⊤) (hf : MemLp f q (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)))
    (hh : MemLp h q (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)))
    {σ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hσI : ∀ x, σ (I • x) = -(I • σ x))
    (hσ : ∀ x, σ x = x ↔ ∀ k, (x k).im = 0) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ0 : ∀ s, 2 / 3 ≤ s → χ s = 0) :
    let U := reflectEdge σ ((Icc (0 : ℝ) 1 ×ˢ univ).indicator fun x => χ x.1 • f x)
    MemLp U q volume ∧ ∃ v₁ v₂ : ℝ × ℝ → Fin d → ℂ, MemLp v₁ q volume ∧ MemLp v₂ q volume ∧
      HasWeakPartial univ (1, 0) U v₁ ∧ HasWeakPartial univ (0, 1) U v₂ := by
  intro U
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ
  have hSm : MeasurableSet S := CR.measurableSet_strip
  have hS0 : {z : ℝ × ℝ | 0 ≤ z.1} ∩ S = S := inter_eq_right.2 fun z hz => hz.1.1
  have hb {ρ : ℝ → ℝ} (hρ : Continuous ρ) {k : ℝ × ℝ → Fin d → ℂ}
      (hk : MemLp k q (volume.restrict S)) :
      MemLp (fun x => ρ x.1 • k x) q (volume.restrict S) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
      hρ.continuousOn
    refine hk.of_le_mul (c := C) ((hρ.comp continuous_fst).aestronglyMeasurable.smul hk.1) ?_
    filter_upwards [ae_restrict_mem hSm] with x hx
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC _ hx.1) (norm_nonneg _)
  let u : ℝ × ℝ → Fin d → ℂ := S.indicator fun x => χ x.1 • f x
  let g : ℝ × ℝ → Fin d → ℂ := S.indicator fun x => χ x.1 • h x + deriv χ x.1 • f x
  have hu : MemLp u q volume := (memLp_indicator_iff_restrict hSm).2 (hb hχ.continuous hf)
  have hg : MemLp g q volume := (memLp_indicator_iff_restrict hSm).2
    ((hb hχ.continuous hh).add (hb (hχ.continuous_deriv (by simp)) hf))
  have hq1 : 1 ≤ q := one_le_two.trans hq
  have hD (w : ℝ × ℝ → ℝ) (hw : ContDiff ℝ ∞ w) :
      edgeDefect (I • ContinuousLinearMap.id ℝ (Fin d → ℂ)) u g w = ∫ x in S,
        ((χ x.1 * w x) • h x + fderiv ℝ (fun x : ℝ × ℝ => χ x.1 * w x) x (1, 0) • f x +
          I • (fderiv ℝ (fun x : ℝ × ℝ => χ x.1 * w x) x (0, 1) • f x)) := by
    have h1 (x v : ℝ × ℝ) : fderiv ℝ (fun x : ℝ × ℝ => χ x.1 * w x) x v =
        χ x.1 * fderiv ℝ w x v + w x * (deriv χ x.1 * v.1) := by
      have h2 : HasFDerivAt (fun x : ℝ × ℝ => χ x.1) (deriv χ x.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)
          x := ((hχ.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt x hasFDerivAt_fst
      have h3 := (h2.mul (hw.differentiable (by simp) x).hasFDerivAt).fderiv
      rw [show (fun x : ℝ × ℝ => χ x.1 * w x) = (fun x : ℝ × ℝ => χ x.1) * w from rfl, h3]
      simp
    rw [edgeDefect, ← hS0, ← setIntegral_indicator hSm]
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases hx : x ∈ S
    · simp only [u, g, indicator_of_mem hx, h1]
      simp only [smul_apply, ContinuousLinearMap.id_apply]
      module
    · simp [u, g, indicator_of_notMem hx]
  have hχw {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ fun x : ℝ × ℝ => χ x.1 * w x :=
    (hχ.comp contDiff_fst).mul hw
  obtain ⟨C, hC, -⟩ := exists_weak_dbar_regularity hq hq' d
  obtain ⟨v₁, v₂, h1, h2, h3, h4, -⟩ := hC U (reflectEdge (-σ) g)
    (memLp_reflectEdge σ (hu.restrict _)) (memLp_reflectEdge (-σ) (hg.restrict _))
    fun w hw hwc => by
      refine integral_reflectEdge_weak_dbar (I • ContinuousLinearMap.id ℝ (Fin d → ℂ)) σ
        (fun x => by simp [hσI]) ((hu.locallyIntegrable hq1).locallyIntegrableOn _)
        ((hg.locallyIntegrable hq1).locallyIntegrableOn _) (fun w hw hwc hws => ?_)
        (fun w hw hwc => ?_) hw hwc
      · rw [hD w hw]
        refine (H _ (hχw hw) hwc.mul_left).2 fun x hx => ⟨⟨?_, ?_⟩, trivial⟩
        · exact hws (tsupport_mul_subset_right hx)
        · have h5 : tsupport (fun x : ℝ × ℝ => χ x.1) ⊆ {x | x.1 ≤ 2 / 3} :=
            closure_minimal (fun x hx => not_lt.1 fun h => hx (hχ0 _ h.le))
              (isClosed_le continuous_fst continuous_const)
          exact (h5 (tsupport_mul_subset_left hx)).trans_lt (by norm_num)
      · rw [hD w hw]
        exact (hσ _).2 (H _ (hχw hw) hwc.mul_left).1
  exact ⟨memLp_reflectEdge σ (hu.restrict _), v₁, v₂, h1, h2, h3, h4⟩

/-- The half turn of the strip. -/
theorem IsRealWeakSolution.turn (H : IsRealWeakSolution f h) :
    IsRealWeakSolution (fun x => f ((1, 0) - x)) fun x => -h ((1, 0) - x) := by
  intro w hw hwc
  have h1 (x v : ℝ × ℝ) : fderiv ℝ (fun x => w ((1, 0) - x)) x v = -fderiv ℝ w ((1, 0) - x) v := by
    have h2 := (hw.differentiable (by simp) ((1, 0) - x)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).const_sub (1, 0))
    exact (congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) h2.fderiv).trans (by simp)
  have h2 : ∫ x in Icc (0 : ℝ) 1 ×ˢ univ, (w x • -h ((1, 0) - x) +
      fderiv ℝ w x (1, 0) • f ((1, 0) - x) + I • (fderiv ℝ w x (0, 1) • f ((1, 0) - x))) =
      -∫ x in Icc (0 : ℝ) 1 ×ˢ univ, (w ((1, 0) - x) • h x +
        fderiv ℝ (fun x => w ((1, 0) - x)) x (1, 0) • f x +
        I • (fderiv ℝ (fun x => w ((1, 0) - x)) x (0, 1) • f x)) := by
    rw [← integral_neg, ← measurePreserving_strip_turn.integral_comp
      (Homeomorph.subLeft ((1, 0) : ℝ × ℝ)).measurableEmbedding]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [h1, sub_sub_cancel]
    module
  obtain ⟨h3, h4⟩ := H (fun x => w ((1, 0) - x)) (hw.comp (contDiff_const.sub contDiff_id))
    (hwc.comp_homeomorph (Homeomorph.subLeft ((1, 0) : ℝ × ℝ)))
  refine ⟨fun k => ?_, fun hws => ?_⟩
  · rw [h2, Pi.neg_apply, Complex.neg_im, h3, neg_zero]
  · rw [h2, h4 fun x hx => ?_, neg_zero]
    have h5 := hws (a := (1, 0) - x)
      ((tsupport_comp_eq_preimage w (Homeomorph.subLeft ((1, 0) : ℝ × ℝ))).subset hx)
    have h6 : 0 < 1 - x.1 ∧ 1 - x.1 < 1 := h5.1
    exact ⟨⟨by linarith [h6.2], by linarith [h6.1]⟩, trivial⟩

/-- **Cut off at one edge**, a weak solution has weak partial derivatives. -/
theorem IsRealWeakSolution.exists_weakPartials_cutoff (H : IsRealWeakSolution f h) (hq : 2 ≤ q)
    (hq' : q ≠ ⊤) (hf : MemLp f q (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)))
    (hh : MemLp h q (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ))) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ0 : ∀ s, 2 / 3 ≤ s → χ s = 0) :
    ∃ f₁ f₂ : ℝ × ℝ → Fin d → ℂ, MemLp f₁ q (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)) ∧
      MemLp f₂ q (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)) ∧
      HasWeakPartial (Icc (0 : ℝ) 1 ×ˢ univ) (1, 0) (fun x => χ x.1 • f x) f₁ ∧
      HasWeakPartial (Icc (0 : ℝ) 1 ×ˢ univ) (0, 1) (fun x => χ x.1 • f x) f₂ ∧
      (q = 2 → MemLp (fun x => χ x.1 • f x) 4 (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ))) := by
  obtain ⟨σ, -, hσI, hσ⟩ := exists_conj_pi d
  obtain ⟨h1, v₁, v₂, h2, h3, h4, h5⟩ := H.exists_reflected hq hq' hf hh hσI hσ hχ hχ0
  have h6 : reflectEdge σ ((Icc (0 : ℝ) 1 ×ˢ univ).indicator fun x => χ x.1 • f x)
      =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)] fun x => χ x.1 • f x := by
    filter_upwards [CR.ae_mem_strip] with x hx
    rw [reflectEdge, if_pos hx.1.1, indicator_of_mem hx]
  refine ⟨v₁, v₂, h2.restrict _, h3.restrict _, (h4.mono (subset_univ _)).congr h6 .rfl,
    (h5.mono (subset_univ _)).congr h6 .rfl, ?_⟩
  rintro rfl
  exact ((memLp_four_of_memLp_two h1 h2 h3 h4 h5).restrict _).ae_eq h6

/-- **Weak solutions on the strip** with real values on the edges have weak partial derivatives. -/
theorem IsRealWeakSolution.exists_weakPartials (H : IsRealWeakSolution f h) (hq : 2 ≤ q)
    (hq' : q ≠ ⊤) (hf : MemLp f q (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)))
    (hh : MemLp h q (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ))) :
    ∃ f₁ f₂ : ℝ × ℝ → Fin d → ℂ, MemLp f₁ q (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)) ∧
      MemLp f₂ q (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)) ∧
      HasWeakPartial (Icc (0 : ℝ) 1 ×ˢ univ) (1, 0) f f₁ ∧
      HasWeakPartial (Icc (0 : ℝ) 1 ×ˢ univ) (0, 1) f f₂ ∧
      (q = 2 → MemLp f 4 (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ))) := by
  let χ (s : ℝ) : ℝ := Real.smoothTransition (2 - 3 * s)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul contDiff_id))
  obtain ⟨a₁, a₂, h1, h2, h3, h4, h5⟩ := H.exists_weakPartials_cutoff hq hq' hf hh hχ fun s hs =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hmp := measurePreserving_strip_turn
  obtain ⟨b₁, b₂, g1, g2, g3, g4, g5⟩ := H.turn.exists_weakPartials_cutoff hq hq'
    (hf.comp_measurePreserving hmp) (hh.comp_measurePreserving hmp).neg
    (χ := fun s => 1 - χ (1 - s)) (contDiff_const.sub (hχ.comp (contDiff_const.sub contDiff_id)))
    fun s hs => sub_eq_zero.2 (Real.smoothTransition.one_of_one_le (by linarith)).symm
  have h6 : (fun x : ℝ × ℝ => χ x.1 • f x) + (fun x : ℝ × ℝ => (1 - χ (1 - ((1, 0) - x).1)) •
      f ((1, 0) - ((1, 0) - x))) = f := funext fun x => by
    simp [← add_smul]
  refine ⟨a₁ + fun x => -b₁ ((1, 0) - x), a₂ + fun x => -b₂ ((1, 0) - x),
    h1.add (g1.comp_measurePreserving hmp).neg, h2.add (g2.comp_measurePreserving hmp).neg, ?_, ?_,
    fun hq2 => ?_⟩
  · have := h3.add (hasWeakPartial_strip_turn g3)
    rwa [h6] at this
  · have := h4.add (hasWeakPartial_strip_turn g4)
    rwa [h6] at this
  · have := (h5 hq2).add ((g5 hq2).comp_measurePreserving hmp)
    exact h6 ▸ this

/-- Weak partial derivatives on the plane move with the map. -/
theorem hasWeakPartial_univ_sub {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {v : ℝ × ℝ} {f g : ℝ × ℝ → V} (h : HasWeakPartial univ v f g) (c : ℝ × ℝ) :
    HasWeakPartial univ v (fun x => f (x - c)) fun x => g (x - c) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := isAddHaarMeasure_volume_plane
  intro w hw hwc _
  obtain ⟨h1, h2, h3⟩ := h (fun x => w (x + c)) (hw.comp (contDiff_id.add contDiff_const))
    (hwc.comp_homeomorph (Homeomorph.addRight c)) (by simp)
  simp only [fderiv_comp_add_right, Measure.restrict_univ, IntegrableOn] at h1 h2 h3 ⊢
  have h4 := h1.comp_sub_right c
  have h5 := h2.comp_sub_right c
  simp only [sub_add_cancel] at h4 h5
  refine ⟨h4, h5, ?_⟩
  rw [← integral_sub_right_eq_self _ c, ← integral_sub_right_eq_self (fun x => _ • f x) c] at h3
  simpa only [sub_add_cancel] using h3

/-- A weak solution with real values on the edges which is continuous is real at the first edge. -/
private theorem IsRealWeakSolution.im_eq_zero_left (H : IsRealWeakSolution f h) (hq : 2 < q)
    (hq' : q ≠ ⊤) (hf : MemLp f q (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)))
    (hh : MemLp h q (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ))) {u : ℝ × ℝ → Fin d → ℂ}
    (hu : ContinuousOn u (Icc (0 : ℝ) 1 ×ˢ univ))
    (hfu : f =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)] u) (t : ℝ) (k : Fin d) :
    (u (0, t) k).im = 0 := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := isAddHaarMeasure_volume_plane
  obtain ⟨σ, -, hσI, hσ⟩ := exists_conj_pi d
  let χ (s : ℝ) : ℝ := Real.smoothTransition (2 - 3 * s)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul contDiff_id))
  have hχ1 (s : ℝ) (hs : s ≤ 1 / 3) : χ s = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  obtain ⟨h1, v₁, v₂, h2, h3, h4, h5⟩ := H.exists_reflected hq.le hq' hf hh hσI hσ hχ fun s hs =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  let c : ℝ × ℝ := (1 / 2, 0)
  have hc : MeasurePreserving (fun x : ℝ × ℝ => x - c) := measurePreserving_sub_right volume c
  obtain ⟨_, hC⟩ := exists_continuous_rep_strip (V := Fin d → ℂ) hq hq'
  obtain ⟨u', hu', h6, -⟩ := hC _ _ _ ((h1.comp_measurePreserving hc).restrict _)
    ((h2.comp_measurePreserving hc).restrict _) ((h3.comp_measurePreserving hc).restrict _)
    ((hasWeakPartial_univ_sub h4 c).mono (subset_univ _))
    ((hasWeakPartial_univ_sub h5 c).mono (subset_univ _))
  -- the values on the two sides of the edge
  have h7 : ∀ᵐ x : ℝ × ℝ, x ∈ Icc (0 : ℝ) 1 ×ˢ univ → f x = u x :=
    (ae_restrict_iff' CR.measurableSet_strip).1 hfu
  have h8 : ∀ᵐ x : ℝ × ℝ, x ∈ Icc (0 : ℝ) 1 ×ˢ univ →
      reflectEdge σ ((Icc (0 : ℝ) 1 ×ˢ univ).indicator fun x => χ x.1 • f x) (x - c) = u' x :=
    (ae_restrict_iff' CR.measurableSet_strip).1 h6
  have key {a b : ℝ} (hab : a < b) (hI : Icc a b ⊆ Icc 0 1) (h2 : (1 / 2 : ℝ) ∈ Icc a b)
      {g : ℝ × ℝ → Fin d → ℂ} (hg : ContinuousOn g (Icc a b ×ˢ univ))
      (h : ∀ᵐ x : ℝ × ℝ, x ∈ Icc a b ×ˢ univ → u' x = g x) : u' (1 / 2, t) = g (1 / 2, t) := by
    refine Measure.eqOn_of_ae_eq ((ae_restrict_iff' (measurableSet_Icc.prod .univ)).2 h)
      (hu'.mono (prod_mono hI subset_rfl)) hg ?_ ⟨h2, trivial⟩
    rw [interior_prod_eq, interior_Icc, interior_univ, closure_prod_eq, closure_Ioo hab.ne,
      closure_univ]
  have h9 : u' (1 / 2, t) = u (0, t) := by
    have h10 := key (a := 1 / 2) (b := 5 / 6) (by norm_num) (Icc_subset_Icc (by norm_num)
      (by norm_num)) (by norm_num) (g := fun x => u (x - c)) (hu.comp
        (continuous_id.sub continuous_const).continuousOn fun x hx => ⟨⟨?_, ?_⟩, trivial⟩) ?_
    · simpa [c] using h10
    · exact sub_nonneg.2 hx.1.1
    · exact (sub_le_sub_right hx.1.2 _).trans (by norm_num [c])
    · filter_upwards [h8, hc.quasiMeasurePreserving.ae h7] with x h11 h12 hx
      have h13 : 0 ≤ x.1 - 1 / 2 ∧ x.1 - 1 / 2 ≤ 1 / 3 :=
        ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
      have h14 : x - c ∈ Icc (0 : ℝ) 1 ×ˢ univ := ⟨⟨h13.1, h13.2.trans (by norm_num)⟩, trivial⟩
      rw [← h11 ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, trivial⟩, ← h12 h14, reflectEdge,
        if_pos h14.1.1, indicator_of_mem h14, hχ1 (x - c).1 h13.2, one_smul]
  have h10 : u' (1 / 2, t) = σ (u (0, t)) := by
    let R (x : ℝ × ℝ) : ℝ × ℝ := (-(x - c).1, (x - c).2)
    have h10 := key (a := 1 / 6) (b := 1 / 2) (by norm_num) (Icc_subset_Icc (by norm_num)
      (by norm_num)) (by norm_num) (g := fun x => σ (u (R x))) (σ.continuous.comp_continuousOn
        (hu.comp (by fun_prop) fun x hx => ⟨⟨?_, ?_⟩, trivial⟩)) ?_
    · simpa [R, c] using h10
    · exact neg_nonneg.2 (sub_nonpos.2 hx.1.2)
    · exact (neg_le_neg (sub_le_sub_right hx.1.1 _)).trans (by norm_num [c])
    · filter_upwards [h8, (measurePreserving_negFst.comp hc).quasiMeasurePreserving.ae h7,
        hc.quasiMeasurePreserving.ae ae_fst_ne_zero] with x h11 h12 h13 hx
      have h14 : x.1 - 1 / 2 < 0 ∧ -(x.1 - 1 / 2) ≤ 1 / 3 :=
        ⟨lt_of_le_of_ne (by linarith [hx.1.2]) h13, by linarith [hx.1.1]⟩
      have h15 : R x ∈ Icc (0 : ℝ) 1 ×ˢ univ :=
        ⟨⟨neg_nonneg.2 h14.1.le, h14.2.trans (by norm_num)⟩, trivial⟩
      have h16 : f (R x) = u (R x) := h12 h15
      rw [← h11 ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, trivial⟩, reflectEdge,
        if_neg (show ¬0 ≤ (x - c).1 from h14.1.not_ge), ← h16]
      refine congrArg σ ((indicator_of_mem h15 _).trans ?_)
      rw [hχ1 (R x).1 h14.2, one_smul]
  exact (hσ _).1 (h10.symm.trans h9) k

/-- **Real values on the edges**, for a weak solution that is continuous up to them. -/
theorem IsRealWeakSolution.im_eq_zero (H : IsRealWeakSolution f h) (hq : 2 < q) (hq' : q ≠ ⊤)
    (hf : MemLp f q (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)))
    (hh : MemLp h q (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ))) {u : ℝ × ℝ → Fin d → ℂ}
    (hu : ContinuousOn u (Icc (0 : ℝ) 1 ×ˢ univ))
    (hfu : f =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)] u) (t : ℝ) (k : Fin d) :
    (u (0, t) k).im = 0 ∧ (u (1, t) k).im = 0 := by
  refine ⟨H.im_eq_zero_left hq hq' hf hh hu hfu t k, ?_⟩
  have hmp := measurePreserving_strip_turn
  have h1 := H.turn.im_eq_zero_left hq hq' (hf.comp_measurePreserving hmp)
    (hh.comp_measurePreserving hmp).neg (u := fun x => u ((1, 0) - x)) (hu.comp
      (continuous_const.sub continuous_id).continuousOn fun x hx =>
        ⟨⟨sub_nonneg.2 hx.1.2, sub_le_self _ hx.1.1⟩, trivial⟩)
    (hmp.quasiMeasurePreserving.ae_eq_comp hfu) (-t) k
  simpa using h1

end FloerAnalysis.LP
