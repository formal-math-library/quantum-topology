/-
The coordinate at the origin in the coordinates of the middle corner, far out at that end.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Fold
import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.EndFactors
import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.SectionEmbedding
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.EndComposition
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedChartFamilies

/-!
# The coordinate at the origin, far out at the middle corner

The coordinate at the origin and that of the middle corner differ by a translation in time up to
a term that decays with all derivatives.  So a field that tends with its derivative to a function
of the place across in one of them does so in the other.

## Main results

* `FarFloer.Signs.exists_endLimit_sideCoordinate`: the translation.
* `FarFloer.Signs.tendsto_comp_sideCoordinate`: fields read in the coordinate at the origin.
-/

open scoped ContDiff Topology Real
open Set Filter Complex HeegaardFloer
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation
open FarFloer.ContactIndependence (halfPlanePoint)

noncomputable section

namespace FarFloer.Signs

/-- The difference of the two coordinates as a function of the inverse of the half plane point. -/
theorem holoMap_sideCoordinate_eq (y : ℝ × ℝ) :
    holoMap sideCoordinate y =
      y + equivRealProdCLM (log (2 - (halfPlanePoint y)⁻¹) / (π * I)) := by
  rw [← cexp_neg_eq_inv, holoMap, sideCoordinate, map_add, ContinuousLinearEquiv.apply_symm_apply]

/-- The function of the inverse is smooth in the disc. -/
theorem contDiffOn_log_two_sub :
    ContDiffOn ℝ ∞ (fun z : ℂ => equivRealProdCLM (log (2 - z) / (π * I))) (Metric.ball 0 1) := by
  intro z hz
  have hre : 0 < (2 - z).re := by
    have h1 := (le_abs_self z.re).trans (abs_re_le_norm z)
    rw [mem_ball_zero_iff] at hz
    simp only [sub_re, re_ofNat]
    linarith
  refine (equivRealProdCLM.toContinuousLinearMap.contDiff.contDiffAt.comp z ?_).contDiffWithinAt
  exact (((Complex.contDiffAt_log (Or.inl hre) (n := ∞)).restrict_scalars ℝ).comp z
    (contDiffAt_const.sub contDiffAt_id)).div_const _

/-- Before time zero the inverse of the half plane point is in the disc. -/
theorem inv_halfPlanePoint_mem_ball {y : ℝ × ℝ} (hy : y.2 < 0) :
    (halfPlanePoint y)⁻¹ ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_inv]
  exact inv_lt_one_of_one_lt₀ (ContactIndependence.one_lt_norm_halfPlanePoint hy)

/-- The change of coordinates is smooth before time zero. -/
theorem contDiffOn_sideCoordinate :
    ContDiffOn ℝ ∞ (holoMap sideCoordinate) {y : ℝ × ℝ | y.2 < 0} := by
  refine (contDiffOn_id.add (contDiffOn_log_two_sub.comp
    (contDiff_halfPlanePoint.inv fun y => Complex.exp_ne_zero _).contDiffOn
    fun y hy => inv_halfPlanePoint_mem_ball hy)).congr fun y _ => holoMap_sideCoordinate_eq y

/-- **The translation.**  Far out the coordinate at the origin is that of the middle corner moved
in time by a constant, up to a term that decays with all derivatives. -/
theorem exists_endLimit_sideCoordinate : ∃ a : ℝ × ℝ, a.1 = 0 ∧
    EndLimit (fun y => holoMap sideCoordinate y - y) (fun _ => a) (-1) := by
  refine ⟨equivRealProdCLM (log (2 - (0 : ℂ)) / (π * I)), ?_, ?_⟩
  · show (log (2 - (0 : ℂ)) / (π * I)).re = 0
    rw [sub_zero, Complex.div_re, Complex.log_im,
      show Complex.arg 2 = 0 by simp]
    simp
  · refine (endLimit_inv_halfPlanePoint.comp
      (Φ := fun a : ℝ × ℂ => equivRealProdCLM (log (2 - a.2) / (π * I)))
      (isOpen_univ.prod Metric.isOpen_ball)
      (contDiffOn_log_two_sub.comp contDiff_snd.contDiffOn fun a ha => ha.2.2)
      fun s _ => ⟨mem_univ _, Metric.mem_ball_self one_pos⟩).congr (T₀ := 0) fun y _ _ => ?_
    rw [holoMap_sideCoordinate_eq, add_sub_cancel_left]

/-- The change of coordinates keeps the filters of the middle end. -/
theorem tendsto_sideCoordinate_endFilter {τ₀ s₀ : ℝ} (hs : s₀ ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun q : ℝ × ℝ × ℝ => (q.1, holoMap sideCoordinate q.2))
      (Gauge.endFilter τ₀ s₀ atBot) (Gauge.endFilter τ₀ s₀ atBot) := by
  obtain ⟨a, ha, h⟩ := exists_endLimit_sideCoordinate
  have hneg : Tendsto (fun t : ℝ => (((-1 : ℤˣ) : ℤ) : ℝ) * t) atBot atTop :=
    tendsto_neg_atBot_atTop.congr fun t => by simp
  have hd := h.tendsto hneg (τ₀ := τ₀) hs
  have hmem := Punctured.eventually_end (τ := τ₀) (s := s₀) (l := atBot) (Iio_mem_atBot (0 : ℝ))
  refine tendsto_fst.prodMk ((tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩).prodMk ?_)
  · have h1 := (continuous_fst.tendsto a).comp hd
    have hsn : Tendsto (fun q : ℝ × ℝ × ℝ => q.2.1) (Gauge.endFilter τ₀ s₀ atBot) (𝓝 s₀) :=
      (tendsto_fst.comp tendsto_snd).mono_right nhdsWithin_le_nhds
    rw [ha] at h1
    show Tendsto (fun q : ℝ × ℝ × ℝ => (holoMap sideCoordinate q.2).1)
      (Gauge.endFilter τ₀ s₀ atBot) (𝓝 s₀)
    simpa [Function.comp_def] using hsn.add h1
  · filter_upwards [hmem] with q hq
    exact (sideCoordinate_spec (y := q.2) ⟨hq.2.1, mem_univ _⟩ hq.2.2).1.1
  · refine tendsto_atBot_mono' _ ?_ (tendsto_snd.comp tendsto_snd)
    filter_upwards [hmem] with q hq
    exact (sideCoordinate_spec (y := q.2) ⟨hq.2.1, mem_univ _⟩ hq.2.2).2.1

/-- The derivative of the change of coordinates tends to the identity. -/
theorem tendsto_fderivWithin_sideCoordinate {τ₀ s₀ : ℝ} (hs : s₀ ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun q : ℝ × ℝ × ℝ => fderivWithin ℝ (holoMap sideCoordinate) strip q.2)
      (Gauge.endFilter τ₀ s₀ atBot) (𝓝 (ContinuousLinearMap.id ℝ (ℝ × ℝ))) := by
  obtain ⟨a, -, h⟩ := exists_endLimit_sideCoordinate
  have hneg : Tendsto (fun t : ℝ => (((-1 : ℤˣ) : ℤ) : ℝ) * t) atBot atTop :=
    tendsto_neg_atBot_atTop.congr fun t => by simp
  have hd := h.tendsto_fderivWithin hneg (τ₀ := τ₀) hs
  rw [derivWithin_fun_const, show (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
    ((0 : ℝ → ℝ × ℝ) s₀) = 0 from ContinuousLinearMap.ext fun v => by simp] at hd
  have h2 := hd.const_add (ContinuousLinearMap.id ℝ (ℝ × ℝ))
  rw [add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [Punctured.eventually_end (τ := τ₀) (s := s₀) (l := atBot)
    (Iio_mem_atBot (0 : ℝ))] with q hq
  have hu := TR.uniqueDiffOn_strip q.2 ⟨hq.2.1, mem_univ _⟩
  have hdiff : DifferentiableWithinAt ℝ (holoMap sideCoordinate) strip q.2 :=
    ((contDiffOn_sideCoordinate.contDiffAt
      ((isOpen_lt continuous_snd continuous_const).mem_nhds hq.2.2)).differentiableAt
        (by simp)).differentiableWithinAt
  rw [fderivWithin_fun_sub hu hdiff differentiableWithinAt_fun_id, fderivWithin_fun_id hu]
  abel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Fields in the coordinate at the origin.**  A smooth field that tends with its derivative at
the middle end to a function of the place across does so read in the coordinate at the origin. -/
theorem tendsto_comp_sideCoordinate {f : ℝ × ℝ → E} {l : ℝ → E} (hf : ContDiffOn ℝ ∞ f strip)
    {τ₀ s₀ : ℝ} (hs : s₀ ∈ Icc (0 : ℝ) 1)
    (hv : Tendsto (fun q : ℝ × ℝ × ℝ => f q.2) (Gauge.endFilter τ₀ s₀ atBot) (𝓝 (l s₀)))
    (hd : Tendsto (fun q : ℝ × ℝ × ℝ => fderivWithin ℝ f strip q.2) (Gauge.endFilter τ₀ s₀ atBot)
      (𝓝 ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (derivWithin l (Icc 0 1) s₀)))) :
    ContDiffOn ℝ ∞ (fun w => f (holoMap sideCoordinate (cornerFold w))) strip ∧
      Tendsto (fun q : ℝ × ℝ × ℝ => f (holoMap sideCoordinate (cornerFold q.2)))
        (Gauge.endFilter τ₀ s₀ atBot) (𝓝 (l s₀)) ∧
      Tendsto (fun q : ℝ × ℝ × ℝ =>
          fderivWithin ℝ (fun w => f (holoMap sideCoordinate (cornerFold w))) strip q.2)
        (Gauge.endFilter τ₀ s₀ atBot)
        (𝓝 ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (derivWithin l (Icc 0 1) s₀))) := by
  have hc : ContDiff ℝ ∞ cornerFold := contDiff_fst.prodMk ((contDiff_foldTime 1).comp contDiff_snd)
  have hmem := Punctured.eventually_end (τ := τ₀) (s := s₀) (l := atBot) (Iio_mem_atBot (-2 : ℝ))
  have hev : ∀ p : ℝ × ℝ, p.2 < -2 → (fun w => f (holoMap sideCoordinate (cornerFold w)))
      =ᶠ[𝓝[strip] p] fun w => f (holoMap sideCoordinate w) := fun p hp => by
    filter_upwards [nhdsWithin_le_nhds
      ((isOpen_lt continuous_snd continuous_const).mem_nhds hp)] with w hw
    simp [cornerFold, foldTime_of_le one_pos
      (show w.2 ≤ -(2 * 1) by linarith [show w.2 < -2 from hw])]
  have hT := tendsto_sideCoordinate_endFilter (τ₀ := τ₀) hs
  refine ⟨hf.comp (contDiffOn_sideCoordinate.comp hc.contDiffOn fun w hw => (cornerFold_mem hw).2)
      fun w hw => (sideCoordinate_spec (cornerFold_mem hw).1 (cornerFold_mem hw).2).1,
    (hv.comp hT).congr' ?_, ?_⟩
  · filter_upwards [hmem] with q hq
    exact (hev q.2 hq.2.2).eq_of_nhdsWithin ⟨hq.2.1, mem_univ _⟩ |>.symm
  · have h2 := (isBoundedBilinearMap_comp.continuous.tendsto
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (derivWithin l (Icc 0 1) s₀),
        ContinuousLinearMap.id ℝ (ℝ × ℝ))).comp
      ((hd.comp hT).prodMk_nhds (tendsto_fderivWithin_sideCoordinate (τ₀ := τ₀) hs))
    rw [show ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (derivWithin l (Icc 0 1) s₀)).comp
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) = _ from ContinuousLinearMap.comp_id _] at h2
    refine h2.congr' ?_
    filter_upwards [hmem] with q hq
    have hqs : q.2 ∈ strip := ⟨hq.2.1, mem_univ _⟩
    have hq0 : q.2.2 < 0 := lt_trans hq.2.2 (by norm_num)
    have hd1 : DifferentiableWithinAt ℝ (holoMap sideCoordinate) (strip ∩ {w | w.2 < 0}) q.2 :=
      ((contDiffOn_sideCoordinate.mono inter_subset_right) q.2 ⟨hqs, hq0⟩).differentiableWithinAt
        (by simp)
    have hnhds : {w : ℝ × ℝ | w.2 < 0} ∈ 𝓝 q.2 :=
      (isOpen_lt continuous_snd continuous_const).mem_nhds hq0
    rw [(hev q.2 hq.2.2).fderivWithin_eq_of_mem hqs,
      ← fderivWithin_inter hnhds (f := fun w => f (holoMap sideCoordinate w))]
    symm
    show fderivWithin ℝ (f ∘ holoMap sideCoordinate) (strip ∩ {w | w.2 < 0}) q.2 = _
    rw [fderivWithin_comp q.2
      ((hf _ (sideCoordinate_spec hqs hq0).1).differentiableWithinAt (by simp)) hd1
      (fun w hw => (sideCoordinate_spec hw.1 hw.2).1)
      ((uniqueDiffWithinAt_inter hnhds).2 (TR.uniqueDiffOn_strip q.2 hqs)),
      fderivWithin_inter hnhds]
    rfl

end FarFloer.Signs
