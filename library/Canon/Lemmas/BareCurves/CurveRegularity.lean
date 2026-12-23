/-
Curves with one derivative are smooth, up to the boundary.
-/
import Canon.Lemmas.Analysis.HolderDbar.Curves
import Canon.Lemmas.BareCurves.EquationCharts
import Canon.Lemmas.BareCurves.NearStandard
import Canon.Lemmas.FloerAnalysis.GLUA.InteriorSmooth
import Canon.Lemmas.FloerAnalysis.LP.SobolevBasic
import Canon.Lemmas.FloerAnalysis.REG.EdgeRegularity

/-!
# Smoothness of curves on a half-plane

A continuously differentiable curve on the plane, or on the closed upper half-plane with real
boundary values, is smooth.

## Main result

* `BareCurves.contDiffOn_of_equation`
-/

open Complex FloerAnalysis HolderDbar MeasureTheory Metric Set Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {H : Set ℂ} {J : Along → Along →L[ℝ] Along} {U : Set Along} {V : ℂ → Along}

/-- A curve is smooth at interior points. -/
theorem contDiffOn_interior_of_equation (hU : IsOpen U) (hJ : ContDiffOn ℝ ∞ J U)
    (hJ2 : ∀ x ∈ U, ∀ y, J x (J x y) = -y) (hV : ContDiffOn ℝ 1 V (interior H))
    (hm : MapsTo V (interior H) U)
    (he : ∀ z ∈ interior H, fderiv ℝ V z I = J (V z) (fderiv ℝ V z 1)) :
    ContDiffOn ℝ ∞ V (interior H) := by
  let c : (ℝ × ℝ) ≃L[ℝ] ℂ := ContinuousLinearEquiv.equivOfInverse edgeNumber
    (imCLM.prod (-reCLM)) (fun z => by rw [edgeNumber_apply]; simp)
    (fun z => by rw [edgeNumber_apply]; simp)
  have hc (z : ℝ × ℝ) : c z = ⟨-z.2, z.1⟩ := edgeNumber_apply z
  have hO : IsOpen (c ⁻¹' interior H) := isOpen_interior.preimage c.continuous
  have hu : ContDiffOn ℝ 1 (V ∘ c) (c ⁻¹' interior H) :=
    hV.comp c.contDiff.contDiffOn fun z hz => hz
  have hd {z : ℝ × ℝ} (hz : z ∈ c ⁻¹' interior H) (w : ℝ × ℝ) :
      fderiv ℝ (V ∘ c) z w = fderiv ℝ V (c z) (c w) := by
    rw [fderiv_comp z ((hV.differentiableOn one_ne_zero).differentiableAt
      (isOpen_interior.mem_nhds hz)) c.differentiableAt, c.fderiv]
    rfl
  have hcd (w : ℝ × ℝ) : ContinuousOn (fun z => fderiv ℝ (V ∘ c) z w) (c ⁻¹' interior H) :=
    (hu.continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply continuousOn_const
  have hL (w : ℝ × ℝ) (K : Set (ℝ × ℝ)) (hK : K ⊆ c ⁻¹' interior H) (hKc : IsCompact K) :
      MemLp (fun z => fderiv ℝ (V ∘ c) z w) 3 (volume.restrict K) := by
    obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn ((hcd w).mono hK)
    have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hKc.measure_lt_top.ne
    exact MemLp.of_bound (((hcd w).mono hK).aestronglyMeasurable hKc.measurableSet) M
      ((ae_restrict_mem hKc.measurableSet).mono fun z hz => hM z hz)
  have hw (w : ℝ × ℝ) : HasWeakPartial (c ⁻¹' interior H) w (V ∘ c)
      fun z => fderiv ℝ (V ∘ c) z w :=
    hasWeakPartial_fderiv (by rwa [hO.interior_eq])
  have h := (contDiffOn_of_weak_quasilinear (p := 3) (by norm_num) (by norm_num) hO
    (isOpen_univ.prod hU) (A := fun q => J q.2) (B := fun _ => 0)
    (hJ.comp contDiff_snd.contDiffOn fun q hq => hq.2) contDiffOn_const (fun q hq => hJ2 _ hq.2)
    hu.continuousOn (fun z hz => ⟨mem_univ _, hm hz⟩) (hL _) (hL _) (hw (1, 0)) (hw (0, 1))
    ((ae_restrict_mem hO.measurableSet).mono fun z hz => ?_)).1
  · have h1 : ContDiffOn ℝ ∞ ((V ∘ c) ∘ c.symm) (interior H) :=
      h.comp c.symm.contDiff.contDiffOn fun z hz => by
        rwa [mem_preimage, c.apply_symm_apply]
    exact h1.congr fun z _ => by simp
  · have h1 : c (1, 0) = I := by rw [hc]; apply Complex.ext <;> simp
    have h2 : c (0, 1) = -1 := by rw [hc]; apply Complex.ext <;> simp
    rw [hd hz, hd hz, h1, h2, map_neg, map_neg, he _ hz]
    exact add_neg_cancel _

/-- **Curves with one derivative are smooth**, up to the boundary. -/
theorem contDiffOn_of_equation (hH : IsHalf H) (hU : IsOpen U) (hJ : ContDiffOn ℝ ∞ J U)
    (hJ2 : ∀ x ∈ U, ∀ y, J x (J x y) = -y) (hJi : ∀ z ∈ H, ∀ y, ‖J (V z) y - I • y‖ ≤ 1 / 2 * ‖y‖)
    (hV : ContDiffOn ℝ 1 V H) (hm : MapsTo V H U)
    (he : ∀ z ∈ H, fderivWithin ℝ V H z I = J (V z) (fderivWithin ℝ V H z 1))
    (hb : ∀ z ∈ frontier H, star (V z) = V z) : ContDiffOn ℝ ∞ V H := by
  have hi : ContDiffOn ℝ ∞ V (interior H) := by
    refine contDiffOn_interior_of_equation hU hJ hJ2 (hV.mono interior_subset)
      (hm.mono_left interior_subset) fun z hz => ?_
    rw [← fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hz)]
    exact he z (interior_subset hz)
  rcases hH with rfl | rfl
  · rwa [interior_univ] at hi
  intro z hz
  by_cases hz0 : z ∈ interior {z : ℂ | 0 ≤ z.im}
  · exact (hi.contDiffAt (isOpen_interior.mem_nhds hz0)).contDiffWithinAt
  have hz1 : z.im = 0 := by
    rw [interior_setOfPred_le_im] at hz0
    exact le_antisymm (not_lt.1 hz0) hz
  let P : Along →L[ℝ] Along :=
    ContinuousLinearMap.id ℝ Along - (starL' ℝ : Along ≃L[ℝ] Along).toContinuousLinearMap
  have hP (x : Along) : P x = x - star x := rfl
  let u : ℝ × ℝ → Along := fun q => V (z + edgeNumber q)
  have hre (q : ℝ × ℝ) : (z + edgeNumber q).im = q.1 := by
    rw [edgeNumber_apply, add_im, hz1, zero_add]
  have hinj (x : Along) (h1 : P x = 0) (h2 : P (J (u (0, 0)) x) = 0) : x = 0 := by
    have hu0 : u (0, 0) = V z := by
      show V (z + edgeNumber 0) = V z
      rw [map_zero, add_zero]
    rw [hu0, hP] at h2
    rw [hP] at h1
    have h3 : J (V z) x - I • x - star (J (V z) x - I • x) = (-2 : ℝ) • I • x := by
      rw [star_sub, star_smul, (sub_eq_zero.1 h1).symm, (sub_eq_zero.1 h2).symm, Complex.star_def,
        conj_I]
      module
    have h4 := norm_sub_le (J (V z) x - I • x) (star (J (V z) x - I • x))
    rw [h3, norm_star, norm_smul, norm_smul, norm_I, one_mul] at h4
    norm_num at h4
    exact norm_le_zero_iff.1 (by linarith [hJi z hz x])
  have hrect {q : ℝ × ℝ} (hq : q ∈ closedRect 1 1) : z + edgeNumber q ∈ {z : ℂ | 0 ≤ z.im} :=
    (hq.1.1.trans_eq (hre q).symm :)
  have hrect' {q : ℝ × ℝ} (hq : q ∈ openRect 1 1) :
      z + edgeNumber q ∈ interior {z : ℂ | 0 ≤ z.im} := by
    rw [interior_setOfPred_le_im]
    exact (hq.1.1.trans_eq (hre q).symm :)
  have huc : ContinuousOn u (closedRect 1 1) :=
    hV.continuousOn.comp (by fun_prop) fun q hq => hrect hq
  have hus : ContDiffOn ℝ ∞ u (openRect 1 1) :=
    hi.comp (contDiff_const.add edgeNumber.contDiff).contDiffOn fun q hq => hrect' hq
  have hue (q : ℝ × ℝ) (hq : q ∈ openRect 1 1) :
      dirDeriv (1, 0) u q + J (u q) (dirDeriv (0, 1) u q) = 0 := by
    have h1 := hrect' hq
    have h2 : HasFDerivAt u ((fderivWithin ℝ V {z : ℂ | 0 ≤ z.im} (z + edgeNumber q)).comp
        edgeNumber) q := by
      have h3 := ((hV.differentiableOn one_ne_zero).hasFDerivAt
        (mem_interior_iff_mem_nhds.1 h1)).comp q (edgeNumber.hasFDerivAt.const_add z)
      rwa [← fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 h1)] at h3
    have h3 : edgeNumber (1, 0) = I := by rw [edgeNumber_apply]; apply Complex.ext <;> simp
    have h4 : edgeNumber (0, 1) = -1 := by rw [edgeNumber_apply]; apply Complex.ext <;> simp
    rw [dirDeriv, dirDeriv, h2.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, h3, h4, map_neg, map_neg, he _ (interior_subset h1)]
    exact add_neg_cancel _
  have hub (t : ℝ) (_ : t ∈ Icc (-1 : ℝ) 1) : P (u (0, t)) = 0 := by
    refine sub_eq_zero.2 (hb _ ?_).symm
    rw [frontier_setOfPred_le_im]
    exact hre (0, t)
  obtain ⟨r, hr, h⟩ := exists_contDiffOn_closedRect (P := P) hU one_pos one_pos
    (A := fun q => J q.2) (B := fun _ => 0) (u := u)
    (hJ.comp contDiff_snd.contDiffOn fun q hq => hq.2) contDiffOn_const (fun q hq => hJ2 _ hq.2)
    hinj huc (fun q hq => hm (hrect hq)) hus hue hub
  let L : ℂ → ℝ × ℝ := fun ζ => ((ζ - z).im, -(ζ - z).re)
  have hLc : ContDiff ℝ ∞ L := (imCLM.contDiff.comp (contDiff_id.sub contDiff_const)).prodMk
    (reCLM.contDiff.comp (contDiff_id.sub contDiff_const)).neg
  have hL0 : L z = 0 := by simp [L]
  have hLu (ζ : ℂ) : V ζ = u (L ζ) := by
    have h1 : edgeNumber (L ζ) = ζ - z := by
      rw [edgeNumber_apply]
      apply Complex.ext <;> simp [L]
    simp only [u]
    rw [h1, add_sub_cancel]
  have hN : L ⁻¹' closedRect r r ∈ 𝓝[{z : ℂ | 0 ≤ z.im}] z := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds z hr)] with ζ hζ hζr
    rw [mem_ball_iff_norm] at hζr
    have h1 := (abs_im_le_norm (ζ - z)).trans hζr.le
    have h2 := abs_le.1 ((abs_re_le_norm (ζ - z)).trans hζr.le)
    refine ⟨⟨?_, (le_abs_self _).trans h1⟩, by linarith [h2.2], by linarith [h2.1]⟩
    show 0 ≤ (ζ - z).im
    rwa [sub_im, hz1, sub_zero]
  have h0 : L z ∈ closedRect r r := by
    rw [hL0]
    exact ⟨⟨le_rfl, hr.le⟩, neg_nonpos.2 hr.le, hr.le⟩
  exact (ContDiffWithinAt.comp_of_preimage_mem_nhdsWithin (t := closedRect r r) _ (h _ h0)
    hLc.contDiffWithinAt hN).congr (fun ζ _ => hLu ζ) (hLu z)

end BareCurves
