/-
Curves crossing once topologically made transverse by isotopies.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.Transitivity
import Canon.Lemmas.Surface.CrossOnce
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.BandClass
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandDisplacements
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CurveIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Height
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.LineDisplacement
import Canon.Surface.HumphriesSystem

/-!
# Smooth curves crossing once made transverse

Two smooth simple closed curves of an oriented surface which cross once topologically may be
tangent at their common point.  Read in a band about the first, the second then passes from one
side of the core to the other, so a small wave of the core against the direction of the passage,
supported in a small box, makes the crossing transverse and creates no new common point.  Done
pair by pair this turns a system of curves meeting in the pattern of a forest, such as that of
Humphries, into a transverse one, each curve moved by an isotopy, so that no twist class changes.

## Main results

* `Surface.Transversality.crossOnce_of_isTransverse`: transverse curves with one common point
  cross once.
* `Surface.Transversality.exists_isTransverse_system`: the transverse system.
* `Surface.Transversality.twistClass_eq_of_isIsotopicToIdIn`: isotopies keep twist classes.
* `Surface.IsHumphriesSystem.exists_isTransverse`: the case of Humphries' curves.
-/

noncomputable section

open Set Function Filter Topology Canon
open scoped Manifold ContDiff

namespace Surface.Transversality

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-! ### Reading a curve in a band -/

/-- The differential of a band at the origin. -/
def bandDiff (e : ℝ × ℝ → F) : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (0, 0)

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The differential of a band at the origin is bijective. -/
theorem bijective_bandDiff {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e) :
    Bijective (bandDiff e) :=
  he.bijective_mfderiv (0, 0)

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The velocity of a curve which near a parameter is a band composed with a path of the strip. -/
theorem velocity_eq_bandDiff {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e)
    {b : SimpleClosedCurve (𝓡 2) F} {t₀ : ℝ} {z : ℝ → ℝ × ℝ} {v : ℝ × ℝ} (hz0 : z 0 = (0, 0))
    (hz : HasDerivAt z v 0) (hev : ∀ᶠ t in 𝓝 0, e (z t) = b (t₀ + t)) :
    b.velocity t₀ = bandDiff e v := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 2) (fun t => b (t₀ + t)) 0
      ((mfderiv 𝓘(ℝ, ℝ) (𝓡 2) b.toFun (t₀ + 0)).comp (ContinuousLinearMap.id ℝ ℝ)) :=
    (b.contMDiff_toFun.mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : ℝ)
      (hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id (0 : ℝ)).const_add t₀))
  have h2 := ((he.contMDiff.mdifferentiableAt (by simp) (x := z 0)).hasMFDerivAt.comp (0 : ℝ)
    (hasMFDerivAt_iff_hasFDerivAt.2 hz.hasFDerivAt)).congr_of_eventuallyEq
      (hev.mono fun t ht => ht.symm)
  have h3 := DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) (1 : ℝ)
  rw [add_zero, hz0] at h3
  refine h3.trans (congrArg (bandDiff e) ?_)
  exact one_smul ℝ v


/-- An injective function through the origin takes values of opposite signs at the ends of a
small interval about it. -/
theorem exists_mul_neg_of_injOn {y : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hy : ContinuousOn y (Icc (-r) r)) (hinj : InjOn y (Icc (-r) r)) (h0 : y 0 = 0) :
    ∀ t ∈ Ioc 0 r, ∀ t' ∈ Ico (-r) 0, y t * y t' < 0 := by
  intro t ht t' ht'
  have m0 : (0 : ℝ) ∈ Icc (-r) r := ⟨neg_nonpos.2 hr.le, hr.le⟩
  have mt : t ∈ Icc (-r) r := ⟨neg_le_iff_add_nonneg.2 (add_nonneg ht.1.le hr.le), ht.2⟩
  have mt' : t' ∈ Icc (-r) r := ⟨ht'.1, ht'.2.le.trans hr.le⟩
  rcases hy.strictMonoOn_of_injOn_Icc' (neg_le_self hr.le) hinj with h | h
  · have h1 := h m0 mt ht.1
    have h2 := h mt' m0 ht'.2
    rw [h0] at h1 h2
    exact mul_neg_of_pos_of_neg h1 h2
  · have h1 := h m0 mt ht.1
    have h2 := h mt' m0 ht'.2
    rw [h0] at h1 h2
    exact mul_neg_of_neg_of_pos h1 h2

section Band

variable {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e)
include he

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A curve through a point of a band has a smooth lift to the strip near that parameter. -/
theorem exists_lift_curve (b : SimpleClosedCurve (𝓡 2) F) {t₀ : ℝ} (hb : b t₀ = e (0, 0)) :
    ∃ z : ℝ → ℝ × ℝ, ContDiffAt ℝ ∞ z 0 ∧ z 0 = (0, 0) ∧ deriv z 0 ≠ 0 ∧
      (∀ᶠ t in 𝓝 0, e (z t) = b (t₀ + t)) ∧
      b.velocity t₀ = bandDiff e (deriv z 0) := by
  have hl := he.isLocalDiffeomorph ((0, 0) : ℝ × ℝ)
  set z : ℝ → ℝ × ℝ := fun t => hl.localInverse (b (t₀ + t)) with hz
  have hb0 : b (t₀ + 0) = e (0, 0) := by rw [add_zero, hb]
  have hz0 : z 0 = (0, 0) := by
    rw [hz]
    simp only [hb0]
    exact hl.localInverse_left_inv hl.localInverse_mem_target
  have hsm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ fun t => b (t₀ + t) :=
    b.contMDiff_toFun.comp (contDiff_const.add contDiff_id).contMDiff
  have hd : ContDiffAt ℝ ∞ z 0 := contMDiffAt_iff_contDiffAt.1
    (ContMDiffAt.comp_of_eq (f := fun t => b (t₀ + t)) hl.localInverse_contMDiffAt (hsm 0) hb0)
  have hev : ∀ᶠ t in 𝓝 0, e (z t) = b (t₀ + t) := by
    filter_upwards [(hsm 0).continuousAt.eventually
      (hl.localInverse.open_source.mem_nhds (by
        change b (t₀ + 0) ∈ hl.localInverse.source
        rw [hb0]
        exact hl.localInverse_mem_source))] with t ht
    exact hl.localInverse_right_inv ht
  have hvel : b.velocity t₀ = bandDiff e (deriv z 0) :=
    velocity_eq_bandDiff he hz0 (hd.differentiableAt (by simp)).hasDerivAt hev
  refine ⟨z, hd, hz0, fun h => b.immersion t₀ ?_, hev, hvel⟩
  have h4 : b.velocity t₀ = 0 := by rw [hvel, h, map_zero]
  exact h4

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- Where a curve crosses the core of a band once, its height changes sign. -/
theorem exists_height_mul_neg {b : SimpleClosedCurve (𝓡 2) F} {t₀ : ℝ} (hb : b t₀ = e (0, 0))
    (h : Surface.CrossOnce (he.parallel 0).range b.range) :
    ∃ r > 0, ∀ t ∈ Ioo 0 r, ∀ t' ∈ Ioo (-r) 0,
      bandHeight e (b (t₀ + t)) * bandHeight e (b (t₀ + t')) < 0 := by
  have hp : e (0, 0) ∈ (he.parallel 0).range ∩ b.range :=
    ⟨⟨0, rfl⟩, ⟨t₀, hb⟩⟩
  obtain ⟨φ, hφ, hab, ha, hb', hφe⟩ := h.exists_chart_subset he.isOpen_range
    (inter_subset_left.trans fun x hx => (he.mem_range_parallel_iff.1 hx).1)
  have hφ0 : φ (0, 0) = e (0, 0) := (mem_singleton_iff.1 (hab ▸ hp)).symm
  -- the height in the chart vanishes on the horizontal axis only
  set H : ℝ × ℝ → ℝ := fun q => bandHeight e (φ q) with hH
  have hHc : Continuous H := continuous_iff_continuousAt.2 fun q => by
    obtain ⟨q', hq'⟩ := hφe (mem_range_self q)
    exact (hq' ▸ (he.contMDiffAt_bandHeight q').continuousAt).comp hφ.continuous.continuousAt
  have hH0 : ∀ q, H q = 0 ↔ q.2 = 0 := fun q => by
    have h1 : φ q ∈ (he.parallel 0).range ↔ q.2 = 0 := by
      change q ∈ φ ⁻¹' (he.parallel 0).range ↔ _
      rw [ha]
      rfl
    rw [← h1, he.mem_range_parallel_iff]
    exact (and_iff_right (hφe (mem_range_self q))).symm
  -- on each half plane it has one sign
  have key : ∀ σ : ℝ, σ ≠ 0 → ∀ p q : ℝ × ℝ, 0 < σ * p.2 → 0 < σ * q.2 →
      0 < H p * H q := by
    intro σ hσ p q hp hq
    have hpne : H p ≠ 0 := fun h0 => by simp [(hH0 p).1 h0] at hp
    have := snd_pos_of_snd_ne_zero (φ := fun r : ℝ × ℝ => (r.1, H p * H (r.1, r.2 / σ)))
      (by fun_prop) (fun r hr => mul_ne_zero hpne fun h0 => hr (by
        simpa [hσ] using (hH0 _).1 h0))
      (p := (p.1, σ * p.2)) (q := (q.1, σ * q.2)) hp hq
      (by simpa [mul_div_cancel_left₀ _ hσ] using mul_self_pos.2 hpne)
    simpa [mul_div_cancel_left₀ _ hσ] using this
  -- the two signs differ
  have hopp : ∀ p q : ℝ × ℝ, 0 < p.2 → q.2 < 0 → H p * H q < 0 := by
    intro p q hp hq
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ), e (0, s) ∈ range φ :=
      (he.contMDiff.continuous.comp (Continuous.prodMk_right 0)).continuousAt.eventually
        (hφ.isOpen_range.mem_nhds (show e (0, 0) ∈ range φ from ⟨_, hφ0⟩))
    obtain ⟨s, hs, hball⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨P, hP⟩ := hball (y := s / 2) (by simpa [abs_of_pos hs] using half_lt_self hs)
    obtain ⟨Q, hQ⟩ := hball (y := -(s / 2)) (by simpa [abs_of_pos hs] using half_lt_self hs)
    have hHP : H P = s / 2 := by rw [hH]; simp only [hP]; exact he.bandHeight_apply _
    have hHQ : H Q = -(s / 2) := by rw [hH]; simp only [hQ]; exact he.bandHeight_apply _
    have hP2 : P.2 ≠ 0 := fun h0 => by linarith [((hH0 P).2 h0).symm.trans hHP]
    have hQ2 : Q.2 ≠ 0 := fun h0 => by linarith [((hH0 Q).2 h0).symm.trans hHQ]
    rcases hP2.lt_or_gt with hP' | hP' <;> rcases hQ2.lt_or_gt with hQ' | hQ'
    · have := key (-1) (by norm_num) P Q (mul_pos_of_neg_of_neg (by norm_num) hP') (by linarith)
      rw [hHP, hHQ] at this
      nlinarith
    · have h1 := key 1 one_ne_zero p Q (mul_pos zero_lt_one hp) (mul_pos zero_lt_one hQ')
      have h2 := key (-1) (by norm_num) q P (mul_pos_of_neg_of_neg (by norm_num) hq)
          (mul_pos_of_neg_of_neg (by norm_num) hP')
      rw [hHP] at h2
      rw [hHQ] at h1
      exact mul_neg_of_neg_of_pos (by nlinarith) (by nlinarith)
    · have h1 := key 1 one_ne_zero p P (mul_pos zero_lt_one hp) (mul_pos zero_lt_one hP')
      have h2 := key (-1) (by norm_num) q Q (mul_pos_of_neg_of_neg (by norm_num) hq)
          (mul_pos_of_neg_of_neg (by norm_num) hQ')
      rw [hHP] at h1
      rw [hHQ] at h2
      exact mul_neg_of_pos_of_neg (by nlinarith) (by nlinarith)
    · have := key 1 one_ne_zero P Q (by linarith) (mul_pos zero_lt_one hQ')
      rw [hHP, hHQ] at this
      nlinarith
  -- the curve read in the chart
  have hcb : Continuous fun t => b (t₀ + t) :=
    b.contMDiff_toFun.continuous.comp (continuous_const.add continuous_id)
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), b (t₀ + t) ∈ range φ :=
    hcb.continuousAt.eventually (hφ.isOpen_range.mem_nhds ⟨(0, 0), by
      simp only [add_zero]
      rw [hb, hφ0]⟩)
  obtain ⟨ρ, hρ, hρφ⟩ := Metric.eventually_nhds_iff.1 hev
  set r := min (ρ / 2) (1 / 4) with hr
  have hr0 : 0 < r := by positivity
  have hmem : ∀ t ∈ Icc (-r) r, b (t₀ + t) ∈ range φ := fun t ht => hρφ (by
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [ht.1, ht.2, min_le_left (ρ / 2) (1 / 4)])
  choose! κ hκ using hmem
  have hκ1 : ∀ t ∈ Icc (-r) r, (κ t).1 = 0 := fun t ht => by
    have : κ t ∈ φ ⁻¹' b.range := ⟨t₀ + t, (hκ t ht).symm⟩
    rw [hb'] at this
    exact this
  have hκc : ContinuousOn κ (Icc (-r) r) := by
    rw [continuousOn_iff_continuous_domRestrict, hφ.isInducing.continuous_iff]
    exact (hcb.comp continuous_subtype_val).congr fun t => (hκ t t.2).symm
  have hκinj : InjOn (fun t => (κ t).2) (Icc (-r) r) := fun s hs t ht hst => by
    have he' : κ s = κ t := Prod.ext ((hκ1 s hs).trans (hκ1 t ht).symm) hst
    obtain ⟨m, hm⟩ := b.injective_mod _ _ ((hκ s hs).symm.trans ((congrArg φ he').trans (hκ t ht)))
    have hm0 : m = 0 := int_eq_zero_of_abs_lt (m := m) (abs_lt.2
      ⟨by linarith [hs.2, ht.1, min_le_right (ρ / 2) (1 / 4)],
        by linarith [hs.1, ht.2, min_le_right (ρ / 2) (1 / 4)]⟩)
    rw [hm0, Int.cast_zero, add_zero] at hm
    linarith
  have hκ0 : (κ 0).2 = 0 := by
    have : φ (κ 0) = φ (0, 0) := by
      rw [hκ 0 ⟨neg_nonpos.2 hr0.le, hr0.le⟩, hφ0, add_zero, hb]
    rw [hφ.injective this]
  refine ⟨r, hr0, fun t ht t' ht' => ?_⟩
  have hmt : t ∈ Icc (-r) r := ⟨neg_le_iff_add_nonneg.2 (add_nonneg ht.1.le hr0.le), ht.2.le⟩
  have hmt' : t' ∈ Icc (-r) r := ⟨ht'.1.le, by linarith [ht'.2]⟩
  have hsign := exists_mul_neg_of_injOn hr0 (continuous_snd.comp_continuousOn hκc) hκinj hκ0
    t ⟨ht.1, ht.2.le⟩ t' ⟨ht'.1.le, ht'.2⟩
  rw [← hκ t hmt, ← hκ t' hmt']
  rcases mul_neg_iff.1 hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hopp _ _ h1 h2
  · rw [mul_comm]
    exact hopp _ _ h2 h1

end Band

/-! ### Small waves -/

/-- A wave along the axis: periodic, as steep as needed only near the integers, of slope nonzero
and of a given sign there, supported near the integers. -/
theorem exists_wave {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 4) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, g (x + 1) = g x) ∧ (∀ x, |g x| ≤ 1) ∧ g 0 = 0 ∧
      deriv g 0 ≠ 0 ∧ (∀ x, |x| ≤ 1 / 2 → η ≤ |x| → g x = 0) ∧
      ∀ x, |x| ≤ 1 / 2 → 0 ≤ x * g x := by
  set c := Real.cos (2 * Real.pi * η) with hc
  have hπ := Real.pi_pos
  have hc1 : c < 1 := by
    rw [hc, ← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by nlinarith) (by positivity)
  set β : ℝ → ℝ := fun x => Real.smoothTransition ((Real.cos (2 * Real.pi * x) - c) / (1 - c))
  have hβs : ContDiff ℝ ∞ β := Real.smoothTransition.contDiff.comp
    (((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).sub contDiff_const).div_const _)
  have hβ0 : β 0 = 1 := by simp [β, sub_ne_zero.2 hc1.ne']
  refine ⟨fun x => Real.sin (2 * Real.pi * x) * β x,
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).mul hβs, fun x => ?_, fun x => ?_,
    by simp, ?_, fun x hx hηx => ?_, fun x hx => ?_⟩
  · simp [β, mul_add, Real.sin_add_two_pi, Real.cos_add_two_pi]
  · rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_one₀ (Real.abs_sin_le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  · have h1 : HasDerivAt (fun x => Real.sin (2 * Real.pi * x))
        (Real.cos (2 * Real.pi * 0) * (2 * Real.pi)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi)).sin
    have h2 := (h1.mul ((hβs.differentiable (by simp) 0).hasDerivAt)).deriv
    change deriv (fun x => Real.sin (2 * Real.pi * x) * β x) 0 = _ at h2
    rw [h2]
    simp [hβ0, hπ.ne']
  · have h1 : Real.cos (2 * Real.pi * x) ≤ c := by
      rw [hc, ← Real.cos_abs (2 * Real.pi * x), abs_mul, abs_of_pos (by positivity)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by gcongr)
    simp [β, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h1) (sub_nonneg.2 hc1.le))]
  · rw [← mul_assoc]
    refine mul_nonneg ?_ (Real.smoothTransition.nonneg _)
    obtain ⟨hx1, hx2⟩ := abs_le.1 hx
    rcases le_total 0 x with h | h
    · exact mul_nonneg h (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith))
    · exact mul_nonneg_of_nonpos_of_nonpos h
        (Real.sin_nonpos_of_nonpos_of_neg_pi_le
            (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two hπ.le) h) (by nlinarith))

omit [IsManifold (𝓡 2) ∞ F] in
/-- The core of a band is waved inside a small box about a point, by an isotopy. -/
theorem exists_wave_isotopy {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e) {η : ℝ} (hη : 0 < η)
    (hη' : η ≤ 1 / 4) {σ : ℝ} (hσ : σ ≠ 0) :
    ∃ (h : F → F) (g : ℝ → ℝ), IsIsotopicToIdIn (𝓡 2) univ h ∧
      (∀ x ∉ e '' (Icc (-η) η ×ˢ Icc (-η) η), h x = x) ∧
      ContDiff ℝ ∞ g ∧ g 0 = 0 ∧ deriv g 0 ≠ 0 ∧
      (∀ x, h (e (x, 0)) = e (x, g x)) ∧
      ∀ x, |x| ≤ 1 / 2 → σ * x * g x ≤ 0 := by
  obtain ⟨w, hws, hwper, hwb, hw0, hwd, hwz, hwsign⟩ := exists_wave hη hη'
  let χ : ContDiffBump (0 : ℝ) := ⟨η / 2, η, by positivity, half_lt_self hη⟩
  obtain ⟨C, hC⟩ := ((χ.contDiff (n := ⊤)).continuous_fderiv
    (by simp)).bounded_above_of_compact_support (χ.hasCompactSupport.fderiv ℝ)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  obtain ⟨k, hk, hk1, hk2⟩ : ∃ k, k ≠ 0 ∧ σ * k < 0 ∧ |k| * C < 1 := by
    have hpos : 0 < (2 * (C + 1))⁻¹ := by positivity
    have hlt : (2 * (C + 1))⁻¹ * C < 1 := by
      rw [inv_mul_lt_iff₀ (by positivity)]
      linarith
    rcases hσ.lt_or_gt with h | h
    · exact ⟨(2 * (C + 1))⁻¹, hpos.ne', mul_neg_of_neg_of_pos h hpos, by rwa [abs_of_pos hpos]⟩
    · exact ⟨-(2 * (C + 1))⁻¹, neg_ne_zero.2 hpos.ne', mul_neg_of_pos_of_neg h
        (neg_neg_of_pos hpos),
        by rwa [abs_neg, abs_of_pos hpos]⟩
  set G : ℝ × ℝ → ℝ := fun q => k * w q.1 * χ q.2 with hG
  have hGs : ContDiff ℝ ∞ G :=
    (contDiff_const.mul (hws.comp contDiff_fst)).mul (χ.contDiff.comp contDiff_snd)
  have hGb : ∀ q, |G q| ≤ |k| := fun q => by
    rw [hG, abs_mul, abs_mul, abs_of_nonneg χ.nonneg, mul_assoc]
    exact mul_le_of_le_one_right (abs_nonneg _) (mul_le_one₀ (hwb _) χ.nonneg χ.le_one)
  have hGd : ∀ q, 0 < 1 + fderiv ℝ G q (0, 1) := fun q => by
    have h1 : HasDerivAt (fun s : ℝ => G (q.1, s)) (k * w q.1 * deriv χ q.2) q.2 := by
      simp only [hG]
      exact ((χ.contDiff (n := ⊤)).differentiable (by simp) q.2).hasDerivAt.const_mul _
    have h2 : HasDerivAt (fun s : ℝ => G (q.1, s)) (fderiv ℝ G q (0, 1)) q.2 :=
      (hGs.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt_of_eq q.2
        ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)) rfl
    rw [h2.unique h1]
    have h3 : |k * w q.1 * deriv χ q.2| ≤ |k| * C := by
      rw [abs_mul, abs_mul]
      refine mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (hwb _)) ?_ (abs_nonneg _)
        (abs_nonneg _)
      rw [← Real.norm_eq_abs, norm_deriv_eq_norm_fderiv]
      exact hC _
    linarith [neg_abs_le (k * w q.1 * deriv χ q.2)]
  set X : ℝ × ℝ → ℝ × ℝ := fun q => G q • ((0 : ℝ), (1 : ℝ)) with hX
  have hXper : ∀ q, X (q + (1, 0)) = X q := fun q => by simp [hX, hG, hwper]
  have hX0 : ∀ q : ℝ × ℝ, η ≤ |q.2| → X q = 0 := fun q hq => by
    simp [hX, hG, χ.zero_of_le_dist (x := q.2) (by simpa [Real.dist_eq] using hq)]
  obtain ⟨h, hh, hhe⟩ := he.exists_isIsotopicToIdIn_apply_eq_add hXper hX0
    (exists_isotopy_along hGs hGb (0, 1) hGd) (V := e '' {q | |q.2| ≤ η})
    fun x s hs => ⟨(x, s), hs, rfl⟩
  have hcore : ∀ x, h (e (x, 0)) = e (x, k * w x) := fun x => by
    rw [hhe]
    congr 1
    ext <;> simp [hX, hG, χ.one_of_mem_closedBall (x := (0 : ℝ)) (by simp [χ.rIn_pos.le])]
  refine ⟨h, fun x => k * w x, hh.mono (subset_univ _), fun x hx => ?_, contDiff_const.mul hws,
    by simp [hw0], ?_, hcore, fun x hx => ?_⟩
  · by_cases hxV : x ∈ e '' {q | |q.2| ≤ η}
    · obtain ⟨⟨u, s⟩, hs, rfl⟩ := hxV
      obtain ⟨u', hu', hue⟩ : ∃ u', |u'| ≤ 1 / 2 ∧ e (u', s) = e (u, s) := by
        refine ⟨Int.fract (u + 1 / 2) - 1 / 2, abs_le.2
            ⟨le_sub_iff_add_le.2 (le_trans (by norm_num) (Int.fract_nonneg (u + 1 / 2))),
          by linarith [Int.fract_lt_one (u + 1 / 2)]⟩, ?_⟩
        rw [← he.apply_add_int (Int.fract (u + 1 / 2) - 1 / 2) s ⌊u + 1 / 2⌋]
        congr 2
        rw [sub_add_eq_add_sub, Int.fract_add_floor]
        exact add_sub_cancel_right _ _
      rcases le_total η |u'| with hu | hu
      · rw [← hue, hhe]
        congr 1
        simp [hX, hG, hwz u' hu' hu]
      · exact absurd ⟨(u', s), ⟨abs_le.1 hu, abs_le.1 hs⟩, hue⟩ hx
    · exact hh.apply_of_notMem hxV
  · rw [deriv_const_mul _ (hws.differentiable (by simp) 0)]
    exact mul_ne_zero hk hwd
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg hk1.le (hwsign x hx)]

/-! ### Transversality and twist classes under isotopies -/

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- Curves with one common point are transverse as soon as their velocities there are
independent. -/
theorem isTransverse_of_inter_eq_singleton {a b : SimpleClosedCurve (𝓡 2) F} {s₀ t₀ : ℝ} {p : F}
    (hab : a.range ∩ b.range = {p}) (hs : a s₀ = p) (ht : b t₀ = p)
    (hspan : Submodule.span ℝ {a.velocity s₀, b.velocity t₀} = ⊤) : a.IsTransverse b := by
  intro s t hst
  have hp : a s = p := (hab ▸ ⟨⟨s, rfl⟩, ⟨t, hst.symm⟩⟩ : a s ∈ ({p} : Set F))
  obtain ⟨m, rfl⟩ := a.injective_mod s₀ s (hs.trans hp.symm)
  obtain ⟨n, rfl⟩ := b.injective_mod t₀ t (ht.trans (hp.symm.trans hst))
  rwa [SimpleClosedCurve.velocity_add_int, SimpleClosedCurve.velocity_add_int]

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- Transversality with a curve in a set is kept by a map which is the identity near the set. -/
theorem isTransverse_of_eventually_eq {a a' g : SimpleClosedCurve (𝓡 2) F} {h : F → F}
    (hh : Injective h) (ha : ∀ t, a' t = h (a t)) (hK : ∀ x ∈ g.range, ∀ᶠ y in 𝓝 x, h y = y)
    (ht : a.IsTransverse g) : a'.IsTransverse g := by
  intro s t hst
  have hg : h (g t) = g t := (hK _ ⟨t, rfl⟩).self_of_nhds
  have has : a s = g t := hh ((ha s).symm.trans (hst.trans hg.symm))
  have hev : a'.toFun =ᶠ[𝓝 s] a.toFun := by
    filter_upwards [a.contMDiff_toFun.continuous.continuousAt.eventually (hK _ ⟨t, has.symm⟩)]
      with u hu
    rw [ha u, hu]
  have hv : a'.velocity s = a.velocity s := DFunLike.congr_fun hev.mfderiv_eq (1 : ℝ)
  rw [hv]
  exact ht s t has

/-- Positive bands whose cores differ by an isotopy have the same twist class. -/
theorem twistClass_eq_of_isIsotopicToIdIn (o : ManifoldOrientation (𝓡 2) F) {h : F → F}
    (hh : IsIsotopicToIdIn (𝓡 2) univ h) {e e' : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e)
    (he' : IsAnnularBand (𝓡 2) e')
    (hp : IsOrientationPreserving Canon.Skein.Torus.planeManifoldOrientation o e)
    (hp' : IsOrientationPreserving Canon.Skein.Torus.planeManifoldOrientation o e')
    (hcore : h '' range (fun x => e (x, 0)) = range fun x => e' (x, 0)) (n : ℤ) :
    Band.twistClass o he n = Band.twistClass o he' n := by
  obtain ⟨φ, hφ, hmk⟩ := Transitivity.exists_mk_eq_one_of_isIsotopicToIdIn o hh
  have h1 := Band.conj_twistClass o he n φ
  rw [hmk, one_mul, inv_one, mul_one] at h1
  rw [h1]
  refine Band.twistClass_eq_of_range_eq (o := o) _ finrank_euclideanSpace_fin
    (γ := (he.comp_diffeomorphism φ.2.1).parallel 0) (γ' := he'.parallel 0) ?_ _ ?_ (fun _ => rfl)
    he' hp' (fun _ => rfl) n
  · change range (fun x => ⇑(φ : F ≃ₜ F) (e (x, 0))) = range fun x => e' (x, 0)
    rw [hφ, ← hcore, ← range_comp]
    rfl
  · exact φ.2.2.1.comp hp ((φ.2.1.1.mdifferentiable (by simp)))
      (he.contMDiff.mdifferentiable (by simp))

/-! ### One crossing -/

/-- Every curve has a band, and the point at the origin may be any of its points. -/
theorem exists_band_at (o : ManifoldOrientation (𝓡 2) F) (a : SimpleClosedCurve (𝓡 2) F)
    (s₀ : ℝ) : ∃ (e : ℝ × ℝ → F) (he : IsAnnularBand (𝓡 2) e),
      (he.parallel 0).range = a.range ∧ ∀ x, e (x, 0) = a (x + s₀) := by
  obtain ⟨e, he, hcore⟩ := exists_annularBand o a
  have he' := he.comp_planeMap (G := fun q => q + (s₀, 0)) (contDiff_id.add contDiff_const)
    (fun q => add_right_comm _ _ _) (add_left_injective _) fun q => by
      rw [fderiv_add_const]
      simpa using bijective_id
  have hx : ∀ x, (e ∘ fun q : ℝ × ℝ => q + (s₀, 0)) (x, 0) = a (x + s₀) := fun x => by
    simp [hcore]
  refine ⟨_, he', ?_, hx⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨x + s₀, (hx x).symm⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨x - s₀, (hx _).trans (by rw [sub_add_cancel])⟩

/-- Transverse curves with one common point cross once. -/
theorem crossOnce_of_isTransverse (o : ManifoldOrientation (𝓡 2) F)
    {a b : SimpleClosedCurve (𝓡 2) F} (ht : a.IsTransverse b)
    (h1 : (a.range ∩ b.range).ncard = 1) : Surface.CrossOnce a.range b.range := by
  obtain ⟨p, hp⟩ := ncard_eq_one.1 h1
  obtain ⟨⟨s₀, hs₀⟩, t₀, ht₀⟩ : p ∈ a.range ∩ b.range := hp ▸ mem_singleton p
  obtain ⟨e, he, hrange, hcore⟩ := exists_band_at o a s₀
  have he0 : e (0, 0) = p := by rw [hcore, zero_add, hs₀]
  obtain ⟨z, hz, hz0, -, hev, hvel⟩ := exists_lift_curve he b (ht₀.trans he0.symm)
  -- the velocities in the strip are independent
  have hva : a.velocity s₀ = bandDiff e (1, 0) :=
    velocity_eq_bandDiff he (z := fun x => (x, 0)) rfl
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
      (.of_forall fun x => by rw [hcore, add_comm])
  have hindep : (deriv z 0).2 ≠ 0 := fun h0 => by
    have htop := ht s₀ t₀ (hs₀.trans ht₀.symm)
    rw [hva, hvel, ← image_pair, ← ContinuousLinearMap.coe_coe, Submodule.span_image] at htop
    obtain ⟨v, hv, hve⟩ : bandDiff e ((0 : ℝ), (1 : ℝ)) ∈
        Submodule.map (bandDiff e).toLinearMap
          (Submodule.span ℝ {((1 : ℝ), (0 : ℝ)), deriv z 0}) := by
      rw [htop]
      trivial
    have hv2 : v.2 = 0 := by
      obtain ⟨c₁, c₂, rfl⟩ := Submodule.mem_span_pair.1 hv
      simp [h0]
    rw [(bijective_bandDiff he).1 hve] at hv2
    exact one_ne_zero hv2
  -- a window on which the band is injective
  set W : Set (ℝ × ℝ) := Metric.ball (0, 0) (1 / 4) with hW
  have hWinj : InjOn e W := fun x hx y hy hxy => by
    have := (he.isBandOn (w := 1) one_pos).injOn_window 0
    rw [hW, Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hx hy
    simp only [sub_zero] at hx hy
    exact this ⟨show |x.2| < 1 by linarith [hx.2], show |x.1 - 0| < 1 / 2 by
        rw [sub_zero]; exact hx.1.trans_le (by norm_num)⟩
      ⟨show |y.2| < 1 from hy.2.trans_le (by norm_num), show |y.1 - 0| < 1 / 2 by
        rw [sub_zero]; exact hy.1.trans_le (by norm_num)⟩ hxy
  have hWo : IsOpen W := Metric.isOpen_ball
  have hW0 : ((0, 0) : ℝ × ℝ) ∈ W := Metric.mem_ball_self (by norm_num)
  let f : W → F := e ∘ Subtype.val
  have hf : IsOpenEmbedding f := IsOpenEmbedding.of_continuous_injective_isOpenMap
    (he.contMDiff.continuous.comp continuous_subtype_val)
    (fun x y h => Subtype.ext (hWinj x.2 y.2 h))
    (he.isLocalDiffeomorph.isOpenMap.comp hWo.isOpenMap_subtype_val)
  have hsub : a.range ∩ b.range ⊆ range f := by
    rw [hp, singleton_subset_iff]
    exact ⟨⟨(0, 0), hW0⟩, he0⟩
  rw [← crossOnce_preimage_iff hf hsub]
  set A : Set (ℝ × ℝ) := W ∩ {q | q.2 = 0} with hA
  set B : Set (ℝ × ℝ) := W ∩ e ⁻¹' b.range with hB
  have hAB : A ∩ B = {(0, 0)} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2
      ⟨⟨hW0, rfl⟩, hW0, t₀, ht₀.trans he0.symm⟩)
    rintro q ⟨⟨hqW, hq2⟩, -, hqb⟩
    refine hWinj hqW hW0 ((hp ▸ (⟨?_, hqb⟩ : e q ∈ a.range ∩ b.range) : e q ∈ ({p} : Set F)).trans
      he0.symm)
    rw [← hrange]
    exact ⟨q.1, congrArg e (Prod.ext rfl hq2.symm)⟩
  have e1 : f ⁻¹' a.range = Subtype.val ⁻¹' A := by
    ext q
    simp only [mem_preimage, hA, mem_inter_iff, q.2, true_and, mem_ofPred_eq]
    rw [← hrange, he.mem_range_parallel_iff]
    simp [f, he.bandHeight_apply]
  have e2 : f ⁻¹' b.range = Subtype.val ⁻¹' B := by
    ext q
    simp [f, hB]
  rw [e1, e2, crossOnce_preimage_iff hWo.isOpenEmbedding_subtypeVal
    (by rw [hAB, Subtype.range_coe]; exact singleton_subset_iff.2 hW0)]
  -- the smooth criterion
  have hzW : ∀ᶠ t in 𝓝 (0 : ℝ), z t ∈ W :=
    hz.continuousAt.eventually (hWo.mem_nhds (by rw [hz0]; exact hW0))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hev.and hzW)
  replace hball : ∀ t, |t| < r → e (z t) = b (t₀ + t) ∧ z t ∈ W := fun t ht =>
    hball (by simpa [Real.dist_eq] using ht)
  let γ : ℝ → ℝ × ℝ := fun t => if |t| < r then z t else (2, 2)
  have hγev : γ =ᶠ[𝓝 0] z := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds (by simpa using hr))]
      with t ht
    simp [γ, ht]
  refine crossOnce_of_transverse hAB (f := fun s => (s, 0)) (g := γ) (u := (1, 0))
    (v := deriv z 0) ((hasStrictDerivAt_id (0 : ℝ)).prodMk (hasStrictDerivAt_const (0 : ℝ) 0))
    ((hz.hasStrictDerivAt (by simp)).congr_of_eventuallyEq hγev.symm) rfl
    (by simp [γ, hr, hz0]) (by simpa using hindep) (fun ε hε => ?_) fun ε hε => ?_
  · filter_upwards [hWo.mem_nhds hW0, Metric.ball_mem_nhds ((0, 0) : ℝ × ℝ) hε] with q hq hqε
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero] at hqε
    refine ⟨fun h => ⟨q.1, abs_lt.1 hqε.1, Prod.ext rfl h.2.symm⟩, ?_⟩
    rintro ⟨s, -, rfl⟩
    exact ⟨hq, rfl⟩
  · -- away from the crossing the curve stays away
    set ρ := min (min ε r) (1 / 4) with hρ
    have hρ0 : 0 < ρ := by positivity
    have hfar : e (0, 0) ∉ b.toFun '' Icc (t₀ + ρ) (t₀ + 1 - ρ) := by
      rintro ⟨u, hu, hbu⟩
      obtain ⟨m, hm⟩ := b.injective_mod t₀ u (ht₀.trans (he0.symm.trans hbu.symm))
      have h2 : (0 : ℝ) < m ∧ (m : ℝ) < 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hm1 : 0 < m := by exact_mod_cast h2.1
      have hm2 : m < 1 := by exact_mod_cast h2.2
      omega
    have hnb : ∀ᶠ q in 𝓝 ((0, 0) : ℝ × ℝ), q ∈ W ∧ q ≠ (2, 2) ∧
        e q ∉ b.toFun '' Icc (t₀ + ρ) (t₀ + 1 - ρ) :=
      (hWo.eventually_mem hW0).and ((eventually_ne_nhds (by simp)).and
        (he.contMDiff.continuous.continuousAt.eventually
          (((isCompact_Icc.image b.contMDiff_toFun.continuous).isClosed.isOpen_compl).mem_nhds
            hfar)))
    filter_upwards [hnb] with q ⟨hqW, hq2, hqfar⟩
    constructor
    · rintro ⟨-, u, hu⟩
      obtain ⟨v, hv, hbv⟩ := b.periodic.exists_mem_Ico one_pos u (t₀ - ρ)
      have hv2 : v < t₀ + ρ := by
        by_contra hcon
        exact hqfar ⟨v, ⟨not_lt.1 hcon, by linarith [hv.2]⟩, hbv.symm.trans hu⟩
      rcases hv.1.eq_or_lt with hv1 | hv1
      · refine absurd ?_ hqfar
        refine ⟨v + 1, ⟨?_, by linarith⟩, (b.periodic v).trans (hbv.symm.trans hu)⟩
        linarith [min_le_right (min ε r) (1 / 4)]
      · have hvr : |v - t₀| < ρ := abs_lt.2 ⟨lt_sub_iff_add_lt'.2 hv1, sub_lt_iff_lt_add'.2 hv2⟩
        have hvr' : |v - t₀| < r :=
          hvr.trans_le ((min_le_left _ _).trans (min_le_right _ _))
        obtain ⟨hze, hzW'⟩ := hball _ hvr'
        refine ⟨v - t₀, abs_lt.1 (hvr.trans_le ((min_le_left _ _).trans (min_le_left _ _))), ?_⟩
        simp only [γ, hvr', if_true]
        refine hWinj hzW' hqW (hze.trans ?_)
        rw [add_sub_cancel]
        exact hbv.symm.trans hu
    · rintro ⟨t, -, rfl⟩
      by_cases htr : |t| < r
      · simp only [γ, htr, if_true] at hqW ⊢
        exact ⟨hqW, t₀ + t, ((hball t htr).1).symm⟩
      · simp [γ, htr] at hq2

/-- Two curves crossing once become transverse by an isotopy which fixes a neighbourhood of a
closed set not containing the crossing, and keeps their only common point. -/
theorem exists_isTransverse_pair (o : ManifoldOrientation (𝓡 2) F)
    {a b : SimpleClosedCurve (𝓡 2) F} (hab : Surface.CrossOnce a.range b.range) {K : Set F}
    (hK : IsClosed K) (hdisj : Disjoint (a.range ∩ b.range) K) :
    ∃ (h : F → F) (a' : SimpleClosedCurve (𝓡 2) F), IsIsotopicToIdIn (𝓡 2) univ h ∧
      (∀ x ∈ K, ∀ᶠ y in 𝓝 x, h y = y) ∧ (∀ t, a' t = h (a t)) ∧ a'.IsTransverse b ∧
      a'.range ∩ b.range = a.range ∩ b.range := by
  obtain ⟨p, hp⟩ := encard_eq_one.1 hab.encard_inter
  obtain ⟨⟨s₀, hs₀⟩, t₀, ht₀⟩ : p ∈ a.range ∩ b.range := hp ▸ mem_singleton p
  obtain ⟨e, he, hrange, hcore⟩ := exists_band_at o a s₀
  have he0 : e (0, 0) = p := by rw [hcore, zero_add, hs₀]
  have hbe : b t₀ = e (0, 0) := ht₀.trans he0.symm
  have hpK : p ∉ K := disjoint_left.1 hdisj (hp ▸ mem_singleton p)
  obtain ⟨z, hz, hz0, hzne, hev, hvel⟩ := exists_lift_curve he b hbe
  have hzd := (hz.differentiableAt (by simp)).hasDerivAt
  have hu : HasDerivAt (fun t => (z t).1) (deriv z 0).1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hzd
  have hw : HasDerivAt (fun t => (z t).2) (deriv z 0).2 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hzd
  by_cases hz2 : (deriv z 0).2 = 0
  swap
  · -- already transverse
    refine ⟨id, a, IsIsotopicToIdIn.id, fun x _ => .of_forall fun _ => rfl, fun _ => rfl, ?_, rfl⟩
    have hT : (he.parallel 0).IsTransverse b := by
      rw [he.isTransverse_parallel_iff]
      intro t htb ht0
      obtain ⟨m, rfl⟩ := b.injective_mod t₀ t (ht₀.trans (Eq.symm (mem_singleton_iff.1 (hp ▸
        ⟨by rw [← hrange]; exact he.mem_range_parallel_iff.2 ⟨htb, ht0⟩, t, rfl⟩ :
          b t ∈ ({p} : Set F)))))
      have hd : HasDerivAt (fun u => bandHeight e (b u)) (deriv z 0).2 (t₀ + m) := by
        have h1 : HasDerivAt (fun t => bandHeight e (b (t₀ + t))) (deriv z 0).2 0 :=
          hw.congr_of_eventuallyEq (hev.mono fun t ht => by
            simp only [← ht, he.bandHeight_apply])
        have h2 := HasDerivAt.comp_sub_const (x := t₀ + m) (a := t₀ + m)
          (f := fun t => bandHeight e (b (t₀ + t))) (by rwa [sub_self])
        refine h2.congr_of_eventuallyEq (.of_forall fun u => ?_)
        have hper : b (t₀ + (u - (t₀ + m))) = b u := by
          rw [show t₀ + (u - (t₀ + m)) = u - (m : ℝ) by ring]
          simpa using b.periodic.sub_int_mul_eq m (x := u)
        simp only [hper]
      rw [hd.deriv]
      exact hz2
    intro s t hst
    obtain ⟨x, hx⟩ : ∃ x, s = x + s₀ := ⟨s - s₀, by ring⟩
    subst hx
    have hpar : (he.parallel 0).toFun = fun x => a (x + s₀) := funext hcore
    have hv : (he.parallel 0).velocity x = a.velocity (x + s₀) := by
      unfold SimpleClosedCurve.velocity
      rw [hpar]
      have hc := ((a.contMDiff_toFun.mdifferentiableAt (by simp)).hasMFDerivAt.comp x
        (hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id x).add_const s₀))).mfderiv
      exact DFunLike.congr_fun hc (1 : ℝ)
    rw [← hv]
    exact hT x t (by rw [hpar]; exact hst)
  -- the tangent case
  have hu0 : (deriv z 0).1 ≠ 0 := fun h => hzne (Prod.ext h hz2)
  obtain ⟨r₁, hr₁, hsign⟩ := exists_height_mul_neg he hbe (by rwa [hrange])
  have hsl : ∀ᶠ t in 𝓝 (0 : ℝ), t ≠ 0 → 0 < (deriv z 0).1 * (z t).1 * t := by
    have h1 := hasDerivAt_iff_tendsto_slope.1 hu
    have h2 := (h1.const_mul (deriv z 0).1).eventually (lt_mem_nhds (mul_self_pos.2 hu0))
    filter_upwards [eventually_nhdsWithin_iff.1 h2] with t ht htne
    have h3 := mul_pos (ht htne) (mul_self_pos.2 htne)
    simp only [slope, hz0, vsub_eq_sub, sub_zero, smul_eq_mul] at h3
    calc (0 : ℝ) < (deriv z 0).1 * (t⁻¹ * (z t).1) * (t * t) := h3
      _ = (deriv z 0).1 * (z t).1 * t := by field_simp
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), |(z t).1| < 1 / 2 :=
    hu.continuousAt.abs.eventually (gt_mem_nhds (by simp [hz0]))
  obtain ⟨r₂, hr₂, hball⟩ := Metric.eventually_nhds_iff.1 ((hev.and hsl).and hsmall)
  set r := min (min r₁ r₂) (1 / 4) with hrdef
  have hr : 0 < r := by positivity
  have hrle : r ≤ r₁ ∧ r ≤ r₂ ∧ r ≤ 1 / 4 := ⟨(min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  replace hball : ∀ t, |t| < r → (e (z t) = b (t₀ + t) ∧
      (t ≠ 0 → 0 < (deriv z 0).1 * (z t).1 * t)) ∧ |(z t).1| < 1 / 2 := fun t ht =>
    hball (by rw [Real.dist_eq, sub_zero]; linarith [hrle.2.1])
  have hwsign : ∀ t ∈ Ioo 0 r, ∀ t' ∈ Ioo (-r) 0, (z t).2 * (z t').2 < 0 := by
    intro t ht t' ht'
    have h1 := hsign t ⟨ht.1, by linarith [ht.2, hrle.1]⟩ t'
        ⟨(neg_le_neg hrle.1).trans_lt ht'.1, ht'.2⟩
    rwa [← ((hball t (abs_lt.2 ⟨neg_lt_iff_pos_add.2 (add_pos ht.1 hr), ht.2⟩)).1).1,
        he.bandHeight_apply,
      ← ((hball t' (abs_lt.2 ⟨ht'.1, by linarith [ht'.2]⟩)).1).1, he.bandHeight_apply] at h1
  set τ := r / 2 with hτ
  have hτm : τ ∈ Ioo 0 r := ⟨by linarith, half_lt_self hr⟩
  have hτm' : -τ ∈ Ioo (-r) 0 :=
      ⟨neg_lt_neg (half_lt_self hr), neg_lt_zero.2 (div_pos hr zero_lt_two)⟩
  set σ := (deriv z 0).1 * (z τ).2 with hσdef
  have hσ : σ ≠ 0 := mul_ne_zero hu0 fun h => by
    have := hwsign τ hτm (-τ) hτm'
    simp [h] at this
  have hstrict : ∀ t, |t| < r → t ≠ 0 → 0 < σ * (z t).1 * (z t).2 := by
    intro t ht htne
    have h1 := (hball t ht).1.2 htne
    rcases htne.lt_or_gt with hneg | hpos
    · have h2 := hwsign τ hτm t ⟨(abs_lt.1 ht).1, hneg⟩
      have h3 : (deriv z 0).1 * (z t).1 < 0 := by nlinarith
      rw [hσdef]
      nlinarith [mul_pos_of_neg_of_neg h3 h2]
    · have h2 := hwsign τ hτm (-τ) hτm'
      have h4 := hwsign t ⟨hpos, (abs_lt.1 ht).2⟩ (-τ) hτm'
      have h5 : 0 < (z τ).2 * (z t).2 := by
        rcases mul_neg_iff.1 h2 with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;>
          rcases mul_neg_iff.1 h4 with ⟨y1, y2⟩ | ⟨y1, y2⟩
        · exact mul_pos x1 y1
        · linarith
        · linarith
        · exact mul_pos_of_neg_of_neg x1 y1
      have h3 : 0 < (deriv z 0).1 * (z t).1 := by nlinarith
      rw [hσdef]
      nlinarith [mul_pos h3 h5]
  -- a box which meets neither the closed set nor the far part of the second curve
  set Z := b.toFun '' Icc (t₀ + r) (t₀ + 1 - r) with hZ
  have hpZ : p ∉ Z := by
    rintro ⟨u, hu', hbu⟩
    obtain ⟨m, hm⟩ := b.injective_mod t₀ u (ht₀.trans hbu.symm)
    have h2 : (0 : ℝ) < m ∧ (m : ℝ) < 1 := ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
    have hm1 : 0 < m := by exact_mod_cast h2.1
    have hm2 : m < 1 := by exact_mod_cast h2.2
    omega
  have hopen : IsOpen (e ⁻¹' (K ∪ Z)ᶜ) :=
    ((hK.union (isCompact_Icc.image b.contMDiff_toFun.continuous).isClosed).isOpen_compl).preimage
      he.contMDiff.continuous
  obtain ⟨d, hd, hbox⟩ := Metric.isOpen_iff.1 hopen (0, 0)
    (show e (0, 0) ∉ K ∪ Z by rw [he0]; simp [hpK, hpZ])
  set η := min (d / 2) (1 / 4) with hη
  have hη0 : 0 < η := by positivity
  have hboxKZ : ∀ y ∈ e '' (Icc (-η) η ×ˢ Icc (-η) η), y ∉ K ∧ y ∉ Z := by
    rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
    have hqd : q ∈ Metric.ball ((0, 0) : ℝ × ℝ) d := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero,
        sub_zero]
      exact ⟨lt_of_le_of_lt (abs_le.2 hq1) (by linarith [min_le_left (d / 2) (1 / 4)]),
        lt_of_le_of_lt (abs_le.2 hq2) (by linarith [min_le_left (d / 2) (1 / 4)])⟩
    simpa [not_or] using hbox hqd
  obtain ⟨h, g, hh, hfix, hgs, hg0, hg', hhe, hgsign⟩ :=
    exists_wave_isotopy he hη0 (min_le_right _ _) hσ
  have hfixK : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, h y = y := fun x hx => by
    filter_upwards [(((isCompact_Icc.prod isCompact_Icc).image
      he.contMDiff.continuous).isClosed.isOpen_compl.mem_nhds
        fun hxB => (hboxKZ x hxB).1 hx)] with y hy
    exact hfix y hy
  obtain ⟨φ, hφ, -⟩ := Transitivity.exists_mk_eq_one_of_isIsotopicToIdIn o hh
  set a' := (he.comp_diffeomorphism φ.2.1).parallel 0 with ha'
  have ha'x : ∀ x, a' x = e (x, g x) := fun x => by
    change ⇑(φ : F ≃ₜ F) (e (x, 0)) = _
    rw [hφ, hhe]
  -- the only common point
  have hinter : a'.range ∩ b.range = {p} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2
      ⟨⟨0, by rw [← he0]; exact (ha'x 0).trans (by rw [hg0])⟩, t₀, ht₀⟩)
    rintro _ ⟨⟨x, rfl⟩, u, hu'⟩
    change b u = a' x at hu'
    change a' x = p
    have hhx : a' x = h (e (x, 0)) := (ha'x x).trans (hhe x).symm
    by_cases hB : a' x ∈ e '' (Icc (-η) η ×ˢ Icc (-η) η)
    · obtain ⟨v, hv, hbv⟩ := b.periodic.exists_mem_Ico one_pos u (t₀ - r)
      have hbv' : b v = a' x := hbv.symm.trans hu'
      have hv2 : v < t₀ + r := by
        by_contra hcon
        exact (hboxKZ _ hB).2 ⟨v, ⟨not_lt.1 hcon, by linarith [hv.2]⟩, hbv'⟩
      rcases hv.1.eq_or_lt with hv1 | hv1
      · exact absurd ⟨v + 1, ⟨by linarith [hrle.2.2], by linarith⟩,
          (b.periodic v).trans hbv'⟩ (hboxKZ _ hB).2
      obtain ⟨⟨hze, -⟩, hz12⟩ := hball (v - t₀) (abs_lt.2
          ⟨lt_sub_iff_add_lt'.2 hv1, sub_lt_iff_lt_add'.2 hv2⟩)
      rw [add_sub_cancel, hbv', ha'x] at hze
      obtain ⟨h2', m, hm'⟩ := he.injective_mod _ _ hze
      have h2 : (z (v - t₀)).2 = g x := h2'
      have hm : x = (z (v - t₀)).1 + m := hm'
      by_cases hvt : v - t₀ = 0
      · rw [← hbv', sub_eq_zero.1 hvt, ht₀]
      exfalso
      have h3 := hstrict (v - t₀) (abs_lt.2 ⟨lt_sub_iff_add_lt'.2 hv1, sub_lt_iff_lt_add'.2 hv2⟩)
          hvt
      have hgper : g x = g ((z (v - t₀)).1) := by
        have h4 : e (x, g x) = e ((z (v - t₀)).1, g ((z (v - t₀)).1)) := by
          rw [← ha'x, ← ha'x, hm]
          change ⇑(φ : F ≃ₜ F) (e _) = ⇑(φ : F ≃ₜ F) (e _)
          rw [he.apply_add_int]
        exact (he.injective_mod _ _ h4).1
      have h5 := hgsign _ hz12.le
      rw [h2, hgper] at h3
      exact h3.not_ge h5
    · -- outside the box nothing has moved
      have h6 : a' x = e (x, 0) := hh.bijective.1 ((hfix _ hB).trans hhx)
      have : a' x ∈ a.range ∩ b.range :=
        ⟨h6 ▸ ⟨x + s₀, (hcore x).symm⟩, u, hu'⟩
      rwa [hp] at this
  -- the curve with the parameter of the first one
  have hfa : IsAnnularBand (𝓡 2) ((φ : F ≃ₜ F) ∘ e) := he.comp_diffeomorphism φ.2.1
  obtain ⟨a'', ha''⟩ : ∃ a'' : SimpleClosedCurve (𝓡 2) F, ∀ t, a'' t = h (a t) := by
    refine ⟨((hfa.comp_planeMap (G := fun q => q + (-s₀, 0)) (contDiff_id.add contDiff_const)
      (fun q => add_right_comm _ _ _) (add_left_injective _) fun q => by
        rw [fderiv_add_const]
        simpa using bijective_id)).parallel 0, fun t => ?_⟩
    change ⇑(φ : F ≃ₜ F) (e ((t, (0 : ℝ)) + (-s₀, 0))) = _
    rw [hφ, show ((t, (0 : ℝ)) + (-s₀, 0) : ℝ × ℝ) = (t - s₀, 0) by ext <;> simp [sub_eq_add_neg],
      hcore, sub_add_cancel]
  have hr'' : a''.range = a'.range := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, rfl⟩
      refine ⟨t - s₀, ?_⟩
      rw [ha'x, ← hhe, hcore, sub_add_cancel, ha'']
    · rintro _ ⟨x, rfl⟩
      refine ⟨x + s₀, ?_⟩
      rw [ha'', ← hcore, hhe, ha'x]
  refine ⟨h, a'', hh, hfixK, ha'', ?_, by rw [hr'', hinter, hp]⟩
  refine isTransverse_of_inter_eq_singleton (by rw [hr'', hinter]) (s₀ := s₀) (t₀ := t₀) ?_ ht₀ ?_
  · rw [ha'', hs₀, ← he0, hhe, hg0]
  -- the velocities
  have hva : a''.velocity s₀ = bandDiff e (1, deriv g 0) :=
    velocity_eq_bandDiff he (z := fun x => (x, g x)) (by simp [hg0])
      ((hasDerivAt_id (0 : ℝ)).prodMk (hgs.differentiable (by simp) 0).hasDerivAt)
      (.of_forall fun x => by rw [add_comm s₀, ha'', ← hcore, hhe])
  rw [hva, hvel, ← image_pair, ← ContinuousLinearMap.coe_coe, Submodule.span_image,
    Submodule.eq_top_iff'.2 fun v : ℝ × ℝ => Submodule.mem_span_pair.2
      ⟨v.2 / deriv g 0, (v.1 - v.2 / deriv g 0) / (deriv z 0).1, ?_⟩, Submodule.map_top]
  · exact LinearMap.range_eq_top.2 (bijective_bandDiff he).2
  · ext
    · simp [div_mul_cancel₀ _ hu0]
    · simp [hz2, div_mul_cancel₀ _ hg']

/-! ### Systems of curves -/

/-- A finite system of curves, crossing once in a pattern without triangles and otherwise
disjoint, is carried by isotopies of the single curves to a transverse system with that
pattern. -/
theorem exists_isTransverse_system (o : ManifoldOrientation (𝓡 2) F) {ι : Type*} (s : Finset ι)
    {R : ι → ι → Prop} (hsymm : ∀ i j, R i j → R j i) (hirr : ∀ i, ¬ R i i)
    (htri : ∀ i j k, R i j → R j k → R k i → False) (c : ι → SimpleClosedCurve (𝓡 2) F)
    (hmeet : ∀ i ∈ s, ∀ j ∈ s, R i j → Surface.CrossOnce (c i).range (c j).range)
    (hdis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ R i j → Disjoint (c i).range (c j).range) :
    ∃ c' : ι → SimpleClosedCurve (𝓡 2) F,
      (∀ i, ∃ h, IsIsotopicToIdIn (𝓡 2) univ h ∧ (c' i).range = h '' (c i).range) ∧
      (∀ i ∈ s, ∀ j ∈ s, R i j →
        (c' i).IsTransverse (c' j) ∧ Surface.CrossOnce (c' i).range (c' j).range) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ R i j → Disjoint (c' i).range (c' j).range := by
  classical
  suffices key : ∀ D : Finset (ι × ι), (∀ ij ∈ D, ij.1 ∈ s ∧ ij.2 ∈ s ∧ R ij.1 ij.2) →
      ∃ c' : ι → SimpleClosedCurve (𝓡 2) F,
      (∀ i, ∃ h, IsIsotopicToIdIn (𝓡 2) univ h ∧ (c' i).range = h '' (c i).range) ∧
      (∀ i ∈ s, ∀ j ∈ s, R i j → Surface.CrossOnce (c' i).range (c' j).range) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ R i j → Disjoint (c' i).range (c' j).range) ∧
      ∀ ij ∈ D, (c' ij.1).IsTransverse (c' ij.2) by
    obtain ⟨c', h1, h2, h3, h4⟩ :=
      key ((s ×ˢ s).filter fun ij => R ij.1 ij.2) (fun ij hij => by
        simpa [and_assoc] using hij)
    exact ⟨c', h1, fun i hi j hj hR => ⟨h4 (i, j) (by simp [hi, hj, hR]), h2 i hi j hj hR⟩, h3⟩
  intro D
  induction D using Finset.induction with
  | empty =>
    exact fun _ => ⟨c, fun i => ⟨id, IsIsotopicToIdIn.id, (image_id _).symm⟩, hmeet, hdis,
      by simp⟩
  | @insert ij D hij ih =>
    intro hD
    obtain ⟨c', hiso, hm', hd', hT⟩ := ih fun x hx => hD x (Finset.mem_insert_of_mem hx)
    obtain ⟨i, j⟩ := ij
    obtain ⟨hi, hj, hR⟩ := hD (i, j) (Finset.mem_insert_self _ _)
    have hij' : i ≠ j := fun h => hirr i (h.symm ▸ hR)
    set K := ⋃ k ∈ (s.erase i).erase j, (c' k).range with hK
    have hKc : IsClosed K := isClosed_biUnion_finset fun k _ =>
      (c' k).isCompact_range.isClosed
    have hKd : Disjoint ((c' i).range ∩ (c' j).range) K := by
      rw [hK, disjoint_iUnion₂_right]
      intro k hk
      simp only [Finset.mem_erase] at hk
      obtain ⟨hkj, hki, hks⟩ := hk
      by_cases hRik : R i k
      · by_cases hRjk : R j k
        · exact (htri i j k hR hRjk (hsymm _ _ hRik)).elim
        · exact (hd' j hj k hks (Ne.symm hkj) hRjk).mono_left inter_subset_right
      · exact (hd' i hi k hks (Ne.symm hki) hRik).mono_left inter_subset_left
    obtain ⟨h, a', hh, hfix, ha', hTij, hint⟩ :=
      exists_isTransverse_pair o (hm' i hi j hj hR) hKc hKd
    have hinj := hh.bijective.1
    have ha'r : a'.range = h '' (c' i).range := by
      rw [SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp]
      exact congrArg range (funext ha')
    have hfixk : ∀ k ∈ s, k ≠ i → k ≠ j → ∀ x ∈ (c' k).range, ∀ᶠ y in 𝓝 x, h y = y :=
      fun k hk hki hkj x hx => hfix x (mem_biUnion (Finset.mem_erase.2 ⟨hkj,
        Finset.mem_erase.2 ⟨hki, hk⟩⟩) hx)
    have hck : ∀ k ∈ s, k ≠ i → k ≠ j → h '' (c' k).range = (c' k).range :=
      fun k hk hki hkj => (image_congr fun x hx => (hfixk k hk hki hkj x hx).self_of_nhds).trans
        (image_id _)
    have hcij : Surface.CrossOnce a'.range (c' j).range := by
      refine crossOnce_of_isTransverse o hTij ?_
      rw [hint, ← Nat.cast_inj (R := ℕ∞), (Set.finite_of_encard_eq_coe (k := 1)
        (hm' i hi j hj hR).encard_inter).cast_ncard_eq, (hm' i hi j hj hR).encard_inter]
      rfl
    obtain ⟨φ, hφ⟩ := hh.exists_diffeomorph
    have hcik : ∀ k ∈ s, R i k → Surface.CrossOnce a'.range (c' k).range := by
      intro k hk hRik
      have hki : k ≠ i := fun h => hirr i (h ▸ hRik)
      by_cases hkj : k = j
      · exact hkj ▸ hcij
      · rw [ha'r, ← hck k hk hki hkj]
        have := (hm' i hi k hk hRik).image φ.toHomeomorph.isOpenEmbedding
        rwa [Diffeomorph.coe_toHomeomorph, hφ] at this
    refine ⟨Function.update c' i a', fun k => ?_, fun k hk l hl hRkl => ?_,
      fun k hk l hl hkl hnR => ?_, fun x hx => ?_⟩
    · by_cases hk : k = i
      · subst hk
        obtain ⟨h₀, hh₀, hr₀⟩ := hiso k
        exact ⟨h ∘ h₀, hh.comp hh₀, by rw [update_self, ha'r, hr₀, image_image]; rfl⟩
      · rw [update_of_ne hk]
        exact hiso k
    · by_cases hki : k = i
      · subst hki
        have hli : l ≠ k := fun h => hirr k (h ▸ hRkl)
        rw [update_self, update_of_ne hli]
        exact hcik l hl hRkl
      · rw [update_of_ne hki]
        by_cases hli : l = i
        · subst hli
          rw [update_self]
          exact (hcik k hk (hsymm _ _ hRkl)).symm
        · rw [update_of_ne hli]
          exact hm' k hk l hl hRkl
    · have hcase : ∀ l ∈ s, l ≠ i → ¬ R i l → Disjoint a'.range (c' l).range := by
        intro l hl hli hn
        have hlj : l ≠ j := fun h => hn (h ▸ hR)
        rw [ha'r, ← hck l hl hli hlj]
        exact (disjoint_image_iff hinj).2 (hd' i hi l hl (Ne.symm hli) hn)
      by_cases hki : k = i
      · subst hki
        rw [update_self, update_of_ne (Ne.symm hkl)]
        exact hcase l hl (Ne.symm hkl) hnR
      · rw [update_of_ne hki]
        by_cases hli : l = i
        · subst hli
          rw [update_self]
          exact (hcase k hk hki fun h => hnR (hsymm _ _ h)).symm
        · rw [update_of_ne hli]
          exact hd' k hk l hl hkl hnR
    · obtain ⟨k, l⟩ := x
      obtain ⟨hk, hl, hRkl⟩ := hD (k, l) hx
      have hne : k ≠ l := fun h => hirr k (h.symm ▸ hRkl)
      rcases Finset.mem_insert.1 hx with heq | hxD
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        rw [update_self, update_of_ne (Ne.symm hne)]
        exact hTij
      · have hold := hT (k, l) hxD
        by_cases hki : k = i
        · subst hki
          rw [update_self, update_of_ne (Ne.symm hne)]
          by_cases hlj : l = j
          · exact hlj ▸ hTij
          · exact isTransverse_of_eventually_eq hinj ha' (hfixk l hl (Ne.symm hne) hlj) hold
        · rw [update_of_ne hki]
          by_cases hli : l = i
          · subst hli
            rw [update_self]
            by_cases hkj : k = j
            · exact hkj ▸ hTij.symm
            · exact (isTransverse_of_eventually_eq hinj ha' (hfixk k hk hki hkj) hold.symm).symm
          · rw [update_of_ne hli]
            exact hold

end Surface.Transversality

namespace Surface

/-- The curves of Humphries, crossing only topologically, are carried by isotopies to
non-separating curves which cross transversally once in the same pattern, with the same twist
classes. -/
theorem IsHumphriesSystem.exists_isTransverse {S : Canon.ClosedOrientedManifold 2} {g : ℕ}
    {c : ℕ → Canon.SimpleClosedCurve (𝓡 2) S.carrier}
    (hc : IsHumphriesSystem g fun i => (c i).range) :
    ∃ c' : ℕ → Canon.SimpleClosedCurve (𝓡 2) S.carrier,
      (∀ i ∈ humphriesIndices g, ∀ j ∈ humphriesIndices g, humphriesMeets i j →
        (c' i).IsTransverse (c' j) ∧ ((c' i).range ∩ (c' j).range).ncard = 1) ∧
      (∀ i ∈ humphriesIndices g, ∀ j ∈ humphriesIndices g, i ≠ j → ¬ humphriesMeets i j →
        Disjoint (c' i).range (c' j).range) ∧
      IsHumphriesSystem g (fun i => (c' i).range) ∧
      ∀ i ∈ humphriesIndices g, ∀ (e e' : ℝ × ℝ → S.carrier) (he : IsAnnularBand (𝓡 2) e)
        (he' : IsAnnularBand (𝓡 2) e'),
        IsOrientationPreserving Canon.Skein.Torus.planeManifoldOrientation S.orientation e →
        IsOrientationPreserving Canon.Skein.Torus.planeManifoldOrientation S.orientation e' →
        range (fun x : ℝ => e (x, 0)) = (c i).range →
        range (fun x : ℝ => e' (x, 0)) = (c' i).range →
        Band.twistClass S.orientation he 1 = Band.twistClass S.orientation he' 1 := by
  obtain ⟨c', hiso, hmeet, hdis⟩ := Transversality.exists_isTransverse_system S.orientation
    (humphriesIndices g) (R := humphriesMeets)
    (fun i j h => by unfold humphriesMeets at h ⊢; omega)
    (fun i h => by unfold humphriesMeets at h; omega)
    (fun i j k h₁ h₂ h₃ => by unfold humphriesMeets at h₁ h₂ h₃; omega)
    c hc.crossOnce hc.disjoint
  refine ⟨c', fun i hi j hj h => ⟨(hmeet i hi j hj h).1, ?_⟩, hdis,
    ⟨fun i hi => ?_, fun i hi j hj h => (hmeet i hi j hj h).2, hdis⟩,
    fun i hi e e' he he' hp hp' hr hr' => ?_⟩
  · rw [Set.ncard_def, (hmeet i hi j hj h).2.encard_inter]
    rfl
  · obtain ⟨h, hh, hr⟩ := hiso i
    obtain ⟨φ, hφ⟩ := hh.exists_diffeomorph
    obtain ⟨⟨γ, hγ, hγr⟩, hconn⟩ := hc.isNonseparatingCurve i hi
    refine ⟨⟨φ ∘ γ, φ.toHomeomorph.isEmbedding.comp hγ, ?_⟩, ?_⟩
    · rw [range_comp, hγr, hφ, ← hr]
    · change IsConnected (c' i).rangeᶜ
      rw [hr, ← hφ, ← image_compl_eq (f := ⇑φ) φ.bijective]
      exact hconn.image _ φ.continuous.continuousOn
  · obtain ⟨h, hh, hhr⟩ := hiso i
    exact Transversality.twistClass_eq_of_isIsotopicToIdIn S.orientation hh he he' hp hp'
      (by rw [hr, hr', hhr]) 1

end Surface
