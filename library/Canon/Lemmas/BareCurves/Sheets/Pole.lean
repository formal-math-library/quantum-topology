/-
Superharmonic functions with a logarithmic pole.
-/
import Canon.Lemmas.BareCurves.Sheets.Maximum
import Canon.Lemmas.BareCurves.Sheets.Taut
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.UrysohnsLemma

/-!
# Logarithmic poles

On a compact Riemann surface there is a positive function with a logarithmic pole at a given point
that is superharmonic in a given region, if no component of the surface lies in the region.

## Main result

* `BareCurves.Sheets.exists_pole`: the function.
-/

open BorderedRiemannSurface EuclideanHalfSpace Filter Metric Set TopologicalSpace Topology
open scoped Manifold ContDiff

noncomputable section

namespace BareCurves.Sheets

/-- An open annulus is connected. -/
theorem isPreconnected_annulus {r R : ℝ} (hr : 0 ≤ r) :
    IsPreconnected {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} := by
  have h : {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} =
      (fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) '' (Ioo r R ×ˢ univ) := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(‖z‖, Complex.arg z), ⟨⟨h1, h2⟩, mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨⟨t, θ⟩, ⟨⟨h1, h2⟩, -⟩, rfl⟩
      have : ‖(t : ℂ) * Complex.exp (θ * Complex.I)‖ = t := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (hr.trans_lt h1)]
      exact ⟨by rw [this]; exact h1, by rw [this]; exact h2⟩
  rw [h]
  refine (isPreconnected_Ioo.prod isPreconnected_univ).image _ ?_
  fun_prop

/-- The logarithm of the distance from a point is harmonic off the point. -/
theorem exists_analyticAt_log {z : ℂ} (hz : z ≠ 0) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ ∀ᶠ y in 𝓝 (0 : ℂ), Real.log ‖z + y‖ = (F y).re := by
  have h1 : AnalyticAt ℂ (fun y : ℂ => 1 + y / z) 0 := by fun_prop
  refine ⟨fun y => Real.log ‖z‖ + Complex.log (1 + y / z),
    analyticAt_const.add (h1.clog (by simp)), ?_⟩
  have h2 : ∀ᶠ y in 𝓝 (0 : ℂ), 1 + y / z ≠ 0 :=
    h1.continuousAt.eventually_ne (by simp)
  filter_upwards [h2] with y hy
  rw [Complex.add_re, Complex.log_re, Complex.ofReal_re, ← Real.log_mul (by simpa using hz)
    (by simpa using hy), ← norm_mul]
  congr 2
  field_simp

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S]

/-- A taut function that is `1` on a small disc is less than `1` on a larger circle. -/
theorem IsTaut.exists_lt_one {χ : S → ℝ} (hχ1 : ∀ p, χ p ≤ 1)
    (hb : ∀ p ∈ (𝓡∂ 2).boundary S, χ p = 0) (hc : ∀ p, ∃ q ∈ connectedComponent p, χ q = 0)
    {γ : ℂ → S} {r : ℝ} (hr : 0 < r) (hγ : IsDiscOn γ (4 * r))
    (hγχ : ∀ z ∈ closedBall (0 : ℂ) (4 * r), χ (γ z) = 1) {f w : S → ℝ}
    (hf : ∀ q ∉ γ '' ball 0 (2 * r), f q ≤ 0) (hw : IsTaut f χ w) :
    ∃ m < 1, ∀ z ∈ sphere (0 : ℂ) (3 * r), w (γ z) ≤ m := by
  have hsub : sphere (0 : ℂ) (3 * r) ⊆ closedBall 0 (4 * r) :=
    sphere_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  obtain ⟨z₁, hz₁, hmax⟩ := (isCompact_sphere (0 : ℂ) (3 * r)).exists_isMaxOn
    ⟨((3 * r : ℝ) : ℂ), by simp [abs_of_pos hr]⟩
    ((hγ.continuousOn_comp hw.continuous).mono hsub)
  have hw1 (q : S) : w q ≤ 1 := (hw.le_right q).trans (hχ1 q)
  refine ⟨w (γ z₁), lt_of_le_of_ne (hw1 _) fun h1 => ?_, fun z hz => hmax hz⟩
  -- off the disc the points where `w = 1` form an open set
  have hopen {q : S} (hq : w q = 1) (hq' : q ∉ γ '' closedBall 0 (2 * r)) :
      ∀ᶠ y in 𝓝 q, w y = 1 := by
    have h2 : f q ≤ 0 := hf q fun h => hq' (image_mono ball_subset_closedBall h)
    have h3 : q ∈ (𝓡∂ 2).interior S := by
      by_contra h
      have := hb q (by rwa [← ModelWithCorners.compl_interior])
      linarith [hw.le_right q]
    have h4 := (hw.isSubmean q (by linarith)).eventually_eq h3
      (Eventually.of_forall fun y => hw.continuous.continuousAt)
      (Eventually.of_forall fun y => hq ▸ hw1 y)
    exact h4.mono fun y hy => hy.trans hq
  have hnot {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) (4 * r)) (hz' : 2 * r < ‖z‖) :
      γ z ∉ γ '' closedBall 0 (2 * r) := by
    rintro ⟨y, hy, hyz⟩
    rw [hγ.1 (closedBall_subset_closedBall (by linarith) hy) hz hyz, mem_closedBall_zero_iff] at hy
    linarith
  -- so `w = 1` on the annulus
  have hann : ∀ z : ℂ, 2 * r < ‖z‖ → ‖z‖ < 4 * r → w (γ z) = 1 := by
    let U : Set ℂ := {z | z ∈ ball (0 : ℂ) (4 * r) ∧ ∀ᶠ y in 𝓝 z, w (γ y) = 1}
    have h2 := (isPreconnected_annulus (r := 2 * r) (R := 4 * r)
      (by linarith)).subset_of_closure_inter_subset (u := U) ?_ ?_ ?_
    · exact fun z hz hz' => (h2 ⟨hz, hz'⟩).2.self_of_nhds
    · exact isOpen_ball.inter isOpen_setOfPred_eventually_nhds
    · refine ⟨z₁, ⟨?_, ?_⟩, ?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm.1 hz₁]; linarith
      · rw [mem_sphere_zero_iff_norm.1 hz₁]; linarith
      · rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hz₁]; linarith
      · exact (hγ.continuousAt (hsub hz₁)).eventually (hopen h1 (hnot (hsub hz₁)
          (by rw [mem_sphere_zero_iff_norm.1 hz₁]; linarith)))
    · rintro z ⟨hz, hz1, hz2⟩
      have hzb : z ∈ ball (0 : ℂ) (4 * r) := by simpa using hz2
      have hzc := ball_subset_closedBall hzb
      have h3 : w (γ z) = 1 := by
        have h4 : ContinuousAt (fun y => w (γ y)) z :=
          hw.continuous.continuousAt.comp (hγ.continuousAt hzc)
        have h5 : (𝓝[U] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz
        refine tendsto_nhds_unique (h4.mono_left (nhdsWithin_le_nhds (s := U))) ?_
        exact tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun y hy =>
          hy.2.self_of_nhds.symm)
      exact ⟨hzb, (hγ.continuousAt hzc).eventually (hopen h3 (hnot hzc hz1))⟩
  -- the disc and the points where `w = 1` form a component
  have hclopen : IsClopen (w ⁻¹' {1} ∪ γ '' closedBall 0 (2 * r)) := by
    have hsub2 : closedBall (0 : ℂ) (2 * r) ⊆ closedBall 0 (4 * r) :=
      closedBall_subset_closedBall (by linarith)
    refine ⟨(isClosed_singleton.preimage hw.continuous).union ((isCompact_closedBall _
      _).image_of_continuousOn (hγ.continuousOn.mono hsub2)).isClosed, ?_⟩
    rw [isOpen_iff_mem_nhds]
    intro q hq
    by_cases hq' : q ∈ γ '' closedBall 0 (2 * r)
    · obtain ⟨z, hz, rfl⟩ := hq'
      have hz' : z ∈ ball (0 : ℂ) (4 * r) := closedBall_subset_ball (by linarith) hz
      rw [← (hγ.2 z (ball_subset_closedBall hz')).2, mem_map]
      filter_upwards [isOpen_ball.mem_nhds hz'] with y hy
      by_cases hy' : ‖y‖ ≤ 2 * r
      · exact Or.inr ⟨y, by simpa using hy', rfl⟩
      · exact Or.inl (hann y (not_le.1 hy') (by simpa using hy))
    · exact (hopen (hq.resolve_right hq') hq').mono fun y hy => Or.inl hy
  obtain ⟨q, hq, hq0⟩ := hc (γ 0)
  rcases hclopen.connectedComponent_subset (Or.inr ⟨0, by simp [hr.le], rfl⟩) hq with
    h2 | ⟨z, hz, rfl⟩
  · have h3 : w q = 1 := h2
    linarith [hw.le_right q]
  · rw [hγχ z (closedBall_subset_closedBall (by linarith) hz)] at hq0
    exact one_ne_zero hq0

/-- **A function with a logarithmic pole** that is superharmonic where `χ = 1`. -/
theorem exists_pole [CompactSpace S] {χ : S → ℝ} (hχ : Continuous χ) (hχ0 : ∀ p, 0 ≤ χ p)
    (hχ1 : ∀ p, χ p ≤ 1) (hb : ∀ p ∈ (𝓡∂ 2).boundary S, χ p = 0)
    (hc : ∀ p, ∃ q ∈ connectedComponent p, χ q = 0) {γ : ℂ → S} {r : ℝ} (hr0 : 0 < r)
    (hR : IsDiscOn γ (4 * r)) (hγχ : ∀ z ∈ closedBall (0 : ℂ) (4 * r), χ (γ z) = 1) :
    ∃ η : S → ℝ, (∀ p, 0 ≤ η p) ∧ (∃ c, ∀ z ≠ 0, ‖z‖ ≤ r → η (γ z) = c - Real.log ‖z‖) ∧
      (∀ p ≠ γ 0, ContinuousAt η p) ∧ ∀ p ≠ γ 0, χ p = 1 → IsSubAt (fun q => -η q) p := by
  classical
  -- the potential of a small disc
  obtain ⟨f, hf0, hf1, hf01⟩ := exists_continuous_zero_one_of_isClosed
    (hR.isOpen_image (t := 2 * r) (by linarith)).isClosed_compl
    (hR.isClosed_image (t := r) (by linarith)) (by
      rw [disjoint_compl_left_iff_subset]
      exact image_mono (closedBall_subset_ball (by linarith)))
  have hfχ (p : S) : f p ≤ χ p := by
    by_cases h : p ∈ γ '' ball 0 (2 * r)
    · obtain ⟨z, hz, rfl⟩ := h
      rw [hγχ z (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hz))]
      exact (hf01 _).2
    · exact (hf0 h).trans_le (hχ0 p)
  have hfb : ∀ p ∈ (𝓡∂ 2).boundary S, f p = χ p := fun p hp =>
    le_antisymm (hfχ p) ((hb p hp).trans_le (hf01 p).1)
  have hw := isTaut_taut f.continuous hχ hfχ hfb
  set w := taut f χ
  have hw1 (q : S) : w q ≤ 1 := (hw.le_right q).trans (hχ1 q)
  have hw0 (q : S) : 0 ≤ w q := (hf01 q).1.trans (hw.left_le q)
  have hwr : ∀ z ∈ closedBall (0 : ℂ) r, w (γ z) = 1 := fun z hz =>
    le_antisymm (hw1 _) ((hf1 (mem_image_of_mem γ hz)).symm.trans_le (hw.left_le _))
  have hws {q : S} (hq : χ q = 1) : IsSubAt (fun y => -w y) q := by
    have h1 : ∀ᶠ y in 𝓝 q, ContinuousAt (fun y => -w y) y :=
      Eventually.of_forall fun y => hw.continuous.neg.continuousAt
    rcases (hw1 q).lt_or_eq with h | h
    · exact ⟨h1, hw.isSubmean_neg q (hq ▸ h)⟩
    · exact ⟨h1, isSubmean_of_forall_le h1 (Eventually.of_forall fun y =>
        neg_le_neg (h ▸ hw1 y))⟩
  obtain ⟨m, hm1, hm⟩ := IsTaut.exists_lt_one hχ1 hb hc hr0 hR hγχ (fun q hq => (hf0 hq).le) hw
  have hm0 : 0 ≤ m := (hw0 _).trans (hm ((3 * r : ℝ) : ℂ) (by simp [abs_of_pos hr0]))
  -- the logarithm
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set α := (1 - m) / (4 * Real.log 3) with hα
  have hα0 : 0 < α := div_pos (by linarith) (by positivity)
  let k : ℂ → ℝ := fun z => (1 + m) / 2 + α * (Real.log (3 * r) - Real.log ‖z‖)
  have hk3 {z : ℂ} (hz : ‖z‖ = 3 * r) : m < k z := by
    simp only [k, hz, sub_self, mul_zero, add_zero]
    linarith
  have hk1 {z : ℂ} (hz : ‖z‖ = r) : k z < 1 := by
    have h1 : Real.log (3 * r) - Real.log r = Real.log 3 := by
      rw [Real.log_mul (by norm_num) hr0.ne']
      ring
    have h2 : α * Real.log 3 = (1 - m) / 4 := by
      rw [hα]
      field_simp
    simp only [k, hz, h1, h2]
    linarith
  have hk0 {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ ≤ 3 * r) : 0 ≤ k z := by
    have h1 : Real.log ‖z‖ ≤ Real.log (3 * r) := Real.log_le_log (norm_pos_iff.2 hz0) hz
    have h2 := mul_nonneg hα0.le (sub_nonneg.2 h1)
    simp only [k]
    linarith
  let κ : S → ℝ := fun q => k (Function.invFunOn γ (closedBall 0 (4 * r)) q)
  have hκ {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) (4 * r)) : κ (γ z) = k z := by
    simp only [κ]
    rw [hR.1.leftInvOn_invFunOn hz]
  have hmap {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) (4 * r)) {p : S → Prop} :
      (∀ᶠ q in 𝓝 (γ z), p q) ↔ ∀ᶠ y in 𝓝 z, p (γ y) := by rw [← (hR.2 z hz).2, eventually_map]
  have hκc {z : ℂ} (hz : z ∈ ball (0 : ℂ) (4 * r)) (hz0 : z ≠ 0) : ContinuousAt κ (γ z) := by
    have hzc := ball_subset_closedBall hz
    rw [ContinuousAt, ← (hR.2 z hzc).2, tendsto_map'_iff, hκ hzc]
    have h1 : ContinuousAt k z := by
      refine continuousAt_const.add (continuousAt_const.mul (continuousAt_const.sub ?_))
      exact (continuous_norm.continuousAt).log (norm_ne_zero_iff.2 hz0)
    refine h1.tendsto.congr' ?_
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy using (hκ (ball_subset_closedBall hy)).symm
  have hκh {z : ℂ} (hz : z ∈ ball (0 : ℂ) (4 * r)) (hz0 : z ≠ 0) :
      IsSubAt (fun y => -κ y) (γ z) := by
    have hzc := ball_subset_closedBall hz
    have hev : ∀ᶠ y in 𝓝 z, κ (γ y) = k y := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy using hκ (ball_subset_closedBall hy)
    constructor
    · refine (hmap hzc).2 ?_
      filter_upwards [isOpen_ball.mem_nhds hz, isOpen_compl_singleton.mem_nhds hz0] with y h1 h2
      exact (hκc h1 h2).neg
    · obtain ⟨F, hF, hF'⟩ := exists_analyticAt_log hz0
      have h1 : AnalyticAt ℂ (fun y => -((((1 + m) / 2 : ℝ) : ℂ) +
          (α : ℂ) * ((Real.log (3 * r) : ℝ) - F y))) 0 := by fun_prop
      have hadd : Tendsto (fun y : ℂ => z + y) (𝓝 0) (𝓝 z) := by
        have : Continuous fun y : ℂ => z + y := by fun_prop
        simpa using this.tendsto 0
      have h2 := isSubmean_of_re (s := fun y => -κ y) (hR.2 z hzc).1 h1 (by
        filter_upwards [hF', hadd.eventually hev] with y h3 h4
        rw [h4, Complex.neg_re, Complex.add_re, Complex.re_ofReal_mul,
          Complex.sub_re, ← h3, Complex.ofReal_re, Complex.ofReal_re])
      simpa using h2
  let η : S → ℝ := fun q => if q ∈ γ '' closedBall 0 r then κ q else
    if q ∈ γ '' closedBall 0 (3 * r) then min (w q) (κ q) else w q
  have hnot {z : ℂ} {t : ℝ} (hz : z ∈ closedBall (0 : ℂ) (4 * r)) (ht : t ≤ 4 * r) (hz' : t < ‖z‖) :
      γ z ∉ γ '' closedBall 0 t := by
    rintro ⟨y, hy, hyz⟩
    rw [hR.1 (closedBall_subset_closedBall ht hy) hz hyz, mem_closedBall_zero_iff] at hy
    linarith
  have hηz {z : ℂ} (hz : ‖z‖ ≤ 4 * r) : η (γ z) = if ‖z‖ ≤ r then k z else
      if ‖z‖ ≤ 3 * r then min (w (γ z)) (k z) else w (γ z) := by
    have hz' : z ∈ closedBall (0 : ℂ) (4 * r) := by simpa using hz
    have h1 (t : ℝ) (ht : t ≤ 4 * r) : γ z ∈ γ '' closedBall 0 t ↔ ‖z‖ ≤ t :=
      ⟨fun h => not_lt.1 fun h' => hnot hz' ht h' h, fun h => ⟨z, by simpa using h, rfl⟩⟩
    simp only [η, h1 r (by linarith), h1 (3 * r) (by linarith), hκ hz']
  have hwγ {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) (4 * r)) : ContinuousAt (fun y => w (γ y)) z :=
    hw.continuous.continuousAt.comp (hR.continuousAt hz)
  have hkc {z : ℂ} (hz : z ≠ 0) : ContinuousAt k z :=
    continuousAt_const.add (continuousAt_const.mul (continuousAt_const.sub
      (continuous_norm.continuousAt.log (norm_ne_zero_iff.2 hz))))
  -- the three forms of the function
  have hnear {z : ℂ} (hz : ‖z‖ < 4 * r) : ∀ᶠ y in 𝓝 z, ‖y‖ ≤ 4 * r :=
    (continuous_norm.continuousAt.eventually (gt_mem_nhds hz)).mono fun y hy => le_of_lt hy
  have hcases (q : S) (hq : q ≠ γ 0) :
      ContinuousAt η q ∧ (χ q = 1 → IsSubAt (fun y => -η y) q) := by
    have hwc (h : η =ᶠ[𝓝 q] w) : ContinuousAt η q ∧ (χ q = 1 → IsSubAt (fun y => -η y) q) :=
      ⟨hw.continuous.continuousAt.congr h.symm, fun h1 => (hws h1).congr
        (h.symm.mono fun y hy => congrArg Neg.neg hy)⟩
    by_cases hq' : q ∈ γ '' closedBall 0 (3 * r)
    · obtain ⟨z, hz, rfl⟩ := hq'
      rw [mem_closedBall_zero_iff] at hz
      have hz0 : z ≠ 0 := fun h => hq (by rw [h])
      have hz4 : ‖z‖ < 4 * r := by linarith
      have hzb : z ∈ ball (0 : ℂ) (4 * r) := by simpa using hz4
      have hzc := ball_subset_closedBall hzb
      have hκ1 := hκc hzb hz0
      have hκ2 := hκh hzb hz0
      have hκη (h : η =ᶠ[𝓝 (γ z)] κ) :
          ContinuousAt η (γ z) ∧ (χ (γ z) = 1 → IsSubAt (fun y => -η y) (γ z)) :=
        ⟨hκ1.congr h.symm, fun _ => hκ2.congr (h.symm.mono fun y hy => congrArg Neg.neg hy)⟩
      have hκ4 : ∀ᶠ y in 𝓝 z, κ (γ y) = k y :=
        (hnear hz4).mono fun y hy => hκ (by simpa using hy)
      rcases lt_trichotomy ‖z‖ r with h | h | h
      · refine hκη ((hmap hzc).2 ?_)
        filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds h), hnear hz4,
          hκ4] with y h1 h2 h3
        rw [hηz h2, if_pos (le_of_lt h1), h3]
      · refine hκη ((hmap hzc).2 ?_)
        have h4 : k z < w (γ z) := by
          rw [hwr z (by simp [h])]
          exact hk1 h
        filter_upwards [(hkc hz0).eventually_lt (hwγ hzc) h4, hnear hz4, hκ4,
          continuous_norm.continuousAt.eventually (gt_mem_nhds (by linarith : ‖z‖ < 3 * r))] with
          y h1 h2 h3 h5
        rw [hηz h2, if_pos (le_of_lt h5), min_eq_right h1.le, ite_self, h3]
      rcases hz.lt_or_eq with h' | h'
      · have h4 : η =ᶠ[𝓝 (γ z)] fun y => min (w y) (κ y) := by
          refine (hmap hzc).2 ?_
          filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h), hnear hz4, hκ4,
            continuous_norm.continuousAt.eventually (gt_mem_nhds h')] with y h1 h2 h3 h5
          rw [hηz h2, if_neg (not_le.2 h1), if_pos (le_of_lt h5), h3]
        have h5 : ContinuousAt (fun y => min (w y) (κ y)) (γ z) :=
          hw.continuous.continuousAt.min hκ1
        refine ⟨h5.congr h4.symm, fun h6 => ?_⟩
        have h8 : IsSubAt (fun y => -min (w y) (κ y)) (γ z) := by
          have h9 : ∀ᶠ y in 𝓝 (γ z), ContinuousAt (fun y => -min (w y) (κ y)) y :=
            hκ2.1.mono fun y hy => (hw.continuous.continuousAt.min
              (hy.neg.congr (Eventually.of_forall fun x => neg_neg (κ x)))).neg
          rcases le_total (w (γ z)) (κ (γ z)) with h10 | h10
          · exact (hws h6).of_le h9 (Eventually.of_forall fun y => neg_le_neg (min_le_left _ _))
              (neg_le_neg (by rw [min_eq_left h10]))
          · exact hκ2.of_le h9 (Eventually.of_forall fun y => neg_le_neg (min_le_right _ _))
              (neg_le_neg (by rw [min_eq_right h10]))
        exact h8.congr (h4.symm.mono fun y hy => congrArg Neg.neg hy)
      · refine hwc ((hmap hzc).2 ?_)
        have h4 : w (γ z) < k z := (hm z (by simpa using h')).trans_lt (hk3 h')
        filter_upwards [(hwγ hzc).eventually_lt (hkc hz0) h4, hnear hz4,
          continuous_norm.continuousAt.eventually (lt_mem_nhds h)] with y h1 h2 h3
        rw [hηz h2, if_neg (not_le.2 h3), min_eq_left h1.le, ite_self]
    · refine hwc (mem_of_superset ((hR.isClosed_image (by linarith)).isOpen_compl.mem_nhds hq')
        fun y hy => ?_)
      exact (if_neg fun h => hy (image_mono (closedBall_subset_closedBall (by linarith)) h)).trans
        (if_neg hy)
  have hη0 (q : S) (hq0 : q ≠ γ 0) : 0 ≤ η q := by
    by_cases hq : q ∈ γ '' closedBall 0 (3 * r)
    · obtain ⟨z, hz, rfl⟩ := hq
      rw [mem_closedBall_zero_iff] at hz
      have hz0 : z ≠ 0 := fun h => hq0 (by rw [h])
      rw [hηz (by linarith)]
      split_ifs
      · exact hk0 hz0 hz
      · exact le_min (hw0 _) (hk0 hz0 hz)
    · rw [show η q = w q from (if_neg fun h => hq (image_mono (closedBall_subset_closedBall
        (by linarith)) h)).trans (if_neg hq)]
      exact hw0 q
  have hη' {q : S} (hq : q ≠ γ 0) : η =ᶠ[𝓝 q] fun y => max (η y) 0 := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hq] with y hy
    exact (max_eq_left (hη0 y hy)).symm
  have hα1 := inv_nonneg.2 hα0.le
  have hcont (q : S) (hq : q ≠ γ 0) : ContinuousAt (fun q => α⁻¹ * max (η q) 0) q :=
    continuousAt_const.mul ((hcases q hq).1.congr (hη' hq))
  refine ⟨fun q => α⁻¹ * max (η q) 0, fun q => mul_nonneg hα1 (le_max_right _ _),
    ⟨α⁻¹ * ((1 + m) / 2) + Real.log (3 * r), fun z hz hzr => ?_⟩, hcont, fun q hq h => ?_⟩
  · have h1 : η (γ z) = k z := by rw [hηz (by linarith), if_pos hzr]
    simp only [h1, max_eq_left (hk0 hz (by linarith)), k]
    field_simp
    ring
  · refine (((hcases q hq).2 h).const_mul hα1).congr ((hη' hq).mono fun y hy => ?_)
    simp only [← hy]
    ring

end BareCurves.Sheets
