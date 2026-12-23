/-
The region between two graphs in a positive band as a triangular region.
-/
import Canon.Lemmas.FloerAnalysis.HS.Proofs.OrientedTriangle
import Canon.Lemmas.FloerAnalysis.ISO.BandOrientation

/-!
# Regions between two graphs

In a positive band let two graphs meet over the ends of an interval shorter than a turn and one
lie below the other between.  The closed region between them, with a further point marked on the
lower graph, is a triangular region: the three vertices follow each other counterclockwise as the
left end, the marked point and the right end.

## Main results

* `FloerAnalysis.Isotopy.IsBand.exists_isTriangleRegion`: the triangular region.
-/

open Set Filter Topology Metric Function HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Isotopy

/-- The points over `[L, R]` between the graphs of `lo` and `hi`. -/
def betweenGraphs (L R : ℝ) (lo hi : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc L R ∧ lo p.1 ≤ p.2 ∧ p.2 ≤ hi p.1}

/-- The angle over a point of the closed disc, running over `[L, R]` with the imaginary part. -/
def regionAngle (L R : ℝ) (z : ℂ) : ℝ :=
  (L + R) / 2 + (R - L) / 2 * z.im

/-- The height between the graphs over a point of the closed disc: the right half of the circle
goes to the lower graph and the left half to the upper one. -/
def regionHeight (L R : ℝ) (lo hi : ℝ → ℝ) (z : ℂ) : ℝ :=
  (lo (regionAngle L R z) + hi (regionAngle L R z)) / 2 +
    (hi (regionAngle L R z) - lo (regionAngle L R z)) / 2 * (-z.re / √(1 - z.im ^ 2))

variable {L R : ℝ} {lo hi : ℝ → ℝ}

/-- The horizontal factor of a point of the closed disc is at most one. -/
theorem abs_neg_re_div_le {z : ℂ} (hz : ‖z‖ ≤ 1) : |(-z.re / √(1 - z.im ^ 2))| ≤ 1 := by
  have h : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have := Complex.sq_norm z
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg z]
  rw [abs_div, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine div_le_one_of_le₀ ?_ (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

/-- The angle of a point of the closed disc lies in `[L, R]`. -/
theorem regionAngle_mem (hLR : L ≤ R) {z : ℂ} (hz : ‖z‖ ≤ 1) : regionAngle L R z ∈ Icc L R := by
  have := abs_le.1 ((Complex.abs_im_le_norm z).trans hz)
  simp only [regionAngle, mem_Icc]
  constructor <;> nlinarith

/-- On the circle the height is that of the lower graph on the right and of the upper one on the
left. -/
theorem regionHeight_of_norm_eq_one (hL : lo L = hi L) (hR : lo R = hi R) {z : ℂ} (hz : ‖z‖ = 1) :
    (0 ≤ z.re → regionHeight L R lo hi z = lo (regionAngle L R z)) ∧
      (z.re ≤ 0 → regionHeight L R lo hi z = hi (regionAngle L R z)) := by
  have h : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at this
    linarith
  have hs : √(1 - z.im ^ 2) = |z.re| := by
    rw [show 1 - z.im ^ 2 = z.re ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  by_cases h0 : z.re = 0
  · have he : lo (regionAngle L R z) = hi (regionAngle L R z) := by
      have : z.im = 1 ∨ z.im = -1 := sq_eq_one_iff.1 (by rw [h0] at h; linarith)
      rcases this with h1 | h1
      · rw [show regionAngle L R z = R by simp [regionAngle, h1]; ring, hR]
      · rw [show regionAngle L R z = L by simp [regionAngle, h1]; ring, hL]
    simp only [regionHeight, he, h0, neg_zero, zero_div, mul_zero, add_zero]
    constructor <;> intro <;> ring
  · constructor <;> intro hre
    · rw [regionHeight, hs, abs_of_nonneg hre, neg_div, div_self h0]
      ring
    · rw [regionHeight, hs, abs_of_nonpos hre, div_self (neg_ne_zero.2 h0)]
      ring

/-- The coordinates of the region are continuous on the closed disc. -/
theorem continuousOn_regionHeight (hLR : L ≤ R) (hlo : ContinuousOn lo (Icc L R))
    (hhi : ContinuousOn hi (Icc L R)) (hL : lo L = hi L) (hR : lo R = hi R) :
    ContinuousOn (regionHeight L R lo hi) (closedBall 0 1) := by
  have hT : ContinuousOn (regionAngle L R) (closedBall 0 1) := by
    unfold regionAngle
    fun_prop
  have hmaps : MapsTo (regionAngle L R) (closedBall 0 1) (Icc L R) := fun z hz =>
    regionAngle_mem hLR (mem_closedBall_zero_iff.1 hz)
  have h1 := hlo.comp hT hmaps
  have h2 := hhi.comp hT hmaps
  intro z hz
  have hz1 := mem_closedBall_zero_iff.1 hz
  refine ((h1 z hz).add (h2 z hz)).div_const 2 |>.add ?_
  by_cases h : z.im ^ 2 < 1
  · refine (((h2 z hz).sub (h1 z hz)).div_const 2).mul ?_
    refine (Complex.continuous_re.neg.continuousWithinAt).div ?_
      (Real.sqrt_pos.2 (by linarith)).ne'
    exact (Continuous.continuousWithinAt (by fun_prop))
  · have hh : (hi (regionAngle L R z) - lo (regionAngle L R z)) / 2 = 0 := by
      have := abs_le.1 ((Complex.abs_im_le_norm z).trans hz1)
      have : z.im = 1 ∨ z.im = -1 := sq_eq_one_iff.1 (by nlinarith)
      rcases this with h' | h'
      · rw [show regionAngle L R z = R by simp [regionAngle, h']; ring, hR]
        simp
      · rw [show regionAngle L R z = L by simp [regionAngle, h']; ring, hL]
        simp
    rw [ContinuousWithinAt, hh, zero_mul]
    have hw : ContinuousWithinAt
        (fun w => (hi (regionAngle L R w) - lo (regionAngle L R w)) / 2) (closedBall 0 1) z :=
      ((h2 z hz).sub (h1 z hz)).div_const 2
    have hw' : Tendsto (fun w => (hi (regionAngle L R w) - lo (regionAngle L R w)) / 2)
        (𝓝[closedBall 0 1] z) (𝓝 0) := hh ▸ hw
    refine squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.1 hw')
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_neg_re_div_le (mem_closedBall_zero_iff.1 hw))

/-- The coordinates of the closed disc fill the region. -/
theorem image_regionCoord (hLR : L < R) (hlt : ∀ t ∈ Ioo L R, lo t < hi t) (hL : lo L = hi L)
    (hR : lo R = hi R) :
    (fun z => (regionAngle L R z, regionHeight L R lo hi z)) '' closedBall 0 1 =
      betweenGraphs L R lo hi := by
  have hle : ∀ t ∈ Icc L R, lo t ≤ hi t := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, hL]
    · rcases eq_or_lt_of_le ht.2 with h' | h'
      · rw [h', hR]
      · exact (hlt t ⟨h, h'⟩).le
  refine Subset.antisymm ?_ fun p ⟨hp, hlp, hph⟩ => ?_
  · rintro _ ⟨z, hz, rfl⟩
    have hm := regionAngle_mem hLR.le (mem_closedBall_zero_iff.1 hz)
    have hq := abs_le.1 (abs_neg_re_div_le (mem_closedBall_zero_iff.1 hz))
    have := hle _ hm
    refine ⟨hm, ?_, ?_⟩ <;> simp only [regionHeight] <;> nlinarith
  set x := (2 * p.1 - L - R) / (R - L) with hxdef
  have hd : 0 < R - L := by linarith
  have hx : -1 ≤ x ∧ x ≤ 1 := by
    rw [hxdef, le_div_iff₀ hd, div_le_iff₀ hd]
    constructor <;> linarith [hp.1, hp.2]
  have hT : ∀ y : ℝ, regionAngle L R ⟨y, x⟩ = p.1 := fun y => by
    simp only [regionAngle, hxdef]
    field_simp
    ring
  rcases eq_or_lt_of_le (hle _ hp) with heq | hlt'
  · refine ⟨⟨0, x⟩, ?_, Prod.ext (hT 0) ?_⟩
    · rw [mem_closedBall_zero_iff]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simpa using abs_le.2 hx
    · simp only [regionHeight, hT, heq, neg_zero, zero_div, mul_zero, add_zero]
      linarith
  set q := 2 * (p.2 - lo p.1) / (hi p.1 - lo p.1) - 1 with hqdef
  have hd' : 0 < hi p.1 - lo p.1 := by linarith
  have hq : q ^ 2 ≤ 1 := by
    have : -1 ≤ q ∧ q ≤ 1 := by
      simp only [hqdef, neg_le_sub_iff_le_add, sub_le_iff_le_add]
      rw [le_add_iff_nonneg_left, div_le_iff₀ hd']
      exact ⟨div_nonneg (by linarith) hd'.le, by linarith⟩
    nlinarith
  have hx2 : 0 ≤ 1 - x ^ 2 := by nlinarith
  refine ⟨⟨-(q * √(1 - x ^ 2)), x⟩, ?_, Prod.ext (hT _) ?_⟩
  · rw [mem_closedBall_zero_iff]
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [Real.sq_sqrt hx2]
  · have hne : √(1 - x ^ 2) ≠ 0 := by
      intro h0
      have : x = 1 ∨ x = -1 := sq_eq_one_iff.1
        (by have := (Real.sqrt_eq_zero hx2).1 h0; linarith)
      rcases this with h1 | h1 <;> rw [hxdef, div_eq_iff hd.ne'] at h1
      · rw [show p.1 = R by linarith, hR] at hlt'
        exact lt_irrefl _ hlt'
      · rw [show p.1 = L by linarith, hL] at hlt'
        exact lt_irrefl _ hlt'
    simp only [regionHeight, hT, neg_neg, mul_div_cancel_right₀ _ hne, hqdef]
    field_simp
    ring

/-- The coordinates of the closed disc are injective. -/
theorem injOn_regionCoord (hLR : L < R) (hlt : ∀ t ∈ Ioo L R, lo t < hi t) :
    InjOn (fun z => (regionAngle L R z, regionHeight L R lo hi z)) (closedBall 0 1) := by
  intro z hz w hw h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have him : z.im = w.im := by
    simp only [regionAngle] at h1
    have : (R - L) / 2 * (z.im - w.im) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h' <;> linarith
  refine Complex.ext ?_ him
  have hz1 := mem_closedBall_zero_iff.1 hz
  have hw1 := mem_closedBall_zero_iff.1 hw
  by_cases hx : z.im ^ 2 < 1
  · have hi' : -1 < z.im ∧ z.im < 1 := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 hx)
    have hT : regionAngle L R z ∈ Ioo L R := by
      simp only [regionAngle, mem_Ioo]
      constructor <;> nlinarith
    have hpos := hlt _ hT
    have hs : 0 < √(1 - z.im ^ 2) := Real.sqrt_pos.2 (by linarith)
    rw [regionHeight, regionHeight, ← h1, ← him, add_left_cancel_iff,
      mul_right_inj' (by linarith), div_left_inj' hs.ne', neg_inj] at h2
    exact h2
  · have key : ∀ u : ℂ, ‖u‖ ≤ 1 → 1 ≤ u.im ^ 2 → u.re = 0 := fun u hu hu' => by
      have h3 : u.re ^ 2 + u.im ^ 2 ≤ 1 := by
        have := Complex.sq_norm u
        rw [Complex.normSq_apply] at this
        nlinarith [norm_nonneg u]
      nlinarith
    rw [key z hz1 (not_lt.1 hx), key w hw1 (him ▸ not_lt.1 hx)]

/-- Over an interior angle where the two functions have derivatives the coordinates of the disc
have a derivative of positive determinant. -/
theorem exists_hasFDerivAt_regionCoord {t : ℝ} (hLR : L < R) (ht : t ∈ Ioo L R)
    (hlt : lo t < hi t) (hdlo : DifferentiableAt ℝ lo t) (hdhi : DifferentiableAt ℝ hi t) :
    ∃ a : ℂ, ‖a‖ < 1 ∧ regionAngle L R a = t ∧ ∃ A : ℂ →L[ℝ] ℝ × ℝ,
      HasFDerivAt (fun z => (regionAngle L R z, regionHeight L R lo hi z)) A a ∧
        0 < (A 1).1 * (A Complex.I).2 - (A 1).2 * (A Complex.I).1 := by
  set x := (2 * t - L - R) / (R - L) with hxdef
  have hd : 0 < R - L := by linarith
  have hx : x ^ 2 < 1 := by
    rw [sq_lt_one_iff_abs_lt_one, abs_lt, hxdef, lt_div_iff₀ hd, div_lt_iff₀ hd]
    constructor <;> linarith [ht.1, ht.2]
  set a : ℂ := ⟨0, x⟩
  have hT : regionAngle L R a = t := by
    simp only [regionAngle, a, hxdef]
    field_simp
    ring
  have hTd : HasFDerivAt (regionAngle L R) (((R - L) / 2) • Complex.imCLM) a :=
    (Complex.imCLM.hasFDerivAt.const_mul _).const_add _
  have hlo' := HasDerivAt.comp_hasFDerivAt (h₂ := lo) a (hT.symm ▸ hdlo.hasDerivAt) hTd
  have hhi' := HasDerivAt.comp_hasFDerivAt (h₂ := hi) a (hT.symm ▸ hdhi.hasDerivAt) hTd
  have hsq : DifferentiableAt ℝ (fun z : ℂ => (√(1 - z.im ^ 2))⁻¹) a := by
    have h0 : (1 : ℝ) - a.im ^ 2 ≠ 0 := by simp only [a]; linarith
    have h1 : √(1 - a.im ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by simp only [a]; linarith)).ne'
    exact (((differentiableAt_const _).sub
      ((Complex.imCLM.differentiableAt).pow 2)).sqrt h0).inv h1
  have hq : HasFDerivAt (fun z : ℂ => -z.re / √(1 - z.im ^ 2))
      ((√(1 - x ^ 2))⁻¹ • -Complex.reCLM) a := by
    have h := (Complex.reCLM.hasFDerivAt (x := a)).neg.mul hsq.hasFDerivAt
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    · simp [a]
    · simp [div_eq_mul_inv]
  have hy := ((hlo'.add hhi').mul_const (2⁻¹ : ℝ)).add
    (((hhi'.sub hlo').mul_const (2⁻¹ : ℝ)).mul hq)
  refine ⟨a, ?_, hT, _, hTd.prodMk (hy.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)), ?_⟩
  · rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_lt' one_pos]
    simp [a]
    nlinarith
  · simp [regionHeight, div_eq_mul_inv]
  · have hs : 0 < (√(1 - x ^ 2))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by linarith))
    simp [a, hT]
    positivity

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [PreconnectedSpace S]
  {G : ℝ × ℝ → S}

/-- **A region between two graphs is a triangle.**  In a positive band the graphs of `lo` and
`hi` meet over `L` and `R`, less than a turn apart, `lo` is below between, both have derivatives at
an angle between, and `m` is an angle between.  The curves `A` meet the region only on the lower
graph up to `m`, the curves `B` only on the rest of the boundary. -/
theorem IsBand.exists_isTriangleRegion (hG : IsBand G) (hpos : IsPositiveAt G 0) {m : ℝ}
    (hLm : L < m) (hmR : m < R) (hturn : R - L < 2 * π) (hlo : ContinuousOn lo (Icc L R))
    (hhi : ContinuousOn hi (Icc L R)) (hbd : ∀ t ∈ Icc L R, |lo t| < 1 ∧ |hi t| < 1)
    (hL : lo L = hi L) (hR : lo R = hi R) (hlt : ∀ t ∈ Ioo L R, lo t < hi t) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo L R) (hdlo : DifferentiableAt ℝ lo t₀) (hdhi : DifferentiableAt ℝ hi t₀)
    {A B : Set S} (hA : ∀ p ∈ betweenGraphs L R lo hi, G p ∈ A → p.2 = lo p.1 ∧ p.1 ≤ m)
    (hB : ∀ p ∈ betweenGraphs L R lo hi, G p ∈ B → p.2 = lo p.1 ∧ m ≤ p.1 ∨ p.2 = hi p.1) :
    ∃ (Φ : S → ℂ) (Ψ : ℂ → S), IsTriangleRegion (G '' betweenGraphs L R lo hi) A B Φ Ψ ∧
      Ψ (-Complex.I) = G (L, lo L) ∧ Ψ Complex.I = G (m, lo m) ∧ Ψ (-1) = G (R, lo R) ∧
      (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → Ψ z ∈ (fun t => G (t, lo t)) '' Icc L m) ∧
      (∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → Ψ z ∈ (fun t => G (t, lo t)) '' Icc m R) ∧
      ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 → Ψ z ∈ (fun t => G (t, hi t)) '' Icc L R := by
  have hLR : L < R := hLm.trans hmR
  set c : ℂ → ℝ × ℝ := fun z => (regionAngle L R z, regionHeight L R lo hi z) with hcdef
  set e : ℂ → S := fun z => G (c z)
  have himg := image_regionCoord hLR hlt hL hR
  have hsub : ∀ p ∈ betweenGraphs L R lo hi, |p.2| < 1 := fun p ⟨hp, h1, h2⟩ => by
    obtain ⟨ha, hb⟩ := hbd _ hp
    rw [abs_lt] at ha hb ⊢
    constructor <;> linarith
  have hcm : ∀ z ∈ closedBall (0 : ℂ) 1, c z ∈ betweenGraphs L R lo hi := fun z hz =>
    himg.le (mem_image_of_mem c hz)
  have hcc : ContinuousOn c (closedBall 0 1) :=
    (by unfold regionAngle; fun_prop : ContinuousOn (regionAngle L R) _).prodMk
      (continuousOn_regionHeight hLR.le hlo hhi hL hR)
  have he : ContinuousOn e (closedBall 0 1) := hG.contMDiff.continuous.comp_continuousOn hcc
  have hinj : InjOn e (closedBall 0 1) := fun z hz w hw h => injOn_regionCoord hLR hlt hz hw
    (hG.injOn hsub (fun p hp q hq => by
      rw [abs_lt]
      constructor <;> linarith [hp.1.1, hp.1.2, hq.1.1, hq.1.2]) (hcm z hz) (hcm w hw) h)
  obtain ⟨ho, hne⟩ := isOpen_image_ball_and_ne_univ he hinj
  -- the inner point
  obtain ⟨a, ha, hat, D, hD, hdet⟩ :=
    exists_hasFDerivAt_regionCoord hLR ht₀ (hlt _ ht₀) hdlo hdhi
  have hΓ : HasFDerivAt (fun r => chartAt ℂ (e a) (G r))
      (fderiv ℝ (fun r => chartAt ℂ (e a) (G r)) (c a)) (c a) :=
    ((HS.contDiffAt_chart_band hG (mem_chart_source ℂ (e a))).differentiableAt
      one_ne_zero).hasFDerivAt
  have hL' : HasFDerivAt (chartAt ℂ (e a) ∘ e)
      ((fderiv ℝ (fun r => chartAt ℂ (e a) (G r)) (c a)).comp D) a := hΓ.comp a hD
  have hposL : 0 < signedArea (((fderiv ℝ (fun r => chartAt ℂ (e a) (G r)) (c a)).comp D) 1)
      (((fderiv ℝ (fun r => chartAt ℂ (e a) (G r)) (c a)).comp D) Complex.I) := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, signedArea_map]
    exact mul_pos hdet (hG.bandArea_pos hpos (hsub _ (hcm a (mem_closedBall_zero_iff.2 ha.le))))
  -- the arcs
  set θ := Real.arcsin ((2 * m - L - R) / (R - L)) with hθ
  have hd : 0 < R - L := by linarith
  have hxm : (2 * m - L - R) / (R - L) ∈ Ioo (-1 : ℝ) 1 := by
    rw [mem_Ioo, lt_div_iff₀ hd, div_lt_iff₀ hd]
    constructor <;> linarith
  have hθ1 : -(π / 2) < θ := Real.neg_pi_div_two_lt_arcsin.2 hxm.1
  have hθ2 : θ < π / 2 := Real.arcsin_lt_pi_div_two.2 hxm.2
  have hsin : ∀ s, regionAngle L R (NICE.circlePoint s) = (L + R) / 2 + (R - L) / 2 * Real.sin s :=
    fun s => by simp [regionAngle, NICE.circlePoint, Complex.exp_ofReal_mul_I_im]
  have hTm : regionAngle L R (NICE.circlePoint θ) = m := by
    rw [hsin, hθ, Real.sin_arcsin hxm.1.le hxm.2.le]
    field_simp
    ring
  have hre : ∀ s, (NICE.circlePoint s).re = Real.cos s := fun s => by
    simp [NICE.circlePoint, Complex.exp_ofReal_mul_I_re]
  have hval := fun s => regionHeight_of_norm_eq_one (lo := lo) (hi := hi) hL hR
    (NICE.norm_circlePoint s)
  have hmono : ∀ s s', -(π / 2) ≤ s → s ≤ s' → s' ≤ π / 2 →
      regionAngle L R (NICE.circlePoint s) ≤ regionAngle L R (NICE.circlePoint s') :=
    fun s s' h1 h2 h3 => by
      rw [hsin, hsin]
      have := Real.sin_le_sin_of_le_of_le_pi_div_two h1 h3 h2
      nlinarith
  have hT0 : regionAngle L R (NICE.circlePoint (-(π / 2))) = L := by
    rw [hsin, Real.sin_neg, Real.sin_pi_div_two]; ring
  have hT2 : regionAngle L R (NICE.circlePoint (π / 2)) = R := by
    rw [hsin, Real.sin_pi_div_two]; ring
  have hlow : ∀ s ∈ Icc (-(π / 2)) (π / 2), e (NICE.circlePoint s) =
      G (regionAngle L R (NICE.circlePoint s), lo (regionAngle L R (NICE.circlePoint s))) :=
    fun s hs => by
      simp only [e, hcdef, (hval s).1 (by rw [hre]; exact Real.cos_nonneg_of_mem_Icc hs)]
  have hx : ∀ p ∈ betweenGraphs L R lo hi, ∃ s ∈ Icc (-(π / 2)) (π / 2),
      regionAngle L R (NICE.circlePoint s) = p.1 := fun p hp => by
    refine ⟨Real.arcsin ((2 * p.1 - L - R) / (R - L)), Real.arcsin_mem_Icc _, ?_⟩
    rw [hsin, Real.sin_arcsin]
    · field_simp
      ring
    · rw [le_div_iff₀ hd]; linarith [hp.1.1]
    · rw [div_le_iff₀ hd]; linarith [hp.1.2]
  have hπ := Real.pi_pos
  have hAarc : e '' closedBall 0 1 ∩ A ⊆ e '' NICE.arc (-(π / 2)) θ := by
    rintro _ ⟨⟨z, hz, rfl⟩, hzA⟩
    obtain ⟨h1, h2⟩ := hA (c z) (hcm z hz) hzA
    obtain ⟨s, hs, hsT⟩ := hx _ (hcm z hz)
    rcases le_or_gt s θ with hle | hgt
    · refine ⟨_, ⟨s, ⟨hs.1, hle⟩, rfl⟩, ?_⟩
      rw [hlow s hs, hsT, ← h1]
    · refine ⟨_, ⟨θ, ⟨hθ1.le, le_rfl⟩, rfl⟩, ?_⟩
      have : (c z).1 = m :=
        le_antisymm h2 (hsT ▸ hTm ▸ hmono θ s hθ1.le hgt.le hs.2)
      rw [hlow θ ⟨hθ1.le, hθ2.le⟩, hTm, ← this, ← h1]
  have hBarc : e '' closedBall 0 1 ∩ B ⊆ e '' NICE.arc θ (3 * π / 2) := by
    rintro _ ⟨⟨z, hz, rfl⟩, hzB⟩
    obtain ⟨s, hs, hsT⟩ := hx _ (hcm z hz)
    rcases hB (c z) (hcm z hz) hzB with ⟨h1, h2⟩ | h1
    · rcases le_or_gt θ s with hle | hgt
      · refine ⟨_, ⟨s, ⟨hle, by linarith [hs.2]⟩, rfl⟩, ?_⟩
        rw [hlow s hs, hsT, ← h1]
      · refine ⟨_, ⟨θ, ⟨le_rfl, by linarith⟩, rfl⟩, ?_⟩
        have : (c z).1 = m := le_antisymm (hsT ▸ hTm ▸ hmono s θ hs.1 hgt.le hθ2.le) h2
        rw [hlow θ ⟨hθ1.le, hθ2.le⟩, hTm, ← this, ← h1]
    · refine ⟨_, ⟨π - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, rfl⟩, ?_⟩
      have hT' : regionAngle L R (NICE.circlePoint (π - s)) = (c z).1 := by
        rw [hsin, Real.sin_pi_sub, ← hsin, hsT]
      have hh := (hval (π - s)).2 (by
        rw [hre, Real.cos_pi_sub]; linarith [Real.cos_nonneg_of_mem_Icc hs])
      show G (c (NICE.circlePoint (π - s))) = G (c z)
      exact congrArg G (Prod.ext hT' (hh.trans ((congrArg hi hT').trans h1.symm)))
  obtain ⟨Φ, Ψ, hR', v0, v1, v2, s0, s1, s2⟩ := exists_isTriangleRegion_of_positive he hinj ho hne
    ha hL' hposL hθ1 hθ2 (by linarith) hAarc hBarc
  have himage : e '' closedBall 0 1 = G '' betweenGraphs L R lo hi := by
    rw [← himg, image_image]
  have hcI : NICE.circlePoint (-(π / 2)) = -Complex.I := ModelDisk.exp_neg_pi_div_two_mul_I
  refine ⟨Φ, Ψ, himage ▸ hR', ?_, ?_, ?_, fun z hz hre' => ?_, fun z hz hre' him => ?_,
    fun z hz hre' him => ?_⟩
  · rw [v0, ← hcI, hlow _ ⟨le_rfl, by linarith⟩, hT0]
  · rw [v1, hlow θ ⟨hθ1.le, hθ2.le⟩, hTm]
  · rw [v2, hlow _ ⟨by linarith, le_rfl⟩, hT2]
  · obtain ⟨_, ⟨s, hs, rfl⟩, hzs⟩ := s0 z hz hre'
    rw [hlow s ⟨hs.1, by linarith [hs.2]⟩] at hzs
    exact ⟨_, ⟨hT0.symm.le.trans (hmono _ s le_rfl hs.1 (by linarith [hs.2])),
      hTm ▸ hmono s θ hs.1 hs.2 hθ2.le⟩, hzs⟩
  · obtain ⟨_, ⟨s, hs, rfl⟩, hzs⟩ := s1 z hz hre' him
    rw [hlow s ⟨by linarith [hs.1], hs.2⟩] at hzs
    exact ⟨_, ⟨hTm ▸ hmono θ s hθ1.le hs.1 hs.2,
      (hmono s _ (by linarith [hs.1]) hs.2 le_rfl).trans hT2.le⟩, hzs⟩
  · obtain ⟨_, ⟨s, hs, rfl⟩, hzs⟩ := s2 z hz hre' him
    refine ⟨regionAngle L R (NICE.circlePoint s),
      regionAngle_mem hLR.le (NICE.norm_circlePoint s).le, ?_⟩
    rw [← hzs]
    simp only [e, hcdef]
    rw [(hval s).2 (by rw [hre]; exact Real.cos_nonpos_of_pi_div_two_le_of_le hs.1 (by linarith [hs.2]))]

end FloerAnalysis.Isotopy

end
