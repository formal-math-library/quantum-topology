/-
Coordinates on the thin triangle between the core of a band, a graph and a strand across the band.
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The shape of the triangle of a small translate

Let `h` vanish at `θ`, let the strand be the graph `s = σ t` over the heights and let `s₁` be an
angle with `σ (h s₁) = s₁`.  If `h` has one sign between and is flat enough, the axis, the graph
of `h` and the strand bound a triangle.  It is the image of the closed disc by explicit
coordinates, in which the right half of the circle goes to the strand, the lower left quarter to
the axis and the upper left quarter to the graph.

## Main results

* `FloerAnalysis.HS.triangleCoord`: the disc as a standard triangle.
* `FloerAnalysis.HS.IsShapeData`: the hypotheses on `θ`, `s₁`, `σ` and `h`.
* `FloerAnalysis.HS.IsShapeData.injOn`, `eq_of_strand`, `eq_of_axis`, `eq_of_graph`,
  `exists_hasFDerivAt`: the coordinates, their sides and their orientation.
-/

noncomputable section

open Set Metric Filter Topology Function Complex
open scoped Real

namespace FloerAnalysis.HS

/-! ### The disc as a triangle -/

/-- The height in the triangle under a point of the disc, measured from the side on the right. -/
def discDepth (z : ℂ) : ℝ :=
  (1 - |z.im| - z.re * √((1 - |z.im|) / (1 + |z.im|))) / 2

/-- The disc as the triangle `0 ≤ q ≤ p ≤ 1`. -/
def triangleCoord (z : ℂ) : ℝ × ℝ :=
  (1 - discDepth z, (z.im + (1 - discDepth z)) / 2)

/-- The two bounds and the square of the factor in `discDepth`. -/
theorem discDepth_facts {z : ℂ} (hz : ‖z‖ ≤ 1) :
    z.re ^ 2 + |z.im| ^ 2 ≤ 1 ∧ |z.im| ≤ 1 ∧
      √((1 - |z.im|) / (1 + |z.im|)) ^ 2 * (1 + |z.im|) = 1 - |z.im| ∧
      |z.re * √((1 - |z.im|) / (1 + |z.im|))| ≤ 1 - |z.im| := by
  have h := Complex.sq_norm z
  rw [Complex.normSq_apply] at h
  have h1 : z.re ^ 2 + |z.im| ^ 2 ≤ 1 := by
    rw [sq_abs]
    nlinarith [norm_nonneg z]
  have h2 : |z.im| ≤ 1 := (Complex.abs_im_le_norm z).trans hz
  have hpos : 0 < 1 + |z.im| := by linarith [abs_nonneg z.im]
  have h3 : √((1 - |z.im|) / (1 + |z.im|)) ^ 2 * (1 + |z.im|) = 1 - |z.im| := by
    rw [Real.sq_sqrt (div_nonneg (by linarith) hpos.le), div_mul_cancel₀ _ hpos.ne']
  refine ⟨h1, h2, h3, abs_le_of_sq_le_sq ?_ (by linarith)⟩
  have hk : 0 ≤ √((1 - |z.im|) / (1 + |z.im|)) ^ 2 := sq_nonneg _
  rw [mul_pow]
  nlinarith [mul_le_mul_of_nonneg_right
    (show z.re ^ 2 ≤ (1 - |z.im|) * (1 + |z.im|) by nlinarith) hk]

/-- The closed disc goes into the triangle. -/
theorem triangleCoord_mem {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 ≤ (triangleCoord z).2 ∧ (triangleCoord z).2 ≤ (triangleCoord z).1 ∧
      (triangleCoord z).1 ≤ 1 := by
  obtain ⟨-, h2, -, h4⟩ := discDepth_facts hz
  rw [abs_le] at h4
  simp only [triangleCoord, discDepth]
  refine ⟨?_, ?_, ?_⟩ <;> linarith [le_abs_self z.im, neg_abs_le z.im]

/-- The coordinates of the triangle are continuous. -/
theorem continuous_triangleCoord : Continuous triangleCoord := by
  have h : Continuous fun z : ℂ => √((1 - |z.im|) / (1 + |z.im|)) :=
    Real.continuous_sqrt.comp ((continuous_const.sub Complex.continuous_im.abs).div
      (continuous_const.add Complex.continuous_im.abs)
      fun z => by linarith [abs_nonneg z.im])
  unfold triangleCoord discDepth
  fun_prop

/-- The coordinates of the triangle are injective on the closed disc. -/
theorem injOn_triangleCoord : InjOn triangleCoord (closedBall 0 1) := by
  intro z hz w hw h
  rw [mem_closedBall_zero_iff] at hz hw
  simp only [triangleCoord, Prod.mk.injEq] at h
  have him : z.im = w.im := by linarith [h.1, h.2]
  refine Complex.ext ?_ him
  obtain ⟨hz1, hz2, -, -⟩ := discDepth_facts hz
  obtain ⟨hw1, -, -, -⟩ := discDepth_facts hw
  have hd : z.re * √((1 - |z.im|) / (1 + |z.im|)) = w.re * √((1 - |z.im|) / (1 + |z.im|)) := by
    have := h.1
    simp only [discDepth, ← him] at this
    linarith
  rcases eq_or_lt_of_le hz2 with h1 | h1
  · rw [← him] at hw1
    rw [h1] at hz1 hw1
    have e1 : z.re ^ 2 = 0 := by nlinarith [sq_nonneg z.re]
    have e2 : w.re ^ 2 = 0 := by nlinarith [sq_nonneg w.re]
    rw [pow_eq_zero_iff two_ne_zero] at e1 e2
    rw [e1, e2]
  · exact mul_right_cancel₀ (Real.sqrt_pos.2
      (div_pos (by linarith) (by linarith [abs_nonneg z.im]))).ne' hd

/-- The right side of the triangle comes from the right half of the circle only. -/
theorem eq_of_triangleCoord_fst {z : ℂ} (hz : ‖z‖ ≤ 1) (h : (triangleCoord z).1 = 1) :
    ‖z‖ = 1 ∧ 0 ≤ z.re := by
  obtain ⟨h1, h2, h3, -⟩ := discDepth_facts hz
  simp only [triangleCoord, discDepth] at h
  set k := √((1 - |z.im|) / (1 + |z.im|)) with hk
  have hkr : z.re * k = 1 - |z.im| := by linarith
  have hk0 : 0 ≤ k := Real.sqrt_nonneg _
  have hn : z.re ^ 2 + |z.im| ^ 2 = 1 ∧ 0 ≤ z.re := by
    rcases eq_or_lt_of_le h2 with h4 | h4
    · have : z.re = 0 := by rw [h4] at h1; nlinarith
      rw [this, h4]
      norm_num
    · have hre : 0 < z.re := by
        by_contra h0
        nlinarith [not_lt.1 h0]
      have e : z.re ^ 2 * (k ^ 2 * (1 + |z.im|)) = (z.re * k) ^ 2 * (1 + |z.im|) := by ring
      rw [h3, hkr] at e
      have hne : (1 - |z.im|) ≠ 0 := by linarith
      have : z.re ^ 2 = (1 - |z.im|) * (1 + |z.im|) :=
        mul_right_cancel₀ hne (by linarith)
      exact ⟨by linarith, hre.le⟩
  refine ⟨?_, hn.2⟩
  have hs := Complex.sq_norm z
  rw [Complex.normSq_apply] at hs
  rw [sq_abs] at hn
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).1 (by linarith [hn.1])

/-- The lower side of the triangle comes from the lower left quarter of the circle only. -/
theorem eq_of_triangleCoord_snd {z : ℂ} (hz : ‖z‖ ≤ 1) (h : (triangleCoord z).2 = 0) :
    ‖z‖ = 1 ∧ z.re ≤ 0 ∧ z.im ≤ 0 := by
  obtain ⟨-, -, -, h4⟩ := discDepth_facts hz
  rw [abs_le] at h4
  simp only [triangleCoord, discDepth] at h
  have him : z.im ≤ 0 := by
    by_contra h0
    rw [abs_of_pos (not_le.1 h0)] at h h4
    linarith
  have hneg := eq_of_triangleCoord_fst (z := ⟨-z.re, z.im⟩)
    ((Complex.norm_def _).trans_le (le_of_eq_of_le (by simp [Complex.normSq_apply])
      ((Complex.norm_def z).symm.trans_le hz)))
    (by simp only [triangleCoord, discDepth, neg_mul]; linarith [abs_of_nonpos him])
  refine ⟨?_, neg_nonneg.1 hneg.2, him⟩
  rw [← hneg.1, Complex.norm_def, Complex.norm_def]
  simp [Complex.normSq_apply]

/-- The slanted side of the triangle comes from the upper left quarter of the circle only. -/
theorem eq_of_triangleCoord_diag {z : ℂ} (hz : ‖z‖ ≤ 1)
    (h : (triangleCoord z).2 = (triangleCoord z).1) : ‖z‖ = 1 ∧ z.re ≤ 0 ∧ 0 ≤ z.im := by
  obtain ⟨-, -, -, h4⟩ := discDepth_facts hz
  rw [abs_le] at h4
  simp only [triangleCoord, discDepth] at h
  have him : 0 ≤ z.im := by
    by_contra h0
    rw [abs_of_neg (not_le.1 h0)] at h h4
    linarith
  have hneg := eq_of_triangleCoord_fst (z := ⟨-z.re, z.im⟩)
    ((Complex.norm_def _).trans_le (le_of_eq_of_le (by simp [Complex.normSq_apply])
      ((Complex.norm_def z).symm.trans_le hz)))
    (by simp only [triangleCoord, discDepth, neg_mul]; linarith [abs_of_nonneg him])
  refine ⟨?_, neg_nonneg.1 hneg.2, him⟩
  rw [← hneg.1, Complex.norm_def, Complex.norm_def]
  simp [Complex.normSq_apply]

/-- On the circle the factor times the abscissa is the distance to the poles, with a sign. -/
theorem re_mul_sqrt_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    (0 ≤ z.re → z.re * √((1 - |z.im|) / (1 + |z.im|)) = 1 - |z.im|) ∧
      (z.re ≤ 0 → z.re * √((1 - |z.im|) / (1 + |z.im|)) = -(1 - |z.im|)) := by
  obtain ⟨-, h2, h3, -⟩ := discDepth_facts hz.le
  have hs := Complex.sq_norm z
  rw [Complex.normSq_apply, hz] at hs
  set k := √((1 - |z.im|) / (1 + |z.im|)) with hk
  have hk0 : 0 ≤ k := Real.sqrt_nonneg _
  have hre : z.re ^ 2 = (1 - |z.im|) * (1 + |z.im|) := by
    have := sq_abs z.im
    nlinarith
  have e : (z.re * k) ^ 2 = (1 - |z.im|) ^ 2 := by
    rw [mul_pow, hre]
    linear_combination (1 - |z.im|) * h3
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 e with h | h
  · exact ⟨fun _ => h, fun h0 => by nlinarith⟩
  · exact ⟨fun h0 => by nlinarith, fun _ => h⟩

/-- The right half of the circle goes to the right side. -/
theorem triangleCoord_fst_of_re_nonneg {z : ℂ} (hz : ‖z‖ = 1) (h : 0 ≤ z.re) :
    (triangleCoord z).1 = 1 := by
  simp [triangleCoord, discDepth, (re_mul_sqrt_of_norm_eq_one hz).1 h]

/-- The lower left quarter of the circle goes to the lower side. -/
theorem triangleCoord_snd_of_im_nonpos {z : ℂ} (hz : ‖z‖ = 1) (h : z.re ≤ 0) (hi : z.im ≤ 0) :
    (triangleCoord z).2 = 0 := by
  simp only [triangleCoord, discDepth]
  rw [(re_mul_sqrt_of_norm_eq_one hz).2 h, abs_of_nonpos hi]
  ring

/-- The upper left quarter of the circle goes to the slanted side. -/
theorem triangleCoord_diag_of_im_nonneg {z : ℂ} (hz : ‖z‖ = 1) (h : z.re ≤ 0) (hi : 0 ≤ z.im) :
    (triangleCoord z).2 = (triangleCoord z).1 := by
  simp only [triangleCoord, discDepth]
  rw [(re_mul_sqrt_of_norm_eq_one hz).2 h, abs_of_nonneg hi]
  ring

/-- The three marked points go to the corners. -/
theorem triangleCoord_corners :
    triangleCoord (-I) = (1, 0) ∧ triangleCoord I = (1, 1) ∧ triangleCoord (-1) = (0, 0) := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [triangleCoord, discDepth]

/-- The point `i/2` of the disc, at which the coordinates of the triangle keep the orientation. -/
theorem exists_hasFDerivAt_triangleCoord : ∃ L : ℂ →L[ℝ] ℝ × ℝ,
    HasFDerivAt triangleCoord L (I / 2) ∧ 0 < (L 1).1 * (L I).2 - (L 1).2 * (L I).1 ∧
      ‖I / 2‖ < 1 ∧ triangleCoord (I / 2) = (3 / 4, 5 / 8) := by
  set a : ℂ := I / 2 with ha
  have hare : a.re = 0 := by simp [ha]
  have haim : a.im = 1 / 2 := by simp [ha]
  have hkd : DifferentiableAt ℝ (fun z : ℂ => √((1 - z.im) / (1 + z.im))) a := by
    have him : DifferentiableAt ℝ (fun z : ℂ => z.im) a := Complex.imCLM.differentiableAt
    refine DifferentiableAt.sqrt (f := fun z : ℂ => (1 - z.im) / (1 + z.im)) ?_
      (by simp only [haim]; norm_num)
    have hd : DifferentiableAt ℝ (fun z : ℂ => (1 + z.im)⁻¹) a :=
      ((differentiableAt_const (1 : ℝ)).add him).inv (by simp only [Pi.add_apply, haim]; norm_num)
    simp only [div_eq_mul_inv]
    exact ((differentiableAt_const (1 : ℝ)).fun_sub him).fun_mul hd
  set k := √((1 - a.im) / (1 + a.im)) with hk
  have hk0 : 0 < k := Real.sqrt_pos.2 (by rw [haim]; norm_num)
  have hY : HasFDerivAt discDepth ((1 / 2 : ℝ) • (-Complex.imCLM - k • Complex.reCLM)) a := by
    have h := ((Complex.imCLM.hasFDerivAt (x := a)).const_sub 1).sub
      ((Complex.reCLM.hasFDerivAt (x := a)).mul hkd.hasFDerivAt)
    have h' := (h.const_mul (1 / 2 : ℝ))
    refine (h'.congr_fderiv ?_).congr_of_eventuallyEq ?_
    · simp [hare, hk]
    · have : ∀ᶠ z : ℂ in 𝓝 a, 0 < z.im := by
        exact Complex.continuous_im.continuousAt.eventually
          (eventually_gt_nhds (by rw [haim]; norm_num))
      filter_upwards [this] with z hz
      simp [discDepth, abs_of_pos hz]
      ring
  have hp := hY.const_sub 1
  have hq := ((Complex.imCLM.hasFDerivAt (x := a)).add hp).const_mul (1 / 2 : ℝ)
  refine ⟨_, hp.prodMk (hq.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)), ?_, ?_, ?_⟩
  · simp
    ring
  · simp
    nlinarith
  · simp [ha]
    norm_num
  · simp [triangleCoord, discDepth, hare, haim]
    norm_num

/-! ### The thin triangle -/

/-- The share of the graph at the strand point of height `τ`. -/
def heightShare (σ h : ℝ → ℝ) (τ : ℝ) : ℝ :=
  τ / h (σ τ)

/-- The height on the strand that belongs to the coordinates `(p, q)`. -/
def strandHeight (s₁ : ℝ) (h : ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  x.2 / x.1 * h s₁

/-- The angle of the point with the coordinates `(p, q)`. -/
def shapeAngle (θ s₁ : ℝ) (σ h : ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  θ + x.1 * (σ (strandHeight s₁ h x) - θ)

/-- The point with the coordinates `(p, q)`. -/
def shapeCoord (θ s₁ : ℝ) (σ h : ℝ → ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (shapeAngle θ s₁ σ h x,
    heightShare σ h (strandHeight s₁ h x) * h (shapeAngle θ s₁ σ h x))

/-- The standard triangle. -/
def shapeDomain : Set (ℝ × ℝ) :=
  {x | 0 ≤ x.2 ∧ x.2 ≤ x.1 ∧ x.1 ≤ 1}

/-- The hypotheses of a wedge: over the heights in `J` the strand `σ` stays on the side of `s₁`,
the graph `h` vanishes at `θ` and has between `θ` and the strand the sign of `s₁ - θ`, and along
the strand it is flatter than the strand is steep. -/
structure IsShapeData (θ s₁ : ℝ) (σ h : ℝ → ℝ) (J : Set ℝ) : Prop where
  convex : Convex ℝ J
  zero_mem : (0 : ℝ) ∈ J
  top_mem : h s₁ ∈ J
  zero : h θ = 0
  corner : σ (h s₁) = s₁
  diff_strand : ∀ t ∈ J, DifferentiableAt ℝ σ t
  side : ∀ t ∈ J, 0 < (s₁ - θ) * (σ t - θ)
  diff_graph : ∀ t ∈ J, ∀ p ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ h (θ + p * (σ t - θ))
  pos : ∀ t ∈ J, ∀ p ∈ Ioc (0 : ℝ) 1, 0 < (s₁ - θ) * h (θ + p * (σ t - θ))
  height_mem : ∀ t ∈ J, ∀ p ∈ Icc (0 : ℝ) 1, h (θ + p * (σ t - θ)) ∈ J
  flat : ∀ t ∈ J, |deriv h (σ t) * deriv σ t| < 1

namespace IsShapeData

variable {θ s₁ : ℝ} {σ h : ℝ → ℝ} {J : Set ℝ} (hD : IsShapeData θ s₁ σ h J)
include hD

theorem sub_ne {t : ℝ} (ht : t ∈ J) : σ t - θ ≠ 0 := fun e =>
  (hD.side t ht).ne' (by rw [e, mul_zero])

theorem diff_comp {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (fun u => h (σ u)) (deriv h (σ t) * deriv σ t) t := by
  have := hD.diff_graph t ht 1 (right_mem_Icc.2 zero_le_one)
  simp only [one_mul, add_sub_cancel] at this
  exact this.hasDerivAt.comp t (hD.diff_strand t ht).hasDerivAt

theorem top_pos : 0 < (s₁ - θ) * h s₁ := by
  simpa [hD.corner] using hD.pos _ hD.top_mem 1 (right_mem_Ioc.2 one_pos)

theorem height_mul_mem {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) : w * h s₁ ∈ J := by
  simpa using hD.convex.smul_mem_of_zero_mem hD.zero_mem hD.top_mem hw

/-- Up to the corner the strand is below the graph. -/
theorem le_graph {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    0 ≤ (s₁ - θ) * (w * h s₁) ∧
      (s₁ - θ) * (w * h s₁) ≤ (s₁ - θ) * h (σ (w * h s₁)) := by
  have hmem := hD.height_mul_mem hw
  refine ⟨by nlinarith [hD.top_pos, hw.1], ?_⟩
  have hmono : StrictMonoOn (fun u => u - h (σ u)) J := by
    refine strictMonoOn_of_deriv_pos hD.convex
      (fun u hu => ((hasDerivAt_id u).sub (hD.diff_comp hu)).continuousAt.continuousWithinAt)
      fun u hu => ?_
    rw [((hasDerivAt_id' u).fun_sub (hD.diff_comp (interior_subset hu))).deriv]
    linarith [(abs_lt.1 (hD.flat u (interior_subset hu))).2]
  have h1 : h s₁ - h (σ (h s₁)) = 0 := by rw [hD.corner, sub_self]
  rcases mul_pos_iff.1 hD.top_pos with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have := hmono.monotoneOn hmem hD.top_mem (mul_le_of_le_one_left hb.le hw.2)
    simp only [h1] at this
    nlinarith
  · have := hmono.monotoneOn hD.top_mem hmem (by nlinarith [hw.2])
    simp only [h1] at this
    nlinarith

theorem share_mem {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    heightShare σ h (w * h s₁) ∈ Icc (0 : ℝ) 1 := by
  have hmem := hD.height_mul_mem hw
  obtain ⟨h1, h2⟩ := hD.le_graph hw
  have h3 : 0 < (s₁ - θ) * h (σ (w * h s₁)) := by
    simpa using hD.pos _ hmem 1 (right_mem_Ioc.2 one_pos)
  have hne : s₁ - θ ≠ 0 := fun e => by rw [e, zero_mul] at h3; exact lt_irrefl _ h3
  rw [heightShare, ← mul_div_mul_left _ _ hne]
  exact ⟨div_nonneg h1 h3.le, (div_le_one h3).2 h2⟩

theorem share_strictMono : StrictMonoOn (fun w => heightShare σ h (w * h s₁)) (Icc 0 1) := by
  have key : ∀ w ∈ Icc (0 : ℝ) 1, ∃ B' : ℝ, 0 < B' ∧
      HasDerivAt (fun w => heightShare σ h (w * h s₁)) B' w := by
    intro w hw
    have hmem := hD.height_mul_mem hw
    have h3 : 0 < (s₁ - θ) * h (σ (w * h s₁)) := by
      simpa using hD.pos _ hmem 1 (right_mem_Ioc.2 one_pos)
    have hne : h (σ (w * h s₁)) ≠ 0 := fun e => by rw [e, mul_zero] at h3; exact lt_irrefl _ h3
    have hl : HasDerivAt (fun w => w * h s₁) (h s₁) w := by
      simpa using (hasDerivAt_id w).mul_const (h s₁)
    refine ⟨_, ?_, hl.div (HasDerivAt.comp (h₂ := fun u => h (σ u)) w (hD.diff_comp hmem) hl) hne⟩
    refine div_pos ?_ (pow_two_pos_of_ne_zero hne)
    set m := deriv h (σ (w * h s₁)) * deriv σ (w * h s₁)
    have hm := hD.flat _ hmem
    obtain ⟨h1, h2⟩ := hD.le_graph hw
    have htop := hD.top_pos
    have hpos : 0 < h s₁ * h (σ (w * h s₁)) := by
      rcases mul_pos_iff.1 h3 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        rcases mul_pos_iff.1 htop with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;> nlinarith
    have hb1 : w * h s₁ * h s₁ ≤ h s₁ * h (σ (w * h s₁)) := by
      rcases mul_pos_iff.1 htop with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;> nlinarith
    have hb0 : 0 ≤ w * h s₁ * h s₁ := by nlinarith [hw.1, sq_nonneg (h s₁)]
    nlinarith [(abs_lt.1 hm).2, mul_nonneg hb0 (show (0 : ℝ) ≤ 1 - m by linarith [(abs_lt.1 hm).2])]
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (fun w hw => ?_) fun w hw => ?_
  · obtain ⟨B', -, hB⟩ := key w hw
    exact hB.continuousAt.continuousWithinAt
  · obtain ⟨B', hpos, hB⟩ := key w (interior_subset hw)
    rwa [hB.deriv]

/-- Where the coordinates of a point of the triangle lie. -/
theorem shapeCoord_mem {x : ℝ × ℝ} (hx : x ∈ shapeDomain) :
    x.2 / x.1 ∈ Icc (0 : ℝ) 1 ∧ strandHeight s₁ h x ∈ J ∧ x.1 ∈ Icc (0 : ℝ) 1 ∧
      heightShare σ h (strandHeight s₁ h x) ∈ Icc (0 : ℝ) 1 ∧
      (shapeCoord θ s₁ σ h x).2 ∈ J := by
  obtain ⟨h0, hqp, h1⟩ := hx
  have hw : x.2 / x.1 ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg h0 (h0.trans hqp), div_le_one_of_le₀ hqp (h0.trans hqp)⟩
  refine ⟨hw, hD.height_mul_mem hw, ⟨h0.trans hqp, h1⟩, hD.share_mem hw, ?_⟩
  simpa [shapeCoord, strandHeight, shapeAngle] using hD.convex.smul_mem_of_zero_mem hD.zero_mem
    (hD.height_mem _ (hD.height_mul_mem hw) x.1 ⟨h0.trans hqp, h1⟩) (hD.share_mem hw)

theorem graph_ne_zero {x : ℝ × ℝ} (hx : x ∈ shapeDomain) (h0 : 0 < x.1) :
    h (shapeAngle θ s₁ σ h x) ≠ 0 := fun e => by
  have := hD.pos _ (hD.shapeCoord_mem hx).2.1 x.1 ⟨h0, hx.2.2⟩
  rw [shapeAngle] at e
  rw [e, mul_zero] at this
  exact lt_irrefl _ this

theorem continuousOn : ContinuousOn (shapeCoord θ s₁ σ h) shapeDomain := by
  intro x hx
  obtain ⟨hw, hτ, hp, -, -⟩ := hD.shapeCoord_mem hx
  by_cases hx0 : x.1 = 0
  · have hv : shapeCoord θ s₁ σ h x = (θ, 0) := by
      simp [shapeCoord, shapeAngle, hx0, hD.zero]
    rw [ContinuousWithinAt, hv]
    obtain ⟨M, hM⟩ : ∃ M, ∀ u ∈ Icc (0 : ℝ) 1, ‖σ (u * h s₁) - θ‖ ≤ M :=
      isCompact_Icc.exists_bound_of_continuousOn fun u hu =>
        (((hD.diff_strand _ (hD.height_mul_mem hu)).continuousAt.comp
          (f := fun u => u * h s₁) (by fun_prop)).sub continuousAt_const).continuousWithinAt
    have hfst : Tendsto (fun y : ℝ × ℝ => |y.1| * M) (𝓝[shapeDomain] x) (𝓝 0) := by
      have := (continuous_fst.abs.mul_const M).continuousWithinAt (s := shapeDomain) (x := x)
      simpa [ContinuousWithinAt, hx0] using this
    have hs : Tendsto (shapeAngle θ s₁ σ h) (𝓝[shapeDomain] x) (𝓝 θ) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero_norm' ?_ hfst
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [Real.norm_of_nonneg (norm_nonneg _), shapeAngle, add_sub_cancel_left, norm_mul,
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hM _ (hD.shapeCoord_mem hy).1) (abs_nonneg _)
    have hθ : DifferentiableAt ℝ h θ := by
      simpa using hD.diff_graph _ hD.zero_mem 0 (left_mem_Icc.2 zero_le_one)
    refine hs.prodMk_nhds (squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.1
      ((hD.zero ▸ hθ.continuousAt.tendsto).comp hs)))
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [norm_mul]
    obtain ⟨-, -, -, hB, -⟩ := hD.shapeCoord_mem hy
    exact mul_le_of_le_one_left (norm_nonneg _) (by rw [Real.norm_of_nonneg hB.1]; exact hB.2)
  · have hτc : ContinuousAt (strandHeight s₁ h) x :=
      (continuous_snd.continuousAt.div continuous_fst.continuousAt hx0).mul continuousAt_const
    have hA : ContinuousAt (shapeAngle θ s₁ σ h) x :=
      continuousAt_const.add (continuous_fst.continuousAt.mul
        (((hD.diff_strand _ hτ).continuousAt.comp hτc).sub continuousAt_const))
    have hne : h (σ (strandHeight s₁ h x)) ≠ 0 := fun e => by
      have h' := hD.pos _ hτ 1 (right_mem_Ioc.2 one_pos)
      simp [e] at h'
    refine (hA.prodMk ((hτc.div ?_ hne).mul ?_)).continuousWithinAt
    · exact ContinuousAt.comp (g := fun u => h (σ u)) (hD.diff_comp hτ).continuousAt hτc
    · exact ContinuousAt.comp (g := h) (hD.diff_graph _ hτ x.1 hp).continuousAt hA

theorem injOn : InjOn (shapeCoord θ s₁ σ h) shapeDomain := by
  intro x hx y hy e
  obtain ⟨hwx, hτx, -, -, -⟩ := hD.shapeCoord_mem hx
  obtain ⟨hwy, hτy, -, -, -⟩ := hD.shapeCoord_mem hy
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  by_cases hx0 : x.1 = 0
  · have hy0 : y.1 = 0 := by
      rw [shapeAngle, shapeAngle, hx0, zero_mul, add_right_inj, eq_comm, mul_eq_zero] at e1
      exact e1.resolve_right (hD.sub_ne hτy)
    exact Prod.ext (hx0.trans hy0.symm)
      (by linarith [hx.1, hx.2.1, hy.1, hy.2.1])
  · have hx1 : 0 < x.1 := lt_of_le_of_ne (hx.1.trans hx.2.1) (Ne.symm hx0)
    rw [← e1, mul_left_inj' (hD.graph_ne_zero hx hx1)] at e2
    have hw : x.2 / x.1 = y.2 / y.1 := hD.share_strictMono.injOn hwx hwy e2
    have hτ : strandHeight s₁ h x = strandHeight s₁ h y := by rw [strandHeight, hw]; rfl
    rw [shapeAngle, shapeAngle, ← hτ, add_right_inj, mul_left_inj' (hD.sub_ne hτx)] at e1
    refine Prod.ext e1 ?_
    rw [← e1, div_left_inj' hx0] at hw
    exact hw

/-- The strand meets the triangle only in its side. -/
theorem eq_of_strand {x : ℝ × ℝ} (hx : x ∈ shapeDomain)
    (e : (shapeCoord θ s₁ σ h x).1 = σ (shapeCoord θ s₁ σ h x).2) : x.1 = 1 := by
  obtain ⟨hw, hτ, -, hB, ht⟩ := hD.shapeCoord_mem hx
  set B := heightShare σ h (strandHeight s₁ h x) with hBdef
  set t := (shapeCoord θ s₁ σ h x).2 with htdef
  set τ := strandHeight s₁ h x with hτdef
  have hne : h (σ τ) ≠ 0 := fun e' => by
    have h' := hD.pos _ hτ 1 (right_mem_Ioc.2 one_pos)
    simp [e'] at h'
  have hmono : StrictMonoOn (fun u => u - B * h (σ u)) J := by
    refine strictMonoOn_of_deriv_pos hD.convex (fun u hu =>
      ((hasDerivAt_id u).sub ((hD.diff_comp hu).const_mul B)).continuousAt.continuousWithinAt)
      fun u hu => ?_
    rw [((hasDerivAt_id' u).fun_sub ((hD.diff_comp (interior_subset hu)).const_mul B)).deriv]
    have := abs_lt.1 (hD.flat u (interior_subset hu))
    nlinarith [hB.1, hB.2]
  have e' : t = τ := hmono.injOn ht hτ (by
    show t - B * h (σ t) = τ - B * h (σ τ)
    rw [← e, hBdef, heightShare, div_mul_cancel₀ _ hne, sub_self, htdef, shapeCoord]
    simp [heightShare, hτdef])
  rw [e'] at e
  simp only [shapeCoord, shapeAngle] at e
  have : (x.1 - 1) * (σ τ - θ) = 0 := by linarith
  linarith [(mul_eq_zero.1 this).resolve_right (hD.sub_ne hτ)]

/-- The axis meets the triangle only in its side. -/
theorem eq_of_axis {x : ℝ × ℝ} (hx : x ∈ shapeDomain)
    (e : (shapeCoord θ s₁ σ h x).2 = 0) : x.2 = 0 := by
  rcases eq_or_lt_of_le (hx.1.trans hx.2.1) with h0 | h0
  · linarith [hx.1, hx.2.1]
  · obtain ⟨hw, -, -, -, -⟩ := hD.shapeCoord_mem hx
    have hB := (mul_eq_zero.1 e).resolve_right (hD.graph_ne_zero hx h0)
    have : x.2 / x.1 = 0 := hD.share_strictMono.injOn hw (left_mem_Icc.2 zero_le_one)
      (by simpa [strandHeight, heightShare] using hB)
    exact (div_eq_zero_iff.1 this).resolve_right h0.ne'

/-- The graph meets the triangle only in its side. -/
theorem eq_of_graph {x : ℝ × ℝ} (hx : x ∈ shapeDomain)
    (e : (shapeCoord θ s₁ σ h x).2 = h (shapeCoord θ s₁ σ h x).1) : x.2 = x.1 := by
  rcases eq_or_lt_of_le (hx.1.trans hx.2.1) with h0 | h0
  · linarith [hx.1, hx.2.1]
  · obtain ⟨hw, -, -, -, -⟩ := hD.shapeCoord_mem hx
    have hB : heightShare σ h (x.2 / x.1 * h s₁) = 1 :=
      (mul_eq_right₀ (hD.graph_ne_zero hx h0)).1 e
    have : x.2 / x.1 = 1 := hD.share_strictMono.injOn hw (right_mem_Icc.2 zero_le_one) (by
      simp only [hB, one_mul]
      rw [heightShare, hD.corner, div_self fun e' => by simpa [e'] using hD.top_pos])
    exact (div_eq_one_iff_eq h0.ne').1 this

theorem coord_strand {x : ℝ × ℝ} (hx : x ∈ shapeDomain) (e : x.1 = 1) :
    shapeCoord θ s₁ σ h x = (σ (strandHeight s₁ h x), strandHeight s₁ h x) := by
  have hne : h (σ (strandHeight s₁ h x)) ≠ 0 := fun e' => by
    have h' := hD.pos _ (hD.shapeCoord_mem hx).2.1 1 (right_mem_Ioc.2 one_pos)
    simp [e'] at h'
  have hA : shapeAngle θ s₁ σ h x = σ (strandHeight s₁ h x) := by simp [shapeAngle, e]
  rw [shapeCoord, hA, heightShare, div_mul_cancel₀ _ hne]

omit hD in
theorem coord_axis {x : ℝ × ℝ} (hx : x.2 = 0) :
    shapeCoord θ s₁ σ h x = (θ + x.1 * (σ 0 - θ), 0) := by
  simp [shapeCoord, shapeAngle, strandHeight, heightShare, hx]

theorem coord_graph {x : ℝ × ℝ} (hx : x ∈ shapeDomain) (e : x.2 = x.1) :
    shapeCoord θ s₁ σ h x = (θ + x.1 * (s₁ - θ), h (θ + x.1 * (s₁ - θ))) := by
  rcases eq_or_lt_of_le (hx.1.trans hx.2.1) with h0 | h0
  · simp [shapeCoord, shapeAngle, strandHeight, heightShare, ← h0, hD.zero]
  · have hτ : strandHeight s₁ h x = h s₁ := by rw [strandHeight, e, div_self h0.ne', one_mul]
    rw [shapeCoord, shapeAngle, hτ, hD.corner, heightShare, hD.corner,
      div_self fun e' => by simpa [e'] using hD.top_pos, one_mul]

/-- The corners of the triangle. -/
theorem coord_corners : shapeCoord θ s₁ σ h (1, 0) = (σ 0, 0) ∧
    shapeCoord θ s₁ σ h (1, 1) = (s₁, h s₁) ∧ shapeCoord θ s₁ σ h (0, 0) = (θ, 0) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [coord_axis]
  · simp [hD.coord_graph (x := (1, 1)) ⟨zero_le_one, le_rfl, le_rfl⟩ rfl]
  · simp [coord_axis]

/-- Off the left corner the coordinates keep the orientation. -/
theorem exists_hasFDerivAt {x : ℝ × ℝ} (hx : x ∈ shapeDomain) (h0 : 0 < x.1) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt (shapeCoord θ s₁ σ h) L x ∧
      0 < (L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1 := by
  obtain ⟨hw, hτ, hp, -, -⟩ := hD.shapeCoord_mem hx
  set τ := strandHeight s₁ h x with hτdef
  have hpos1 : 0 < (s₁ - θ) * h (σ τ) := by simpa using hD.pos _ hτ 1 (right_mem_Ioc.2 one_pos)
  have hne : h (σ τ) ≠ 0 := fun e => by rw [e, mul_zero] at hpos1; exact lt_irrefl _ hpos1
  have hτd : HasFDerivAt (strandHeight s₁ h) _ x :=
    ((((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := x)).mul
      ((hasDerivAt_inv h0.ne').comp_hasFDerivAt x
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt)).mul_const (h s₁)).congr_of_eventuallyEq
      (Eventually.of_forall fun y => by simp [strandHeight, div_eq_mul_inv])
  have hσ := ((hD.diff_strand τ hτ).hasDerivAt.comp_hasFDerivAt x hτd).sub_const θ
  have hA : HasFDerivAt (shapeAngle θ s₁ σ h) _ x :=
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := x)).mul hσ).const_add θ
  have hB := ((hasDerivAt_id τ).fun_div (hD.diff_comp hτ) hne).comp_hasFDerivAt x hτd
  have hh := (hD.diff_graph τ hτ x.1 hp).hasDerivAt.comp_hasFDerivAt x hA
  refine ⟨_, hA.prodMk (hB.mul hh), ?_⟩
  set m := deriv h (σ τ) * deriv σ τ with hm
  have hflat := abs_lt.1 (hD.flat τ hτ)
  obtain ⟨h1, h2⟩ :
      0 ≤ (s₁ - θ) * τ ∧ (s₁ - θ) * τ ≤ (s₁ - θ) * h (σ τ) := hD.le_graph hw
  have hnum : 0 < (s₁ - θ) * (h (σ τ) - τ * m) := by
    have : (s₁ - θ) * τ * m ≤ (s₁ - θ) * τ := mul_le_of_le_one_right h1 hflat.2.le
    rcases eq_or_lt_of_le h2 with h3 | h3
    · rw [mul_sub, ← h3, ← mul_assoc]
      nlinarith [mul_pos (show 0 < (s₁ - θ) * τ from h3.symm ▸ hpos1)
        (sub_pos.2 hflat.2)]
    · nlinarith [this, h3]
  have hside := hD.side τ hτ
  have hgr := hD.pos τ hτ x.1 ⟨h0, hx.2.2⟩
  have htop := hD.top_pos
  have hall : 0 < (σ τ - θ) * h (θ + x.1 * (σ τ - θ)) * ((h (σ τ) - τ * m) * h s₁) := by
    have := mul_pos (mul_pos hside hgr) (mul_pos hnum htop)
    by_contra hcon
    nlinarith [sq_nonneg ((s₁ - θ) ^ 2), not_lt.1 hcon]
  have hgoal := mul_pos hall (mul_pos (inv_pos.2 h0) (inv_pos.2 (pow_two_pos_of_ne_zero hne)))
  simp [hτdef, shapeAngle]
  simp only [← hτdef]
  rw [hm] at hgoal
  refine sub_pos.1 (hgoal.trans_eq ?_)
  field_simp
  ring

end IsShapeData

end FloerAnalysis.HS
