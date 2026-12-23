/-
Tangles in the annulus without marked points that consist of concentric circles.
-/
import Canon.Lemmas.AnnularIsotopy.Sides
import Canon.FurtherNotions.AnnularIsotopy.GeometricTangle.Witnesses.Isotopy

/-!
# Concentric circles in the annulus without marked points

The circles about a point whose squared radii are the simple zeros of a real function are a tangle,
and two shadings of a tangle agree everywhere or nowhere.

## Main results

* `ComparisonTheorems.AnnularIsotopy.Examples.shading_eq_or_ne`: two shadings of a tangle agree everywhere
  or nowhere.
* `ComparisonTheorems.AnnularIsotopy.Examples.swap`: the tangle with the other shading.
* `ComparisonTheorems.AnnularIsotopy.Examples.ofRadii`: concentric circles as a tangle.
-/

namespace ComparisonTheorems.AnnularIsotopy.Examples

open Set Metric AnnularTL HigherBord PlanarAlgebra PlanarAlgebraB
open scoped ContDiff Topology

variable {a b : ShadedObj}

/-- Two shadings of a tangle agree everywhere or nowhere. -/
theorem shading_eq_or_ne (T : GeometricTangle a b) {s s' : ℂ → Bool}
    (hs : IsShading (annulus a.weight b.weight) T.curve s)
    (hs' : IsShading (annulus a.weight b.weight) T.curve s') :
    (∀ z ∈ annulus a.weight b.weight \ T.curve, s z = s' z) ∨
      ∀ z ∈ annulus a.weight b.weight \ T.curve, s z ≠ s' z := by
  obtain ⟨O, hOA, hO, hOc, hAO⟩ := exists_isPreconnected_annulus a.weight b.weight
  refine eq_or_ne_of_shadings hO hOc hOA hAO T.isCompact.isClosed (fun p hp => ?_) hs.1 hs'.1 hs.2
    hs'.2
  obtain ⟨g, hg, hd, -, hT⟩ := exists_equation T hp.1
  refine ⟨g, hg, hd, ?_⟩
  filter_upwards [hT, hO.mem_nhds hp.2] with z hz hz'
  rw [hz, and_iff_right (hOA hz')]

/-- Shaded and unshaded regions may be exchanged. -/
theorem isShading_not {A T : Set ℂ} {s : ℂ → Bool} (h : IsShading A T s) :
    IsShading A T fun z => !s z := by
  refine ⟨(continuous_of_discreteTopology (f := not)).comp_continuousOn h.1, fun p hp e => ?_⟩
  have h1 : {q ∈ A \ T | s q = !e} ⊆ {q ∈ A \ T | (!s q) = e} := fun q hq =>
    ⟨hq.1, by rw [hq.2, Bool.not_not]⟩
  exact closure_mono h1 (h.2 p hp !e)

/-- A tangle without marked points, with the other shading. -/
def swap {c d : Bool} (T : GeometricTangle (.empty c) (.empty d)) :
    GeometricTangle (.empty !c) (.empty !d) where
  curve := T.curve
  smooth := T.smooth
  shaded := by
    obtain ⟨s, hs, hc, hd⟩ := T.shaded
    exact ⟨_, isShading_not hs, congrArg not hc, congrArg not hd⟩
  isCompact := T.isCompact

/-- The derivative of a function of the squared distance from a point. -/
theorem hasFDerivAt_comp_normSq_sub {c p : ℂ} {P : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) :
    HasFDerivAt (fun z => P (Complex.normSq (z - c)))
      (deriv P (Complex.normSq (p - c)) •
        ((2 * (p.re - c.re)) • Complex.reCLM + (2 * (p.im - c.im)) • Complex.imCLM)) p := by
  have h1 : HasFDerivAt (fun z : ℂ => z.re - c.re) Complex.reCLM p :=
    Complex.reCLM.hasFDerivAt.sub_const _
  have h2 : HasFDerivAt (fun z : ℂ => z.im - c.im) Complex.imCLM p :=
    Complex.imCLM.hasFDerivAt.sub_const _
  have h3 : HasFDerivAt (fun z : ℂ => Complex.normSq (z - c))
      ((2 * (p.re - c.re)) • Complex.reCLM + (2 * (p.im - c.im)) • Complex.imCLM) p := by
    refine ((h1.mul h1).add (h2.mul h2)).congr_fderiv ?_
    simp only [two_mul, add_smul]
  exact (hP.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt p h3

/-- The circles about `c` whose squared radii are the zeros of the function `P`, or the parts of
them in the annulus, as a tangle.  They meet the boundary of the annulus in the marked points only,
but not above or below their centre, and the zeros of `P` are simple. -/
noncomputable def ofRadii (c : ℂ) {P : ℝ → ℝ} (hP : ContDiff ℝ ∞ P)
    (hreg : ∀ ρ, P ρ = 0 → ρ ≠ 0 ∧ deriv P ρ ≠ 0)
    (hfr : ∀ p ∈ frontier (annulus a.weight b.weight),
      P (Complex.normSq (p - c)) = 0 ↔ p ∈ annulusMarks a.weight b.weight)
    (hm : ∀ p ∈ annulusMarks a.weight b.weight, p.re ≠ c.re)
    (ha : decide (0 < P (Complex.normSq (0 - c))) = markShade a)
    (hb : decide (0 < P (Complex.normSq (⟨-1 / 2, -1 / 2⟩ - c))) = markShade b) :
    GeometricTangle a b :=
  have hN : ContDiff ℝ ∞ fun z : ℂ => Complex.normSq (z - c) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    have h1 : ContDiff ℝ ∞ fun z : ℂ => z.re - c.re := Complex.reCLM.contDiff.sub contDiff_const
    have h2 : ContDiff ℝ ∞ fun z : ℂ => z.im - c.im := Complex.imCLM.contDiff.sub contDiff_const
    exact (h1.mul h1).add (h2.mul h2)
  ofZeros (fun z => P (Complex.normSq (z - c))) (hP.comp hN) hfr (fun p _ hp => by
    obtain ⟨h0, hd⟩ := hreg _ hp
    rw [(hasFDerivAt_comp_normSq_sub hP).fderiv]
    refine ⟨fun h => h0 ?_, fun hpm => ?_⟩
    · have h1 := congrArg (fun L : ℂ →L[ℝ] ℝ => L (p - c)) ((smul_eq_zero.1 h).resolve_left hd)
      simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, Complex.sub_re,
        Complex.sub_im, smul_eq_mul, zero_apply] at h1
      rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      linarith
    · simpa [hd, sub_eq_zero] using hm p hpm) ha hb

/-- The annulus `A_{0,0}` has no marked points. -/
theorem annulusMarks_zero_zero : annulusMarks 0 0 = ∅ := by
  rw [annulusMarks, range_standardBoxMark_zero, range_annulusOuterMark_zero, union_empty]

/-- A round annulus about the hole lies inside the annulus `A_{0,0}`. -/
theorem mem_annulus_of_normSq_sub {z : ℂ}
    (h : Complex.normSq (z - ⟨1 / 2, 1 / 2⟩) ∈ Ioo (1 / 2 : ℝ) 1) :
    z ∈ annulus 0 0 \ frontier (annulus 0 0) := by
  rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at h
  obtain ⟨h1, h2⟩ := h
  have h3 := abs_lt.1 ((sq_lt_one_iff_abs_lt_one (z.re - 1 / 2)).1
    (by nlinarith [sq_nonneg (z.im - 1 / 2)]))
  have h4 := abs_lt.1 ((sq_lt_one_iff_abs_lt_one (z.im - 1 / 2)).1
    (by nlinarith [sq_nonneg (z.re - 1 / 2)]))
  have h5 : ¬(z.re ∈ Icc (0 : ℝ) 1 ∧ z.im ∈ Icc (0 : ℝ) 1) := by
    rintro ⟨⟨h5, h6⟩, h7, h8⟩
    nlinarith
  refine ⟨?_, ?_⟩
  · rw [mem_annulus' (a := 3 / 2) (b := 3 / 2) (d := 1) (by norm_num) (by norm_num) (by norm_num)]
    exact ⟨⟨⟨by linarith [h3.1], by linarith [h3.2]⟩, by linarith [h4.1], by linarith [h4.2]⟩,
      fun h => h5 ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2⟩⟩
  · rw [mem_frontier_annulus' (a := 3 / 2) (b := 3 / 2) (d := 1) (by norm_num) (by norm_num)
      (by norm_num)]
    rintro (⟨-, -, h | h | h | h⟩ | ⟨h, h', -⟩)
    · linarith [h3.1]
    · linarith [h3.2]
    · linarith [h4.1]
    · linarith [h4.2]
    · exact h5 ⟨h, h'⟩

/-- A circle inside the annulus `A_{0,0}` is a tangle; the region inside the circle is shaded. -/
theorem exists_curve_eq_sphere {c : ℂ} {r : ℝ} (hr : 0 < r)
    (h : sphere c r ⊆ annulus 0 0 \ frontier (annulus 0 0)) {s t : Bool}
    (hs : dist 0 c < r ↔ s = true) (ht : dist (⟨-1 / 2, -1 / 2⟩ : ℂ) c < r ↔ t = true) :
    ∃ T : GeometricTangle (.empty s) (.empty t), T.curve = sphere c r := by
  have h0 : ∀ z : ℂ, r ^ 2 - Complex.normSq (z - c) = 0 ↔ z ∈ sphere c r := fun z => by
    rw [mem_sphere, Complex.dist_eq, ← Complex.sq_norm, sub_eq_zero,
      sq_eq_sq₀ hr.le (norm_nonneg _), eq_comm]
  have h1 : ∀ z : ℂ, 0 < r ^ 2 - Complex.normSq (z - c) ↔ dist z c < r := fun z => by
    rw [Complex.dist_eq, ← Complex.sq_norm, sub_pos, sq_lt_sq₀ (norm_nonneg _) hr.le]
  refine ⟨ofRadii c (P := fun ρ => r ^ 2 - ρ) (contDiff_const.sub contDiff_id)
    (fun ρ hρ => ⟨?_, ?_⟩) (fun p hp => iff_of_false (fun hp' => ?_) ?_) (fun p hp => ?_) ?_ ?_, ?_⟩
  · rw [← sub_eq_zero.1 hρ]
    positivity
  · rw [deriv_const_sub, deriv_id'']
    norm_num
  · exact (h ((h0 p).1 hp')).2 hp
  · change p ∉ annulusMarks 0 0
    rw [annulusMarks_zero_zero]
    exact notMem_empty p
  · change p ∈ annulusMarks 0 0 at hp
    rw [annulusMarks_zero_zero] at hp
    exact absurd hp (notMem_empty p)
  · rw [Bool.eq_iff_iff, decide_eq_true_iff, h1]
    exact hs
  · rw [Bool.eq_iff_iff, decide_eq_true_iff, h1]
    exact ht
  · ext z
    exact ⟨fun hz => (h0 z).1 hz.2, fun hz => ⟨(h hz).1, (h0 z).2 hz⟩⟩

/-- Two concentric circles inside the annulus `A_{0,0}` are a tangle; the region between them is
unshaded. -/
theorem exists_curve_eq_spheres {c : ℂ} {r r' : ℝ} (hr : 0 < r) (hr' : r < r')
    (h : sphere c r ∪ sphere c r' ⊆ annulus 0 0 \ frontier (annulus 0 0))
    (hs : dist 0 c < r ∨ r' < dist 0 c)
    (ht : dist (⟨-1 / 2, -1 / 2⟩ : ℂ) c < r ∨ r' < dist (⟨-1 / 2, -1 / 2⟩ : ℂ) c) :
    ∃ T : GeometricTangle (.empty true) (.empty true), T.curve = sphere c r ∪ sphere c r' := by
  have hd : ∀ z : ℂ, Complex.normSq (z - c) = dist z c ^ 2 := fun z => by
    rw [Complex.dist_eq, Complex.sq_norm]
  have h0 : ∀ z : ℂ, (r ^ 2 - Complex.normSq (z - c)) * (r' ^ 2 - Complex.normSq (z - c)) = 0 ↔
      z ∈ sphere c r ∪ sphere c r' := fun z => by
    rw [mul_eq_zero, hd, sub_eq_zero, sub_eq_zero, sq_eq_sq₀ hr.le dist_nonneg,
      sq_eq_sq₀ (hr.trans hr').le dist_nonneg, mem_union, mem_sphere, mem_sphere, eq_comm,
      eq_comm (a := r')]
  have h1 : ∀ z : ℂ, dist z c < r ∨ r' < dist z c →
      decide (0 < (r ^ 2 - Complex.normSq (z - c)) * (r' ^ 2 - Complex.normSq (z - c))) = true := by
    intro z hz
    rw [decide_eq_true_iff, hd]
    rcases hz with hz | hz
    · have h2 := pow_lt_pow_left₀ hz dist_nonneg two_ne_zero
      have h3 := pow_lt_pow_left₀ hr' hr.le two_ne_zero
      exact mul_pos (by linarith) (by linarith)
    · have h2 := pow_lt_pow_left₀ hz (hr.trans hr').le two_ne_zero
      have h3 := pow_lt_pow_left₀ hr' hr.le two_ne_zero
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have hP : ∀ ρ, HasDerivAt (fun ρ => (r ^ 2 - ρ) * (r' ^ 2 - ρ))
      (-1 * (r' ^ 2 - ρ) + (r ^ 2 - ρ) * -1) ρ := fun ρ =>
    ((hasDerivAt_id ρ).const_sub _).mul ((hasDerivAt_id ρ).const_sub _)
  refine ⟨ofRadii c (P := fun ρ => (r ^ 2 - ρ) * (r' ^ 2 - ρ))
    ((contDiff_const.sub contDiff_id).mul (contDiff_const.sub contDiff_id))
    (fun ρ hρ => ?_) (fun p hp => iff_of_false (fun hp' => ?_) ?_) (fun p hp => ?_) (h1 _ hs)
    (h1 _ ht), ?_⟩
  · have h3 := pow_lt_pow_left₀ hr' hr.le two_ne_zero
    have h4 : 0 < r ^ 2 := by positivity
    rw [(hP ρ).deriv]
    rcases mul_eq_zero.1 hρ with h2 | h2
    · exact ⟨by linarith, by nlinarith⟩
    · exact ⟨by linarith, by nlinarith⟩
  · exact (h ((h0 p).1 hp')).2 hp
  · change p ∉ annulusMarks 0 0
    rw [annulusMarks_zero_zero]
    exact notMem_empty p
  · change p ∈ annulusMarks 0 0 at hp
    rw [annulusMarks_zero_zero] at hp
    exact absurd hp (notMem_empty p)
  · ext z
    exact ⟨fun hz => (h0 z).1 hz.2, fun hz => ⟨(h hz).1, (h0 z).2 hz⟩⟩

end ComparisonTheorems.AnnularIsotopy.Examples
