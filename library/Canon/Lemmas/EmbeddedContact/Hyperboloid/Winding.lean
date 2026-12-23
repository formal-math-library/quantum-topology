/-
Frames over the circle of the hyperboloid form and their winding numbers.
-/
import Canon.Lemmas.EmbeddedContact.Hyperboloid.Plane
import Canon.Lemmas.ContinuousLog.SignedZeros
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Winding numbers of frames over the circle

At the point `w` of the unit circle a vector of the contact plane has a radial part `a` and a
vertical part `b`; the almost complex structure turns the radial unit vector into the downward
one, so `a - b i` is the complex coordinate.  A field of the contact planes without zeros on the
circle winds some number `j` of times in this coordinate.  On a large circle of the plane the
horizontal part of such a field winds `j + 1` times, and moving the circle a little along the
field makes the equation of the plane wind `j` times.

## Main results

* `EmbeddedContact.Hyperboloid.eventually_hasLogOn_horizontal`.
* `EmbeddedContact.Hyperboloid.eventually_hasLogOn_equation`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Manifold3 Manifold3.RadialForm ContinuousLog Metric

noncomputable section

namespace EmbeddedContact.Hyperboloid

/-- The point of the plane `η = 0` over `z`. -/
def point : ℂ →L[ℝ] Space3 :=
  Complex.reCLM.smulRight (!₂[1, 0, 0] : Space3) + Complex.imCLM.smulRight (!₂[0, 1, 0] : Space3)

theorem point_apply (z : ℂ) : point z = !₂[z.re, z.im, 0] := by
  ext i
  fin_cases i <;> simp [point]

theorem radiusSq_point (z : ℂ) : radiusSq (point z) = Complex.normSq z := by
  simp [radiusSq, point_apply, Complex.normSq_apply, pow_two]

/-- The coordinate of a field at `z`: radial part less `i` times vertical part. -/
def coord (F : Space3 → Space3) (z : ℂ) : ℂ :=
  ⟨z.re * F (point z) 0 + z.im * F (point z) 1, -F (point z) 2⟩

theorem continuous_coord {F : Space3 → Space3} (hF : Continuous F) : Continuous (coord F) := by
  have h : ∀ i : Fin 3, Continuous fun z => F (point z) i := fun i =>
    (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).continuous.comp (hF.comp point.continuous)
  have := Complex.equivRealProdCLM.symm.continuous.comp
    (((Complex.continuous_re.mul (h 0)).add (Complex.continuous_im.mul (h 1))).prodMk (h 2).neg)
  refine this.congr fun z => ?_
  apply Complex.ext <;> simp [coord]

/-- At a point of the plane `η = 0` the azimuthal part of a contact vector is a multiple of the
vertical part. -/
theorem azimuthal_of_form {z : ℂ} {v : Space3} (hv : form (point z) (fun _ => v) = 0) :
    z.re * v 1 - z.im * v 0 = -((1 - Complex.normSq z ^ 2) / 4) * v 2 := by
  have hD : (1 + Complex.normSq z) ≠ 0 := by linarith [Complex.normSq_nonneg z]
  rw [form_eq] at hv
  simp [coeff, radiusSq_point] at hv
  simp [point_apply, root_zero] at hv
  field_simp at hv
  linarith

/-- On the circle a contact vector with coordinate zero is zero. -/
theorem coord_ne_zero {F : Space3 → Space3} (hker : ∀ p, form p (fun _ => F p) = 0)
    (hne : ∀ p : Space3, radiusSq p = 1 → p 2 = 0 → F p ≠ 0) {z : ℂ}
    (hz : z ∈ sphere (0 : ℂ) 1) : coord F z ≠ 0 := by
  have hn : Complex.normSq z = 1 := by
    rw [Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.1 hz, one_pow]
  intro h
  have ha := congrArg Complex.re h
  have hb := congrArg Complex.im h
  have hc := azimuthal_of_form (hker (point z))
  simp [coord] at ha hb
  simp [hn] at hc
  refine hne (point z) (by rw [radiusSq_point, hn]) (by simp [point_apply]) ?_
  rw [Complex.normSq_apply] at hn
  ext i
  fin_cases i
  · show F (point z) 0 = 0
    linear_combination z.re * ha - z.im * hc - F (point z) 0 * hn
  · show F (point z) 1 = 0
    linear_combination z.im * ha + z.re * hc - F (point z) 1 * hn
  · exact hb

/-- The field winds `j` times round the circle. -/
def IsWinding (F : Space3 → Space3) (j : ℤ) : Prop :=
  HasLogOn (fun z => coord F z * z ^ (-j)) (sphere 0 1)

theorem exists_isWinding {F : Space3 → Space3} (hF : Continuous F)
    (hker : ∀ p, form p (fun _ => F p) = 0)
    (hne : ∀ p : Space3, radiusSq p = 1 → p 2 = 0 → F p ≠ 0) : ∃ j, IsWinding F j := by
  have e : closedBall (0 : ℂ) 1 \ ball 0 1 = sphere 0 1 := closedBall_sdiff_ball
  obtain ⟨j, hj⟩ := exists_zpow_hasLogOn_annulus (isCompact_closedBall (0 : ℂ) 1)
    (convex_closedBall 0 1) one_pos subset_rfl (continuous_coord hF).continuousOn
    (by rw [e]; exact fun z hz => coord_ne_zero hker hne hz)
  refine ⟨j, ?_⟩
  rw [e] at hj
  simpa [IsWinding] using hj

/-- A function within a right angle of one with a logarithm has one. -/
theorem hasLogOn_of_re_pos {f g h : ℂ → ℂ} {S : Set ℂ} (hf : ContinuousOn f S)
    (hg : ContinuousOn g S) (hpos : ∀ z ∈ S, 0 < (f z * conj (g z)).re)
    (hgh : HasLogOn (fun z => g z * h z) S) : HasLogOn (fun z => f z * h z) S := by
  have hg0 : ∀ z ∈ S, g z ≠ 0 := fun z hz e => by simpa [e] using hpos z hz
  have hr : HasLogOn (fun z => f z / g z) S := by
    refine ⟨fun z => Complex.log (f z / g z), (hf.div hg hg0).clog fun z hz => Or.inl ?_,
      fun z hz => (Complex.exp_log (div_ne_zero (fun e => ?_) (hg0 z hz))).symm⟩
    · have h2 := Complex.normSq_pos.2 (hg0 z hz)
      have h3 := hpos z hz
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add] at h3
      show 0 < (f z / g z).re
      rw [Complex.div_re, ← add_div]
      exact div_pos h3 h2
    · simpa [e] using hpos z hz
  refine (hr.mul hgh).congr fun z hz => ?_
  rw [← mul_assoc, div_mul_cancel₀ _ (hg0 z hz)]

/-- The radius in the disc of the circle of radius `R` in the plane. -/
def radiusAt (R : ℝ) : ℝ := R / (1 + Real.sqrt (1 + R ^ 2))

theorem radiusAt_pos {R : ℝ} (hR : 0 < R) : 0 < radiusAt R :=
  div_pos hR (by positivity)

theorem radiusAt_lt_one (R : ℝ) : radiusAt R < 1 := by
  rw [radiusAt, div_lt_one (by positivity)]
  have : |R| ≤ Real.sqrt (1 + R ^ 2) := Real.abs_le_sqrt (by linarith)
  linarith [le_abs_self R]

theorem tendsto_radiusAt : Tendsto radiusAt atTop (𝓝 1) := by
  have h0 : Tendsto (fun R : ℝ => 1 - 2 / R) atTop (𝓝 1) := by
    simpa using (tendsto_id.const_div_atTop (2 : ℝ)).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 tendsto_const_nhds ?_
    (Eventually.of_forall fun R => (radiusAt_lt_one R).le)
  filter_upwards [eventually_gt_atTop 0] with R hR
  have hs : Real.sqrt (1 + R ^ 2) ≤ 1 + R :=
    Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  rw [radiusAt, le_div_iff₀ (by positivity)]
  by_cases hR2 : 2 ≤ R
  · have h1 : (0 : ℝ) ≤ 1 - 2 / R := by
      rw [sub_nonneg, div_le_one hR]
      exact hR2
    calc (1 - 2 / R) * (1 + Real.sqrt (1 + R ^ 2)) ≤ (1 - 2 / R) * (2 + R) :=
          mul_le_mul_of_nonneg_left (by linarith) h1
      _ = R - 4 / R := by field_simp; ring
      _ ≤ R := by linarith [div_nonneg (show (0 : ℝ) ≤ 4 by norm_num) hR.le]
  · have h1 : 1 - 2 / R ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hR]
      linarith
    nlinarith [Real.sqrt_nonneg (1 + R ^ 2)]

/-- The disc over a circle of the plane. -/
theorem discMap_of_norm {R : ℝ} (hR : 0 < R) {w : ℂ} (hw : ‖w‖ = R) :
    discMap w = point ((radiusAt R : ℂ) * (w / R)) := by
  have hs : size w = Real.sqrt (1 + R ^ 2) := by rw [size, Complex.normSq_eq_norm_sq, hw]
  have h1 : (1 + Real.sqrt (1 + R ^ 2)) ≠ 0 := by positivity
  rw [point_apply, discMap, hs]
  ext i
  fin_cases i <;> simp [radiusAt, Complex.div_re, Complex.div_im, -Complex.ofReal_div] <;>
    field_simp

/-- Transfer a logarithm from the unit circle to a circle of radius `R`. -/
theorem hasLogOn_sphere_of_unit {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ} {n : ℤ}
    (h : HasLogOn (fun e => f ((R : ℂ) * e) * e ^ (-n)) (sphere 0 1)) :
    HasLogOn (fun w => f w * w ^ (-n)) (sphere 0 R) := by
  have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  refine ((h.comp (g := fun w : ℂ => w / R) (continuousOn_id.div_const _) fun w hw => ?_).mul
    (hasLogOn_const (zpow_ne_zero (-n) hRC) _)).congr fun w _ => ?_
  · rw [mem_sphere_zero_iff_norm] at hw ⊢
    rw [norm_div, hw, Complex.norm_real, Real.norm_of_nonneg hR.le, div_self hR.ne']
  · rw [mul_div_cancel₀ _ hRC, mul_assoc, ← mul_zpow, div_mul_cancel₀ _ hRC]

/-- On large circles of the plane the horizontal part of a field winds once more than the field
does round the orbit. -/
theorem eventually_hasLogOn_horizontal {F : Space3 → Space3} (hF : Continuous F)
    (hker : ∀ p, form p (fun _ => F p) = 0)
    (hne : ∀ p : Space3, radiusSq p = 1 → p 2 = 0 → F p ≠ 0) {j : ℤ} (hj : IsWinding F j) :
    ∀ᶠ R in atTop, HasLogOn
      (fun w : ℂ => (⟨F (discMap w) 0, F (discMap w) 1⟩ : ℂ) * w ^ (-(j + 1))) (sphere 0 R) := by
  have hc := continuous_coord hF
  have hev : ∀ᶠ ρ : ℝ in 𝓝 1, ∀ e ∈ sphere (0 : ℂ) 1,
      0 < (coord F ((ρ : ℂ) * e) * conj (coord F e)).re := by
    refine (isCompact_sphere 0 1).eventually_forall_of_forall_eventually fun e he => ?_
    have hcont : Continuous fun r : ℝ × ℂ => (coord F ((r.1 : ℂ) * r.2) * conj (coord F r.2)).re :=
      Complex.continuous_re.comp ((hc.comp (by fun_prop)).mul
        (Complex.continuous_conj.comp (hc.comp continuous_snd)))
    refine hcont.continuousAt.eventually (eventually_gt_nhds ?_)
    dsimp only
    rw [Complex.ofReal_one, one_mul, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_pos.2 (coord_ne_zero hker hne he)
  filter_upwards [eventually_gt_atTop 0, tendsto_radiusAt.eventually hev] with R hR hρ
  set ρ := radiusAt R with hρdef
  have hρ0 : 0 < ρ := radiusAt_pos hR
  have hρ1 : ρ < 1 := radiusAt_lt_one R
  refine hasLogOn_sphere_of_unit hR (f := fun w => ⟨F (discMap w) 0, F (discMap w) 1⟩) ?_
  have hRe : ∀ e ∈ sphere (0 : ℂ) 1, discMap ((R : ℂ) * e) = point ((ρ : ℂ) * e) := fun e he => by
    rw [discMap_of_norm hR (by rw [norm_mul, mem_sphere_zero_iff_norm.1 he, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hR.le]),
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hR.ne')]
  have hcF : ∀ i : Fin 3, Continuous fun e : ℂ => F (point ((ρ : ℂ) * e)) i := fun i =>
    (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).continuous.comp (hF.comp (by fun_prop))
  let turned : ℂ → ℂ := fun e =>
    (⟨F (point ((ρ : ℂ) * e)) 0, F (point ((ρ : ℂ) * e)) 1⟩ : ℂ) * conj ((ρ : ℂ) * e)
  have hturned : Continuous turned := by
    refine Continuous.mul ((Complex.equivRealProdCLM.symm.continuous.comp
      ((hcF 0).prodMk (hcF 1))).congr fun e => ?_) (by fun_prop)
    apply Complex.ext <;> simp
  have hcρ : Continuous fun e : ℂ => coord F ((ρ : ℂ) * e) := hc.comp (by fun_prop)
  have h1 : HasLogOn (fun e : ℂ => coord F ((ρ : ℂ) * e) * e ^ (-j)) (sphere 0 1) :=
    hasLogOn_of_re_pos hcρ.continuousOn hc.continuousOn hρ hj
  have h2 : HasLogOn (fun e : ℂ => turned e * e ^ (-j)) (sphere 0 1) := by
    refine hasLogOn_of_re_pos hturned.continuousOn hcρ.continuousOn (fun e he => ?_) h1
    set z : ℂ := (ρ : ℂ) * e with hz
    have hn : Complex.normSq z = ρ ^ 2 := by
      rw [hz, Complex.normSq_eq_norm_sq, norm_mul, mem_sphere_zero_iff_norm.1 he, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hρ0.le]
    have haz := azimuthal_of_form (hker (point z))
    rw [hn] at haz
    have hk : 0 < (1 - (ρ ^ 2) ^ 2) / 4 :=
      div_pos (sub_pos.2 (pow_lt_one₀ (by positivity) (pow_lt_one₀ hρ0.le hρ1 two_ne_zero)
        two_ne_zero)) four_pos
    have e1 : (turned e * conj (coord F z)).re =
        (z.re * F (point z) 0 + z.im * F (point z) 1) ^ 2 +
          (1 - (ρ ^ 2) ^ 2) / 4 * F (point z) 2 ^ 2 := by
      simp only [turned, ← hz, coord, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im]
      linear_combination -(F (point z) 2) * haz
    rw [e1]
    have hne0 : coord F z ≠ 0 := fun h => by simpa [← hz, h] using hρ e he
    refine lt_of_le_of_ne (by positivity) fun h => hne0 ?_
    obtain ⟨ha, hb⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (by positivity)).1 h.symm
    have hb' := (mul_eq_zero.1 hb).resolve_left hk.ne'
    exact Complex.ext (pow_eq_zero_iff two_ne_zero |>.1 ha)
      (neg_eq_zero.2 (pow_eq_zero_iff two_ne_zero |>.1 hb'))
  refine (h2.mul (hasLogOn_const (inv_ne_zero (Complex.ofReal_ne_zero.2 hρ0.ne')) _)).congr
    fun e he => ?_
  have he0 : e ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨e, he⟩
  have hee : conj e * e = 1 := by
    rw [Complex.conj_mul', mem_sphere_zero_iff_norm.1 he, Complex.ofReal_one, one_pow]
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ0.ne'
  simp only [turned, hRe e he, neg_add, zpow_add₀ he0, zpow_neg_one, map_mul, Complex.conj_ofReal,
    eq_inv_of_mul_eq_one_left hee]
  field_simp

/-- The first two functions of the equation at a point. -/
def level (p : Space3) : ℂ := ⟨(1 - radiusSq p) / (1 + radiusSq p), p 2⟩

theorem contDiff_level : ContDiff ℝ ∞ level := by
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : Space3 => p i := fun i =>
    (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).contDiff
  have hu : ContDiff ℝ ∞ radiusSq := ((hp 0).pow 2).add ((hp 1).pow 2)
  have e : level = Complex.equivRealProdCLM.symm ∘ fun p =>
      ((1 - radiusSq p) / (1 + radiusSq p), p 2) := by
    funext p
    apply Complex.ext <;> simp [level]
  rw [e]
  exact Complex.equivRealProdCLM.symm.contDiff.comp (((contDiff_const.sub hu).div
    (contDiff_const.add hu) fun p => (one_add_radiusSq_pos p).ne').prodMk (hp 2))

theorem equation_eq (q : ℝ × Space3) : equation q = level q.2 - (Real.exp (-q.1) : ℂ) := by
  apply Complex.ext <;> simp [equation, level, -Complex.ofReal_exp]

/-- The equation over the height of a point of the plane. -/
theorem equation_moved (w : ℂ) (p : Space3) :
    equation ((planeFun w).1, p) = level p - level (discMap w) := by
  have h := ((planeFun_eq_iff w _).1 rfl).1
  rw [equation_eq, sub_eq_zero] at h
  rw [equation_eq, show level (discMap w) = _ from h]

/-- **Moved a little along the field**, a large circle of the plane winds as often round the plane
as the field does round the orbit. -/
theorem eventually_hasLogOn_equation {F : Space3 → Space3} (hF : Continuous F)
    (hker : ∀ p, form p (fun _ => F p) = 0)
    (hne : ∀ p : Space3, radiusSq p = 1 → p 2 = 0 → F p ≠ 0) {j : ℤ} (hj : IsWinding F j)
    {P : ℝ → Space3 → Space3} (hP : ContDiff ℝ ∞ fun r : ℝ × Space3 => P r.1 r.2)
    (hP0 : ∀ p, P 0 p = p) (hP' : ∀ p, HasDerivAt (fun t => P t p) (F p) 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ R in atTop, HasLogOn
      (fun w : ℂ => equation ((planeFun w).1, P ε (discMap w)) * w ^ (-j)) (sphere 0 R) := by
  let E : ℝ × ℂ → ℂ := fun r => level (P r.1 (point r.2)) - level (point r.2)
  have hE : ContDiff ℝ ∞ E := (contDiff_level.comp (hP.comp (contDiff_fst.prodMk
    (point.contDiff.comp contDiff_snd)))).sub
      (contDiff_level.comp (point.contDiff.comp contDiff_snd))
  let slope : ℝ × ℂ → ℂ := fun r => fderiv ℝ E r (1, 0)
  have hslope : Continuous slope := (hE.continuous_fderiv (by simp)).clm_apply continuous_const
  have hderiv : ∀ t z, HasDerivAt (fun t => E (t, z)) (slope (t, z)) t := fun t z =>
    (hE.differentiable (by simp) (t, z)).hasFDerivAt.comp_hasDerivAt (f := fun t => (t, z)) t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))
  have hzero : ∀ z ∈ sphere (0 : ℂ) 1, slope (0, z) = -coord F z := fun z hz => by
    have hn : Complex.normSq z = 1 := by
      rw [Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.1 hz, one_pow]
    have hd : ∀ i : Fin 3, HasDerivAt (fun t => P t (point z) i) (F (point z) i) 0 := fun i =>
      (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 (hP' (point z))
    have hu := ((hd 0).pow 2).fun_add ((hd 1).pow 2)
    have hfrac := (hu.const_sub 1).fun_div (hu.const_add 1)
      (show (1 : ℝ) + (P 0 (point z) 0 ^ 2 + P 0 (point z) 1 ^ 2) ≠ 0 by positivity)
    have h := (hfrac.ofReal_comp.fun_add ((hd 2).ofReal_comp.mul_const Complex.I)).sub_const
      (level (point z))
    refine ((hderiv 0 z).unique (h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))).trans
      ?_
    · apply Complex.ext <;> simp [E, level, radiusSq, -Complex.ofReal_div]
    · have hn' : z.re ^ 2 + z.im ^ 2 = 1 := by rw [← hn, Complex.normSq_apply]; ring
      apply Complex.ext <;> simp [coord, hP0, point_apply, hn', -Complex.ofReal_div]
      norm_num
      ring
  have hc := continuous_coord hF
  have hev : ∀ᶠ r in 𝓝 ((0 : ℝ), (1 : ℝ)), ∀ e ∈ sphere (0 : ℂ) 1,
      0 < (slope (r.1, (r.2 : ℂ) * e) * conj (-coord F e)).re := by
    refine (isCompact_sphere 0 1).eventually_forall_of_forall_eventually fun e he => ?_
    have hcont : Continuous fun r : (ℝ × ℝ) × ℂ =>
        (slope (r.1.1, (r.1.2 : ℂ) * r.2) * conj (-coord F r.2)).re :=
      Complex.continuous_re.comp ((hslope.comp (by fun_prop)).mul
        (Complex.continuous_conj.comp (hc.comp continuous_snd).neg))
    refine hcont.continuousAt.eventually (eventually_gt_nhds ?_)
    dsimp only
    rw [Complex.ofReal_one, one_mul, hzero e he, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_pos.2 (neg_ne_zero.2 (coord_ne_zero hker hne he))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε ⟨hε, hεδ⟩
  filter_upwards [eventually_gt_atTop 0,
    tendsto_radiusAt.eventually (Metric.ball_mem_nhds 1 hδ)] with R hR hρ
  set ρ := radiusAt R with hρdef
  refine hasLogOn_sphere_of_unit hR
    (f := fun w => equation ((planeFun w).1, P ε (discMap w))) ?_
  have hneg : HasLogOn (fun e : ℂ => -coord F e * e ^ (-j)) (sphere 0 1) :=
    ((hasLogOn_const (neg_ne_zero.2 one_ne_zero) _).mul hj).congr fun e _ => by ring
  have hEc : Continuous fun e : ℂ => E (ε, (ρ : ℂ) * e) := hE.continuous.comp (by fun_prop)
  refine (hasLogOn_of_re_pos hEc.continuousOn hc.neg.continuousOn (fun e he => ?_) hneg).congr
    fun e he => ?_
  · let h : ℝ → ℝ := fun t => (E (t, (ρ : ℂ) * e) * conj (-coord F e)).re
    have hh : ∀ t, HasDerivAt h ((slope (t, (ρ : ℂ) * e) * conj (-coord F e)).re) t := fun t =>
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((hderiv t _).mul_const _)
    have hmono : StrictMonoOn h (Icc 0 ε) :=
      strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 ε)
        (fun t _ => (hh t).continuousAt.continuousWithinAt)
        (fun t _ => (hh t).hasDerivWithinAt) fun t ht => by
          rw [interior_Icc] at ht
          refine hball (y := (t, ρ)) ?_ e he
          rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero, abs_of_pos ht.1]
          exact ⟨ht.2.trans hεδ, mem_ball.1 hρ⟩
    have := hmono (left_mem_Icc.2 hε.le) (right_mem_Icc.2 hε.le) hε
    simpa [h, E, hP0] using this
  · rw [equation_moved, discMap_of_norm hR (by rw [norm_mul, mem_sphere_zero_iff_norm.1 he,
      mul_one, Complex.norm_real, Real.norm_of_nonneg hR.le]),
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hR.ne')]

end EmbeddedContact.Hyperboloid

end
