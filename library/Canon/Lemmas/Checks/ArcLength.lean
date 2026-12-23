/-
The hyperbolic distance of the upper half-space is the shortest length of a curve.
-/
import Canon.Hyperbolic.Basic
import Canon.Lemmas.Hyperbolic.HalfSpaceAux
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lengths of curves in hyperbolic space

The metric of hyperbolic 3-space is given by its first fundamental form `(dx² + dy² + dt²) / t²`.
So a curve has the length `∫ |γ'| / t`, and the distance of two points is the least length of a
curve that joins them.  It is attained on the vertical lines and the semicircles that meet the
boundary plane at right angles.

## Main results

* `Checks.ArcLength.hyperbolicDist_le_arcLength`: no curve is shorter than the distance.
* `Checks.ArcLength.isLeast_arcLength`: the distance is the least length of a curve.
* `Checks.ArcLength.isLeast_hyperbolicDist`: the same with the length written out.
-/

noncomputable section

open Filter Hyperbolic Set UpperHalfSpace
open scoped Topology

namespace Checks.ArcLength

/-- The length of a curve `s ↦ (z s, t s)`, `0 ≤ s ≤ 1`, for the first fundamental form
`(dx² + dy² + dt²) / t²`. -/
def arcLength (γ : ℝ → UpperHalfSpace) : ℝ :=
  ∫ s in (0 : ℝ)..1, √(Complex.normSq (deriv (fun u => (γ u).z) s) +
    deriv (fun u => (γ u).t) s ^ 2) / (γ s).t

/-- A smooth curve from `p` to `q`. -/
structure Joins (γ : ℝ → UpperHalfSpace) (p q : UpperHalfSpace) : Prop where
  contDiff_z : ContDiff ℝ 1 fun s => (γ s).z
  contDiff_t : ContDiff ℝ 1 fun s => (γ s).t
  zero : γ 0 = p
  one : γ 1 = q

/-- A chord bounds the hyperbolic distance. -/
theorem hyperbolicDist_le (p q : UpperHalfSpace) :
    hyperbolicDist p q ≤ √(Complex.normSq (p.z - q.z) + (p.t - q.t) ^ 2) / √(p.t * q.t) := by
  have h : ∀ x : ℝ, 0 ≤ x → Real.arsinh x ≤ x := fun x hx => by
    have := Real.self_le_sinh_iff.2 (Real.arsinh_nonneg_iff.2 hx)
    rwa [Real.sinh_arsinh] at this
  have := h (√(Complex.normSq (p.z - q.z) + (p.t - q.t) ^ 2) / (2 * √(p.t * q.t))) (by positivity)
  rw [hyperbolicDist]
  calc _ ≤ 2 * (√(Complex.normSq (p.z - q.z) + (p.t - q.t) ^ 2) / (2 * √(p.t * q.t))) := by
        linarith
    _ = _ := by ring

/-- No curve is shorter than the hyperbolic distance of its ends. -/
theorem hyperbolicDist_le_arcLength {γ : ℝ → UpperHalfSpace} {p q : UpperHalfSpace}
    (h : Joins γ p q) : hyperbolicDist p q ≤ arcLength γ := by
  have hz := h.contDiff_z
  have ht := h.contDiff_t
  set v : ℝ → ℝ := fun s => √(Complex.normSq (deriv (fun u => (γ u).z) s) +
    deriv (fun u => (γ u).t) s ^ 2) / (γ s).t with hv
  have hvc : Continuous v :=
    (((Complex.continuous_normSq.comp (hz.continuous_deriv le_rfl)).add
      ((ht.continuous_deriv le_rfl).pow 2)).sqrt).div ht.continuous fun s => (γ s).2.ne'
  have hd : Continuous fun s => hyperbolicDist p (γ s) := by
    refine continuous_const.mul (Real.continuous_arsinh.comp (Continuous.div ?_ ?_ fun s => ?_))
    · exact ((Complex.continuous_normSq.comp (continuous_const.sub hz.continuous)).add
        ((continuous_const.sub ht.continuous).pow 2)).sqrt
    · exact continuous_const.mul (continuous_const.mul ht.continuous).sqrt
    · exact mul_ne_zero two_ne_zero (Real.sqrt_ne_zero'.2 (mul_pos p.2 (γ s).2))
  have key := image_le_of_liminf_slope_right_le_deriv_boundary
    (f := fun s => hyperbolicDist p (γ s)) (a := 0) (b := 1) hd.continuousOn
    (B := fun s => ∫ u in (0 : ℝ)..s, v u) (B' := v) ?_ ?_ (fun x _ => ?_) (fun x _ r hr => ?_)
    (right_mem_Icc.2 zero_le_one)
  · rwa [h.one] at key
  · simp [h.zero, hyperbolicDist]
  · exact (intervalIntegral.continuous_primitive
      (fun a b => hvc.intervalIntegrable a b) 0).continuousOn
  · exact (intervalIntegral.integral_hasDerivAt_right (hvc.intervalIntegrable 0 x)
      (hvc.stronglyMeasurableAtFilter _ _) hvc.continuousAt).hasDerivWithinAt
  · have hzs := (hz.differentiable one_ne_zero x).hasDerivAt.tendsto_slope
    have hts := (ht.differentiable one_ne_zero x).hasDerivAt.tendsto_slope
    have h0 : √((γ x).t * (γ x).t) = (γ x).t := Real.sqrt_mul_self (γ x).2.le
    have hc : Tendsto (fun y => √((γ x).t * (γ y).t)) (𝓝[≠] x) (𝓝 (γ x).t) := by
      have : Continuous fun y => √((γ x).t * (γ y).t) := (continuous_const.mul ht.continuous).sqrt
      simpa only [h0] using (this.tendsto x).mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun y => √(Complex.normSq (slope (fun u => (γ u).z) x y) +
        slope (fun u => (γ u).t) x y ^ 2) / √((γ x).t * (γ y).t)) (𝓝[>] x) (𝓝 (v x)) :=
      (((Complex.continuous_normSq.continuousAt.tendsto.comp hzs).add (hts.pow 2)).sqrt.div hc
        (γ x).2.ne').mono_left (nhdsWithin_mono x fun y hy => (mem_Ioi.1 hy).ne')
    refine (((hlim.eventually (gt_mem_nhds hr)).and self_mem_nhdsWithin).mono
      fun y hy => lt_of_le_of_lt ?_ hy.1).frequently
    have hxy : 0 < y - x := sub_pos.2 hy.2
    have h1 : hyperbolicDist p (γ y) ≤ hyperbolicDist p (γ x) + hyperbolicDist (γ x) (γ y) :=
      HalfSpaceAux.arsinh_triangle p.z (γ x).z (γ y).z p.2 (γ x).2 (γ y).2
    have h2 := hyperbolicDist_le (γ x) (γ y)
    have h3 : √(Complex.normSq ((γ x).z - (γ y).z) + ((γ x).t - (γ y).t) ^ 2) =
        (y - x) * √(Complex.normSq (slope (fun u => (γ u).z) x y) +
          slope (fun u => (γ u).t) x y ^ 2) := by
      rw [← Real.sqrt_sq hxy.le, ← Real.sqrt_mul (sq_nonneg _)]
      congr 1
      rw [slope_def_module, slope_def_module, Complex.real_smul, Complex.normSq_mul,
        Complex.normSq_ofReal, ← Complex.normSq_neg, neg_sub, smul_eq_mul]
      field_simp
      ring
    rw [slope_def_field, div_le_iff₀ hxy]
    rw [h3, mul_div_assoc] at h2
    linarith

/-- The length of a curve of constant speed. -/
theorem arcLength_eq {γ : ℝ → UpperHalfSpace} {c : ℝ}
    (h : ∀ s, √(Complex.normSq (deriv (fun u => (γ u).z) s) +
      deriv (fun u => (γ u).t) s ^ 2) / (γ s).t = c) : arcLength γ = c := by
  simp [arcLength, h]

/-- The derivative of an affine function. -/
theorem hasDerivAt_affine (a c s : ℝ) : HasDerivAt (fun u => a + u * c) c s := by
  simpa using ((hasDerivAt_id s).mul_const c).const_add a

/-- A vertical segment joins two points over one point of the plane. -/
theorem exists_vertical {p q : UpperHalfSpace} (h : p.z = q.z) :
    ∃ γ, Joins γ p q ∧ arcLength γ = hyperbolicDist p q := by
  set a := Real.log p.t with ha
  set b := Real.log q.t with hb
  have hp : Real.exp a = p.t := Real.exp_log p.2
  have hq : Real.exp b = q.t := Real.exp_log q.2
  let γ : ℝ → UpperHalfSpace := fun s => ⟨(p.z, Real.exp (a + s * (b - a))), Real.exp_pos _⟩
  have hd (s : ℝ) : HasDerivAt (fun u => (γ u).t) (Real.exp (a + s * (b - a)) * (b - a)) s :=
    (hasDerivAt_affine a (b - a) s).exp
  refine ⟨γ, ⟨contDiff_const, ?_, ?_, ?_⟩, ?_⟩
  · exact Real.contDiff_exp.comp (contDiff_const.add (contDiff_id.mul contDiff_const))
  · exact Subtype.ext (Prod.ext rfl (by simp [γ, hp, UpperHalfSpace.t]))
  · exact Subtype.ext (Prod.ext h (by simp [γ, hq, UpperHalfSpace.t]))
  · have e : hyperbolicDist p q = |b - a| := by
      rw [abs_sub_comm]
      refine Eq.trans ?_ (HalfSpaceAux.rawDist_vertical p.z p.2 q.2)
      simp only [hyperbolicDist, HalfSpaceAux.rawDist, ← h]
    rw [e]
    refine arcLength_eq fun s => ?_
    have h0 : deriv (fun u => (γ u).z) s = 0 := deriv_const s p.z
    have h1 : (γ s).t = Real.exp (a + s * (b - a)) := rfl
    rw [h0, (hd s).deriv, h1, map_zero, zero_add, Real.sqrt_sq_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _), mul_div_cancel_left₀ _ (Real.exp_pos _).ne']

/-- A semicircle that meets the plane at right angles joins two points over different points of
the plane. -/
theorem exists_semicircle {p q : UpperHalfSpace} (h : p.z ≠ q.z) :
    ∃ γ, Joins γ p q ∧ arcLength γ = hyperbolicDist p q := by
  have hp : 0 < p.t := p.2
  have hq : 0 < q.t := q.2
  set l : ℝ := ‖q.z - p.z‖ with hl
  have hl0 : 0 < l := norm_pos_iff.2 (sub_ne_zero.2 h.symm)
  set u : ℂ := (q.z - p.z) / l with hu
  have hu1 : Complex.normSq u = 1 := by
    rw [hu, Complex.normSq_div, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, ← hl]
    field_simp
  set m : ℝ := (l ^ 2 + q.t ^ 2 - p.t ^ 2) / (2 * l) with hm
  have hm' : 2 * l * m = l ^ 2 + q.t ^ 2 - p.t ^ 2 := by rw [hm]; field_simp
  set r : ℝ := √(m ^ 2 + p.t ^ 2) with hr
  have hr0 : 0 < r := by positivity
  have hr2 : r ^ 2 = m ^ 2 + p.t ^ 2 := Real.sq_sqrt (by positivity)
  have hr2' : r ^ 2 = (l - m) ^ 2 + q.t ^ 2 := by rw [hr2]; linarith
  set a := Real.arsinh (-m / p.t) with ha
  set b := Real.arsinh ((l - m) / q.t) with hb
  have hca : Real.cosh a = r / p.t := by
    rw [ha, Real.cosh_arsinh, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    field_simp
    linarith
  have hcb : Real.cosh b = r / q.t := by
    rw [hb, Real.cosh_arsinh, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    field_simp
    linarith
  let σ : ℝ → ℝ := fun s => a + s * (b - a)
  have hσ (s : ℝ) : HasDerivAt σ (b - a) s := hasDerivAt_affine a (b - a) s
  have hσc : ContDiff ℝ 1 σ := contDiff_const.add (contDiff_id.mul contDiff_const)
  let γ : ℝ → UpperHalfSpace := fun s =>
    ⟨(p.z + ((m + r * (Real.sinh (σ s) / Real.cosh (σ s)) : ℝ) : ℂ) * u, r / Real.cosh (σ s)),
      div_pos hr0 (Real.cosh_pos _)⟩
  have hc (s : ℝ) : 0 < Real.cosh (σ s) := Real.cosh_pos _
  have hdz (s : ℝ) : HasDerivAt (fun u => (γ u).z)
      (((r * (b - a) / Real.cosh (σ s) ^ 2 : ℝ) : ℂ) * u) s := by
    have := ((((hσ s).sinh.div (hσ s).cosh (hc s).ne').const_mul r).const_add m)
    have := (this.ofReal_comp.mul_const u).const_add p.z
    refine this.congr_deriv (congrArg (fun x : ℝ => (x : ℂ) * u) ?_)
    have h1 := Real.cosh_sq (σ s)
    have h2 := (hc s).ne'
    field_simp
    rw [h1]
    ring
  have hdt (s : ℝ) : HasDerivAt (fun u => (γ u).t)
      (-(r * (b - a) * Real.sinh (σ s) / Real.cosh (σ s) ^ 2)) s := by
    have := (hasDerivAt_const s r).div (hσ s).cosh (hc s).ne'
    exact this.congr_deriv (by ring)
  refine ⟨γ, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · refine contDiff_const.add (ContDiff.mul ?_ contDiff_const)
    exact Complex.ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_const.mul
      ((Real.contDiff_sinh.comp hσc).div (Real.contDiff_cosh.comp hσc) fun s => (hc s).ne')))
  · exact contDiff_const.div (Real.contDiff_cosh.comp hσc) fun s => (hc s).ne'
  · refine Subtype.ext (Prod.ext ?_ ?_)
    · have : m + r * (Real.sinh a / Real.cosh a) = 0 := by
        rw [hca, ha, Real.sinh_arsinh]
        field_simp
        ring
      simp only [γ, σ, zero_mul, add_zero, this, Complex.ofReal_zero]
      rfl
    · simp only [γ, σ, zero_mul, add_zero, hca]
      exact div_div_cancel₀ hr0.ne'
  · refine Subtype.ext (Prod.ext ?_ ?_)
    · have : m + r * (Real.sinh b / Real.cosh b) = l := by
        rw [hcb, hb, Real.sinh_arsinh]
        field_simp
        ring
      simp only [γ, σ, one_mul, add_sub_cancel, this, hu]
      rw [mul_div_cancel₀ _ (by exact_mod_cast hl0.ne'), add_sub_cancel]
      rfl
    · simp only [γ, σ, one_mul, add_sub_cancel, hcb]
      exact div_div_cancel₀ hr0.ne'
  · have e : hyperbolicDist p q = |b - a| := by
      refine HalfSpaceAux.eq_of_cosh_eq (HalfSpaceAux.rawDist_nonneg p.z p.t q.z q.t)
        (abs_nonneg _) ?_
      refine (HalfSpaceAux.cosh_rawDist p.z q.z hp hq).trans ?_
      rw [Real.cosh_abs, Real.cosh_sub, hca, hcb, ha, hb,
        Real.sinh_arsinh, Real.sinh_arsinh, ← Complex.normSq_neg, neg_sub,
        Complex.normSq_eq_norm_sq, ← hl]
      field_simp
      linarith
    rw [e]
    refine arcLength_eq fun s => ?_
    have h1 : (γ s).t = r / Real.cosh (σ s) := rfl
    rw [(hdz s).deriv, (hdt s).deriv, h1, Complex.normSq_mul, hu1, Complex.normSq_ofReal]
    have h2 : r * (b - a) / Real.cosh (σ s) ^ 2 * (r * (b - a) / Real.cosh (σ s) ^ 2) * 1 +
        (-(r * (b - a) * Real.sinh (σ s) / Real.cosh (σ s) ^ 2)) ^ 2 =
        (r / Real.cosh (σ s) * |b - a|) ^ 2 := by
      have h3 := Real.cosh_sq (σ s)
      have h4 := (hc s).ne'
      rw [mul_pow, sq_abs]
      field_simp
      rw [h3]
      ring
    rw [h2, Real.sqrt_sq (mul_nonneg (div_pos hr0 (hc s)).le (abs_nonneg _)),
      mul_div_cancel_left₀ _ (div_pos hr0 (hc s)).ne']

/-- **The hyperbolic distance is the least length of a curve** for the first fundamental form
`(dx² + dy² + dt²) / t²`. -/
theorem isLeast_arcLength (p q : UpperHalfSpace) :
    IsLeast {l | ∃ γ, Joins γ p q ∧ arcLength γ = l} (hyperbolicDist p q) := by
  refine ⟨?_, fun l ⟨γ, h, hl⟩ => hl ▸ hyperbolicDist_le_arcLength h⟩
  by_cases h : p.z = q.z
  exacts [exists_vertical h, exists_semicircle h]

/-- The hyperbolic distance is the least value of the integral of `|γ'| / t` over the smooth curves
`γ` that join the two points. -/
theorem isLeast_hyperbolicDist (p q : UpperHalfSpace) :
    IsLeast {l : ℝ | ∃ γ : ℝ → UpperHalfSpace, γ 0 = p ∧ γ 1 = q ∧
      ContDiff ℝ 1 (fun s => (γ s).z) ∧ ContDiff ℝ 1 (fun s => (γ s).t) ∧
      ∫ s in (0 : ℝ)..1, √(Complex.normSq (deriv (fun u => (γ u).z) s) +
        deriv (fun u => (γ u).t) s ^ 2) / (γ s).t = l} (hyperbolicDist p q) := by
  obtain ⟨⟨γ, h, hl⟩, hle⟩ := isLeast_arcLength p q
  exact ⟨⟨γ, h.zero, h.one, h.contDiff_z, h.contDiff_t, hl⟩,
    fun l ⟨γ, h0, h1, hz, ht, hl⟩ => hle ⟨γ, ⟨hz, ht, h0, h1⟩, hl⟩⟩

end Checks.ArcLength

end
