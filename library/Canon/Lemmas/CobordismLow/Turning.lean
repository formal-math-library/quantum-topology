import Canon.Lemmas.CobordismLow.Winding
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The turning of the tangent of an embedded curve

The tangent of an embedded plane arc that leaves its first point and reaches its last one to the
right does not turn on the whole: the secants between pairs of points deform it into a path of
vectors in the right half-plane. These are the facts that keep framings with different numbers of
turns apart under diffeomorphisms.

## Main results

* `CobordismLow.winding_deriv_eq_zero`: the case of an arc.
* `CobordismLow.winding_deriv_eq_zero_of_straight`: the case of a line that is straight outside a
  bounded interval, and `CobordismLow.winding_cylinder_eq_zero`: the case of such a line in the
  cylinder over the unit circle.
-/

open Set Topology Complex MeasureTheory
open scoped ContDiff Real

noncomputable section

namespace CobordismLow

variable {γ : ℝ → ℂ} {a b s t : ℝ}

/-- A curve reparametrised by a continuous function turns as the curve does between the images
of the parameters. -/
theorem winding_comp {φ : ℝ → ℝ} (hγ : Continuous γ) (hγ0 : ∀ t, γ t ≠ 0) (hφ : Continuous φ) :
    winding (fun u ↦ γ (φ u)) a b = winding γ (φ a) (φ b) := by
  obtain ⟨L, hL, hLe⟩ := exists_continuous_lift hγ hγ0
  rw [winding_eq_of_lift hL hLe, winding_eq_of_lift (hL.comp hφ) fun u ↦ hLe (φ u)]
  rfl

/-- The secant of a curve between two parameters, continued to equal parameters by the
derivative. -/
def secant (γ : ℝ → ℂ) (s t : ℝ) : ℂ :=
  ∫ u in (0 : ℝ)..1, deriv γ (s + u * (t - s))

/-- At equal parameters the secant is the derivative. -/
@[simp]
theorem secant_self : secant γ s s = deriv γ s := by
  simp [secant]

/-- The secant is continuous in both parameters. -/
theorem continuous_secant (hγ : ContDiff ℝ 1 γ) :
    Continuous fun x : ℝ × ℝ ↦ secant γ x.1 x.2 := by
  have := hγ.continuous_deriv le_rfl
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 1

/-- The secant times the difference of the parameters is the difference of the values. -/
theorem smul_secant (hγ : ContDiff ℝ 1 γ) : (t - s) • secant γ s t = γ t - γ s := by
  have : secant γ s t = ∫ u in (0 : ℝ)..1, deriv γ (s + (t - s) * u) := by simp [secant, mul_comm]
  rw [this, intervalIntegral.smul_integral_comp_add_mul (deriv γ) (t - s) s,
    intervalIntegral.integral_deriv_eq_sub
      (fun u _ ↦ (hγ.differentiable one_ne_zero) u)
      ((hγ.continuous_deriv le_rfl).intervalIntegrable _ _)]
  simp

/-- The secant is the divided difference, continued by the derivative. -/
theorem secant_eq_dslope (hγ : ContDiff ℝ 1 γ) : secant γ s t = dslope γ s t := by
  rcases eq_or_ne s t with rfl | h
  · simp
  · rw [dslope_of_ne _ h.symm, slope_def_module, ← smul_secant hγ, smul_smul,
      inv_mul_cancel₀ (sub_ne_zero.2 h.symm), one_smul]

/-- A secant between points with different images is nonzero. -/
theorem secant_ne_zero (hγ : ContDiff ℝ 1 γ) (h0 : ∀ t, deriv γ t ≠ 0)
    (h : s ≠ t → γ s ≠ γ t) : secant γ s t ≠ 0 := by
  rcases eq_or_ne s t with rfl | hst
  · simpa using h0 s
  · intro h'
    have := smul_secant (s := s) (t := t) hγ
    rw [h', smul_zero] at this
    exact h hst (sub_eq_zero.1 this.symm).symm

/-- The secant of a rightward chord points to the right. -/
theorem re_secant_pos (hγ : ContDiff ℝ 1 γ) (hst : s < t) (h : (γ s).re < (γ t).re) :
    0 < (secant γ s t).re := by
  have := congrArg Complex.re (smul_secant (s := s) (t := t) hγ)
  simp only [real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, sub_re] at this
  nlinarith

/-- The tangent of an embedded arc does not turn if the arc starts and ends with equal
horizontal directions pointing to the right and all its points lie between its two ends in the
first coordinate. -/
theorem winding_deriv_eq_zero (hγ : ContDiff ℝ 1 γ) (h0 : ∀ t, deriv γ t ≠ 0) (hab : a < b)
    (hinj : InjOn γ (Icc a b)) (hleft : ∀ t ∈ Ioc a b, (γ a).re < (γ t).re)
    (hright : ∀ s ∈ Ico a b, (γ s).re < (γ b).re) (ha : 0 < (deriv γ a).re)
    (hb : 0 < (deriv γ b).re) (ha' : (deriv γ a).im = 0) (hb' : (deriv γ b).im = 0) :
    winding (deriv γ) a b = 0 := by
  obtain ⟨p, hp⟩ : ∃ p : ℝ → ℝ, p = fun u ↦ (projIcc 0 1 zero_le_one u : ℝ) := ⟨_, rfl⟩
  have hp_mem : ∀ u, p u ∈ Icc (0 : ℝ) 1 := fun u ↦ hp ▸ (projIcc 0 1 zero_le_one u).2
  have hp_cont : Continuous p := hp ▸ continuous_subtype_val.comp continuous_projIcc
  have hp_eq : ∀ u ∈ Icc (0 : ℝ) 1, p u = u := fun u hu ↦ by simp [hp, projIcc_of_mem _ hu]
  -- the deformation of the diagonal into the two sides of the triangle `s ≤ t`
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ → ℝ → ℝ, σ = fun τ u ↦
      a + (b - a) * ((1 - p τ) * p u + p τ * max 0 (2 * p u - 1)) := ⟨_, rfl⟩
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ → ℝ → ℝ, ρ = fun τ u ↦
      a + (b - a) * ((1 - p τ) * p u + p τ * min 1 (2 * p u)) := ⟨_, rfl⟩
  have hσρ : ∀ τ u, a ≤ σ τ u ∧ σ τ u ≤ ρ τ u ∧ ρ τ u ≤ b := fun τ u ↦ by
    obtain ⟨hu0, hu1⟩ := hp_mem u
    obtain ⟨hτ0, hτ1⟩ := hp_mem τ
    have h1 : max 0 (2 * p u - 1) ≤ p u := max_le hu0 (by linarith)
    have h2 : p u ≤ min 1 (2 * p u) := le_min hu1 (by linarith)
    have h3 : min 1 (2 * p u) ≤ 1 := min_le_left _ _
    have h4 : 0 ≤ max 0 (2 * p u - 1) := le_max_left _ _
    simp only [hσdef, hρdef]
    have hx0 : 0 ≤ (1 - p τ) * p u + p τ * max 0 (2 * p u - 1) :=
      add_nonneg (mul_nonneg (by linarith) hu0) (mul_nonneg hτ0 h4)
    have hxy : (1 - p τ) * p u + p τ * max 0 (2 * p u - 1) ≤
        (1 - p τ) * p u + p τ * min 1 (2 * p u) :=
      add_le_add_right (mul_le_mul_of_nonneg_left (h1.trans h2) hτ0) _
    have hy1 : (1 - p τ) * p u + p τ * min 1 (2 * p u) ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_left h3 hτ0,
        mul_le_mul_of_nonneg_left hu1 (sub_nonneg.2 hτ1)]
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [mul_le_mul_of_nonneg_left hxy (sub_nonneg.2 hab.le),
      mul_le_mul_of_nonneg_left hy1 (sub_nonneg.2 hab.le),
      mul_nonneg (sub_nonneg.2 hab.le) hx0]
  obtain ⟨H, hHdef⟩ : ∃ H : ℝ → ℝ → ℂ, H = fun τ u ↦ secant γ (σ τ u) (ρ τ u) := ⟨_, rfl⟩
  have hH : Continuous fun x : ℝ × ℝ ↦ H x.1 x.2 := by
    subst hHdef hσdef hρdef
    exact (continuous_secant hγ).comp₂ (by fun_prop) (by fun_prop)
  have hne : ∀ τ u, H τ u ≠ 0 := fun τ u ↦ by
    obtain ⟨h1, h2, h3⟩ := hσρ τ u
    rw [hHdef]
    exact secant_ne_zero hγ h0 fun hst h ↦ hst (hinj ⟨h1, h2.trans h3⟩ ⟨h1.trans h2, h3⟩ h)
  have h00 : p 0 = 0 := hp_eq 0 (by simp)
  have h11 : p 1 = 1 := hp_eq 1 (by simp)
  have hend0 : ∀ τ, H τ 0 = deriv γ a := fun τ ↦ by simp [hHdef, hσdef, hρdef, h00]
  have hend1 : ∀ τ, H τ 1 = deriv γ b := fun τ ↦ by
    norm_num [hHdef, hσdef, hρdef, h11]
  -- the deformed path lies in the right half-plane
  have hpos : ∀ u ∈ uIcc (0 : ℝ) 1, 0 < (H 1 u).re := fun u hu ↦ by
    rw [uIcc_of_le zero_le_one] at hu
    rcases le_total (2 * u) 1 with h | h
    · have hH1 : H 1 u = secant γ a (a + (b - a) * (2 * u)) := by
        simp [hHdef, hσdef, hρdef, h11, hp_eq u hu, h]
      rw [hH1]
      rcases eq_or_lt_of_le hu.1 with h' | h'
      · simpa [← h'] using ha
      · exact re_secant_pos hγ (by nlinarith) (hleft _ ⟨by nlinarith, by nlinarith⟩)
    · have hH1 : H 1 u = secant γ (a + (b - a) * (2 * u - 1)) b := by
        simp [hHdef, hσdef, hρdef, h11, hp_eq u hu, h]
      rw [hH1]
      rcases eq_or_lt_of_le hu.2 with h' | h'
      · norm_num [h', hb]
      · exact re_secant_pos hγ (by nlinarith) (hright _ ⟨by nlinarith, by nlinarith⟩)
  have hcont := hγ.continuous_deriv le_rfl
  have h₁ : winding (H 1) 0 1 = 0 := by
    refine winding_eq_zero_of_re_pos (hH.comp (Continuous.prodMk_right 1)) (hne 1) hpos ?_
    rw [hend0, hend1, arg_eq_zero_iff.2 ⟨ha.le, ha'⟩, arg_eq_zero_iff.2 ⟨hb.le, hb'⟩]
  have h₀ : H 0 = fun u ↦ deriv γ (a + (b - a) * p u) := by
    funext u
    simp [hHdef, hσdef, hρdef, h00]
  rw [winding_eq_of_homotopy hH hne (fun τ ↦ by rw [hend0, hend0])
    (fun τ ↦ by rw [hend1, hend1]), h₀,
    winding_comp hcont h0 (by fun_prop)] at h₁
  simpa [h00, h11] using h₁

/-- The tangent of an embedded line that moves straight to the right outside a bounded interval does
not turn across that interval. -/
theorem winding_deriv_eq_zero_of_straight {R : ℝ} (hγ : ContDiff ℝ 1 γ)
    (h0 : ∀ t, deriv γ t ≠ 0) (hinj : Function.Injective γ)
    (hre : ∀ t, R < |t| → (γ t).re = t)
    (hderiv : ∀ t, R < |t| → deriv γ t = 1) (ha : a < -R) (hb : R < b) :
    winding (deriv γ) a b = 0 := by
  obtain ⟨m, hm⟩ := (isCompact_Icc (a := -|R|) (b := |R|)).exists_bound_of_continuousOn
    (continuous_re.comp hγ.continuous).continuousOn
  -- first on an interval that contains all the projections, then on the given one
  set c : ℝ := max (max |R| m) (max |a| |b|) + 1 with hc
  have hRc : |R| < c ∧ m < c ∧ |a| < c ∧ |b| < c := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [le_max_left (max |R| m) (max |a| |b|),
      le_max_right (max |R| m) (max |a| |b|), le_max_left |R| m, le_max_right |R| m,
      le_max_left |a| |b|, le_max_right |a| |b|]
  have hRR : R ≤ |R| := le_abs_self R
  have habs : ∀ u, c ≤ |u| → R < |u| := fun u hu ↦ by linarith [hRc.1]
  have hbound : ∀ u, |u| < c → -c < (γ u).re ∧ (γ u).re < c := fun u hu ↦ by
    rcases lt_or_ge R |u| with h | h
    · rw [hre u h]
      exact abs_lt.1 hu
    · have := hm u (abs_le.1 (h.trans hRR))
      exact abs_lt.1 (this.trans_lt hRc.2.1)
  have hcpos : 0 < c := by linarith [hRc.1, abs_nonneg R]
  have hγc : (γ c).re = c ∧ (γ (-c)).re = -c :=
    ⟨hre c (habs c (le_abs_self c)), hre (-c) (habs (-c) (by simp [abs_of_pos hcpos]))⟩
  have hcbig : winding (deriv γ) (-c) c = 0 := by
    refine winding_deriv_eq_zero hγ h0 (by linarith) hinj.injOn ?_ ?_ ?_ ?_ ?_ ?_
    · intro u hu
      rcases eq_or_lt_of_le hu.2 with rfl | hu'
      · simp [hγc]; linarith
      · simpa [hγc] using (hbound u (abs_lt.2 ⟨hu.1, hu'⟩)).1
    · intro u hu
      rcases eq_or_lt_of_le hu.1 with rfl | hu'
      · simp [hγc]; linarith
      · simpa [hγc] using (hbound u (abs_lt.2 ⟨hu', hu.2⟩)).2
    all_goals simp [hderiv c (habs c (le_abs_self c)),
        hderiv (-c) (habs (-c) (by simp [abs_of_pos hcpos]))]
  have hzero : ∀ {x y}, (∀ u ∈ uIcc x y, R < |u|) → winding (deriv γ) x y = 0 := fun {x y} h ↦ by
    refine winding_eq_zero_of_re_pos (hγ.continuous_deriv le_rfl) h0
      (fun u hu ↦ by simp [hderiv u (h u hu)]) ?_
    rw [hderiv x (h x left_mem_uIcc), hderiv y (h y right_mem_uIcc)]
  have h1 : winding (deriv γ) (-c) a = 0 := hzero fun u hu ↦ by
    rw [uIcc_of_le (by linarith [neg_abs_le a, hRc.2.2.1])] at hu
    linarith [neg_le_abs u, hu.2]
  have h2 : winding (deriv γ) b c = 0 := hzero fun u hu ↦ by
    rw [uIcc_of_le (by linarith [le_abs_self b, hRc.2.2.2])] at hu
    linarith [le_abs_self u, hu.1]
  have h3 := winding_add (γ := deriv γ) (a := -c) (b := a) (c := c)
  have h4 := winding_add (γ := deriv γ) (a := a) (b := b) (c := c)
  linarith

/-- The velocity of an embedded line in the cylinder `ℝ × S¹` that runs straight up outside a
bounded interval of parameters, in the coordinates height and angle, does not turn across that
interval, however often the line winds around the cylinder. -/
theorem winding_cylinder_eq_zero {R : ℝ} {h : ℝ → ℝ} {z : ℝ → ℂ} (hh : ContDiff ℝ 1 h)
    (hz : ContDiff ℝ 1 z) (hnorm : ∀ t, ‖z t‖ = 1)
    (hinj : Function.Injective fun t ↦ (h t, z t))
    (h0 : ∀ t, (deriv h t, deriv z t) ≠ 0)
    (hout : ∀ t, R < |t| → h t = t ∧ deriv h t = 1 ∧ deriv z t = 0)
    (ha : a < -R) (hb : R < b) :
    winding (fun t ↦ deriv h t + (starRingEnd ℂ (z t) * deriv z t).im * I) a b = 0 := by
  obtain ⟨v, hv⟩ : ∃ v : ℝ → ℝ, v = fun t ↦ (starRingEnd ℂ (z t) * deriv z t).im := ⟨_, rfl⟩
  have hvc : Continuous v := by
    have := hz.continuous_deriv le_rfl
    have := hz.continuous
    rw [hv]
    fun_prop
  have hzz : ∀ t, starRingEnd ℂ (z t) * z t = 1 := fun t ↦ by
    rw [mul_comm, mul_conj, normSq_eq_norm_sq, hnorm]
    simp
  -- the velocity on the circle is `i v z`
  have hz' : ∀ t, deriv z t = v t * I * z t := fun t ↦ by
    have hd := (hz.differentiable one_ne_zero t).hasDerivAt
    have hconst : HasDerivAt (fun u ↦ starRingEnd ℂ (z u) * z u) 0 t := by
      simpa [hzz] using hasDerivAt_const t (1 : ℂ)
    have hsum := ((conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd).mul hd).unique
      hconst
    simp only [ContinuousLinearEquiv.coe_coe, conjCLE_apply, Function.comp_apply] at hsum
    have hre : (starRingEnd ℂ (z t) * deriv z t).re = 0 := by
      have := congrArg re hsum
      simp at this
      simp
      linarith
    have himg : starRingEnd ℂ (z t) * deriv z t = v t * I := by
      rw [hv]
      exact Complex.ext (by rw [hre]; simp) (by simp)
    calc deriv z t = starRingEnd ℂ (z t) * z t * deriv z t := by rw [hzz, one_mul]
      _ = z t * (starRingEnd ℂ (z t) * deriv z t) := by ring
      _ = _ := by rw [himg]; ring
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ → ℝ, θ = fun t ↦ ∫ u in (0 : ℝ)..t, v u := ⟨_, rfl⟩
  have hθ' : ∀ t, HasDerivAt θ (v t) t := fun t ↦ hθ ▸
    intervalIntegral.integral_hasDerivAt_right (hvc.intervalIntegrable _ _)
      (hvc.stronglyMeasurableAtFilter _ _) hvc.continuousAt
  have hzθ : ∀ t, z t = z 0 * exp (θ t * I) := fun t ↦ by
    have hd : ∀ u, HasDerivAt (fun x ↦ z x * exp (-(θ x * I))) 0 u := fun u ↦
      ((hz.differentiable one_ne_zero u).hasDerivAt.mul
        (((hθ' u).ofReal_comp.mul_const I).neg.cexp)).congr_deriv (by rw [hz' u]; ring)
    have := is_const_of_deriv_eq_zero (fun u ↦ (hd u).differentiableAt) (fun u ↦ (hd u).deriv) t 0
    simp [hθ, exp_neg] at this ⊢
    field_simp at this
    exact this.trans (mul_comm _ _)
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → ℂ, γ = fun t ↦ (h t : ℂ) + θ t * I := ⟨_, rfl⟩
  have hγ' : ∀ t, HasDerivAt γ (deriv h t + v t * I) t := fun t ↦ hγ ▸
    (hh.differentiable one_ne_zero t).hasDerivAt.ofReal_comp.add
      ((hθ' t).ofReal_comp.mul_const I)
  have hderiv : deriv γ = fun t ↦ ((deriv h t : ℝ) : ℂ) + v t * I := funext fun t ↦ (hγ' t).deriv
  have hcd : ContDiff ℝ 1 γ := by
    refine contDiff_one_iff_deriv.2 ⟨fun t ↦ (hγ' t).differentiableAt, hderiv ▸ ?_⟩
    have := hh.continuous_deriv le_rfl
    fun_prop
  have hne : ∀ t, deriv γ t ≠ 0 := fun t heq ↦ by
    rw [hderiv] at heq
    have h1 := congrArg re heq
    have h2 := congrArg im heq
    simp at h1 h2
    exact h0 t (by simp [h1, hz' t, h2])
  have hinj' : Function.Injective γ := fun s t hst ↦ by
    have h1 := congrArg re hst
    have h2 := congrArg im hst
    simp [hγ] at h1 h2
    exact hinj (by simp only [Prod.mk.injEq]; exact ⟨h1, by rw [hzθ s, hzθ t, h2]⟩)
  have := winding_deriv_eq_zero_of_straight hcd hne hinj'
    (fun t ht ↦ by simp [hγ, (hout t ht).1])
    (fun t ht ↦ by simp [hderiv, hv, (hout t ht).2.1, (hout t ht).2.2]) ha hb
  rwa [hderiv, hv] at this

end CobordismLow
