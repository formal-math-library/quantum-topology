/-
The degenerate sine `sinh (k u) / k`, with value `u` for `k = 0`.
-/
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The degenerate sine

For a complex `k` the function `sinh (k u) / k`, and `u` for `k = 0`, is the odd solution of
`h'' = k² h` with derivative `1` at the origin.  Its logarithmic derivative is bounded along a
filter at infinity that translations preserve, and a periodic entire function bounded along this
filter is constant.

## Main definitions

* `degenerateSine`, `degenerateCosine`: the function and its derivative.
* `degenerateAtInfinity`: the filter.

## Main results

* `degenerateSine_sub_mul_add`: `h (x - v) h (x + v) = h x ² - h v ²`.
* `exists_eq_const_of_bounded_degenerateAtInfinity`: the Liouville theorem for this filter.
-/

noncomputable section

open Filter Topology Complex

/-- `sinh (k u) / k`, and `u` for `k = 0`. -/
def degenerateSine (k u : ℂ) : ℂ :=
  if k = 0 then u else Complex.sinh (k * u) / k

/-- `cosh (k u)`, the derivative of the degenerate sine. -/
def degenerateCosine (k u : ℂ) : ℂ :=
  Complex.cosh (k * u)

variable (k : ℂ)

theorem degenerateSine_of_zero (u : ℂ) : degenerateSine 0 u = u := if_pos rfl

theorem hasDerivAt_degenerateSine (u : ℂ) :
    HasDerivAt (degenerateSine k) (degenerateCosine k u) u := by
  by_cases hk : k = 0
  · subst hk
    have h : degenerateSine 0 = fun u => u := funext degenerateSine_of_zero
    simpa [h, degenerateCosine] using hasDerivAt_id' u
  · have h : degenerateSine k = fun u => Complex.sinh (k * u) / k := funext fun u => if_neg hk
    rw [h, degenerateCosine]
    simpa [hk, Function.comp_def] using ((Complex.hasDerivAt_sinh _).comp u
      ((hasDerivAt_id' u).const_mul k)).div_const k

theorem hasDerivAt_degenerateCosine (u : ℂ) :
    HasDerivAt (degenerateCosine k) (k ^ 2 * degenerateSine k u) u := by
  refine ((Complex.hasDerivAt_cosh _).comp u ((hasDerivAt_id' u).const_mul k)).congr_deriv ?_
  by_cases hk : k = 0
  · simp [hk]
  · rw [degenerateSine, if_neg hk]
    field_simp

theorem differentiable_degenerateSine : Differentiable ℂ (degenerateSine k) := fun u =>
  (hasDerivAt_degenerateSine k u).differentiableAt

theorem differentiable_degenerateCosine : Differentiable ℂ (degenerateCosine k) := fun u =>
  (hasDerivAt_degenerateCosine k u).differentiableAt

@[simp]
theorem degenerateSine_zero : degenerateSine k 0 = 0 := by
  simp [degenerateSine]

theorem degenerateSine_neg (u : ℂ) : degenerateSine k (-u) = -degenerateSine k u := by
  by_cases hk : k = 0 <;> simp [degenerateSine, hk, Complex.sinh_neg, neg_div]

theorem degenerateCosine_sq (u : ℂ) :
    degenerateCosine k u ^ 2 = 1 + k ^ 2 * degenerateSine k u ^ 2 := by
  by_cases hk : k = 0
  · simp [degenerateCosine, hk]
  · rw [degenerateCosine, degenerateSine, if_neg hk, Complex.cosh_sq]
    field_simp
    ring

theorem degenerateSine_add (x v : ℂ) : degenerateSine k (x + v) =
    degenerateSine k x * degenerateCosine k v + degenerateCosine k x * degenerateSine k v := by
  by_cases hk : k = 0
  · simp [degenerateSine, degenerateCosine, hk]
  · simp only [degenerateSine, degenerateCosine, if_neg hk, mul_add, Complex.sinh_add]
    field_simp

theorem degenerateSine_sub_mul_add (x v : ℂ) :
    degenerateSine k (x - v) * degenerateSine k (x + v) =
      degenerateSine k x ^ 2 - degenerateSine k v ^ 2 := by
  have hv : degenerateCosine k (-v) = degenerateCosine k v := by
    simp [degenerateCosine, Complex.cosh_neg]
  rw [sub_eq_add_neg, degenerateSine_add, degenerateSine_add, degenerateSine_neg, hv]
  linear_combination degenerateSine k x ^ 2 * degenerateCosine_sq k v -
    degenerateSine k v ^ 2 * degenerateCosine_sq k x

/-- The filter at infinity along which `|h|` grows and `h' / h` is bounded. -/
def degenerateAtInfinity : Filter ℂ :=
  if k = 0 then Filter.comap (‖·‖) atTop else Filter.comap (fun u => |(k * u).re|) atTop

theorem tendsto_norm_degenerateSine :
    Tendsto (fun u => ‖degenerateSine k u‖) (degenerateAtInfinity k) atTop := by
  by_cases hk : k = 0
  · rw [degenerateAtInfinity, if_pos hk]
    subst hk
    exact tendsto_comap.congr fun u => by simp [degenerateSine_of_zero]
  · rw [degenerateAtInfinity, if_neg hk]
    have hlow : ∀ u, |(k * u).re| / ‖k‖ ≤ ‖degenerateSine k u‖ := fun u => by
      rw [degenerateSine, if_neg hk, norm_div]
      refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
      generalize k * u = w
      calc |w.re| ≤ |Real.sinh w.re| := by
            rcases le_total 0 w.re with h | h
            · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.2 h)]
              exact Real.self_le_sinh_iff.2 h
            · rw [abs_of_nonpos h, abs_of_nonpos (Real.sinh_nonpos_iff.2 h), ← Real.sinh_neg]
              exact Real.self_le_sinh_iff.2 (neg_nonneg.2 h)
        _ ≤ ‖Complex.sinh w‖ := by
            rw [← abs_norm (Complex.sinh _), ← sq_le_sq, Complex.sq_norm, Complex.normSq_apply]
            conv_rhs => rw [← Complex.re_add_im w, Complex.sinh_add, Complex.sinh_mul_I,
              Complex.cosh_mul_I]
            simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
              Complex.sinh_ofReal_re, Complex.sinh_ofReal_im, Complex.cosh_ofReal_re,
              Complex.cosh_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
              Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.I_re, Complex.I_im,
              mul_zero, zero_mul, mul_one, sub_zero, add_zero, zero_add]
            linear_combination mul_self_nonneg (Real.sin w.im) - Real.sin w.im ^ 2 *
              Real.cosh_sq w.re - Real.sinh w.re ^ 2 * Real.sin_sq_add_cos_sq w.im
    exact tendsto_atTop_mono hlow
      (tendsto_comap.atTop_mul_const (inv_pos.2 (norm_pos_iff.2 hk)))

theorem eventually_degenerateSine_ne_zero :
    ∀ᶠ u in degenerateAtInfinity k, degenerateSine k u ≠ 0 :=
  ((tendsto_norm_degenerateSine k).eventually_gt_atTop 0).mono fun _ hu => norm_pos_iff.1 hu

/-- The logarithmic derivative is bounded near infinity. -/
theorem eventually_norm_degenerateCosine_le :
    ∀ᶠ u in degenerateAtInfinity k,
      ‖degenerateCosine k u‖ ≤ (1 + ‖k‖) * ‖degenerateSine k u‖ := by
  filter_upwards [(tendsto_norm_degenerateSine k).eventually_ge_atTop 1] with u hu
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [← norm_pow, degenerateCosine_sq]
  calc ‖1 + k ^ 2 * degenerateSine k u ^ 2‖
      ≤ 1 + ‖k‖ ^ 2 * ‖degenerateSine k u‖ ^ 2 :=
        (norm_add_le _ _).trans (by simp)
    _ ≤ ((1 + ‖k‖) * ‖degenerateSine k u‖) ^ 2 := by
        nlinarith [norm_nonneg k, mul_le_mul hu hu zero_le_one (by linarith), norm_nonneg
          (degenerateSine k u), mul_nonneg (norm_nonneg k) (sq_nonneg ‖degenerateSine k u‖)]

/-- Translations preserve the filter. -/
theorem tendsto_add_degenerateAtInfinity (y : ℂ) :
    Tendsto (fun u => u + y) (degenerateAtInfinity k) (degenerateAtInfinity k) := by
  by_cases hk : k = 0
  · rw [degenerateAtInfinity, if_pos hk, tendsto_comap_iff]
    refine tendsto_atTop_mono (fun u => ?_)
      (tendsto_atTop_add_const_right _ (-‖y‖) (tendsto_comap (f := fun u : ℂ => ‖u‖)))
    have := norm_sub_le (u + y) y
    rw [add_sub_cancel_right] at this
    simp only [Function.comp_apply]
    linarith
  · rw [degenerateAtInfinity, if_neg hk, tendsto_comap_iff]
    refine tendsto_atTop_mono (fun u => ?_)
      (tendsto_atTop_add_const_right _ (-|(k * y).re|)
        (tendsto_comap (f := fun u : ℂ => |(k * u).re|)))
    simp only [Function.comp_apply, mul_add, Complex.add_re]
    linarith [abs_sub_abs_le_abs_add (k * u).re (k * y).re]

instance degenerateAtInfinity_neBot : (degenerateAtInfinity k).NeBot := by
  by_cases hk : k = 0
  · rw [degenerateAtInfinity, if_pos hk]
    refine comap_neBot fun s hs => ?_
    obtain ⟨a, ha⟩ := mem_atTop_sets.1 hs
    exact ⟨(max a 0 : ℝ), by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact ha _ (le_max_left _ _)⟩
  · rw [degenerateAtInfinity, if_neg hk]
    refine comap_neBot fun s hs => ?_
    obtain ⟨a, ha⟩ := mem_atTop_sets.1 hs
    exact ⟨(max a 0 : ℝ) / k, by
      rw [mul_div_cancel₀ _ hk, Complex.ofReal_re, abs_of_nonneg (le_max_right _ _)]
      exact ha _ (le_max_left _ _)⟩

/-- A periodic entire function bounded near infinity is constant: the period is `π i / k`, and
none is needed for `k = 0`. -/
theorem exists_eq_const_of_bounded_degenerateAtInfinity {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℂ → E} (hf : Differentiable ℂ f)
    (hper : k ≠ 0 → ∀ u, f (u + Real.pi * Complex.I / k) = f u) {C : ℝ}
    (hb : ∀ᶠ u in degenerateAtInfinity k, ‖f u‖ ≤ C) : ∃ v, ∀ u, f u = v := by
  refine ⟨f 0, fun u => hf.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.2 ?_) u 0⟩
  by_cases hk : k = 0
  · rw [degenerateAtInfinity, if_pos hk, eventually_comap, eventually_atTop] at hb
    obtain ⟨T, hT⟩ := hb
    obtain ⟨C', hC'⟩ := (isCompact_closedBall (0 : ℂ) T).exists_bound_of_continuousOn
      hf.continuous.continuousOn
    refine ⟨max C C', ?_⟩
    rintro _ ⟨u, rfl⟩
    rcases le_or_gt T ‖u‖ with h | h
    · exact (hT _ h u rfl).trans (le_max_left _ _)
    · exact (hC' u (by simpa using h.le)).trans (le_max_right _ _)
  · rw [degenerateAtInfinity, if_neg hk, eventually_comap, eventually_atTop] at hb
    obtain ⟨T, hT⟩ := hb
    obtain ⟨C', hC'⟩ := ((isCompact_Icc.reProdIm isCompact_Icc : IsCompact
        ((Set.Icc (-T) T) ×ℂ (Set.Icc (0 : ℝ) Real.pi))).image
          (continuous_const_mul k⁻¹)).exists_bound_of_continuousOn hf.continuous.continuousOn
    refine ⟨max C C', ?_⟩
    rintro _ ⟨u, rfl⟩
    rcases le_or_gt T |(k * u).re| with h | h
    · exact (hT _ h u rfl).trans (le_max_left _ _)
    have hP : Function.Periodic f (Real.pi * Complex.I / k) := hper hk
    set n : ℤ := ⌊(k * u).im / Real.pi⌋
    have hfu : f u = f (u - n • (Real.pi * Complex.I / k)) := (hP.sub_zsmul_eq n).symm
    refine hfu ▸ (hC' _ ⟨k * u - n • (Real.pi * Complex.I : ℂ), ⟨?_, ?_⟩, ?_⟩).trans
      (le_max_right _ _)
    · simpa [zsmul_eq_mul, abs_le] using h.le
    · simp only [Set.mem_preimage, zsmul_eq_mul, Complex.sub_im, Complex.mul_im, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re,
        Complex.intCast_im, mul_zero, mul_one, sub_zero, add_zero, Set.mem_Icc]
      have h1 := (le_div_iff₀ Real.pi_pos).1 (Int.floor_le ((k * u).im / Real.pi))
      have h2 := (div_lt_iff₀ Real.pi_pos).1 (Int.lt_floor_add_one ((k * u).im / Real.pi))
      simp only [Complex.mul_im] at h1 h2
      simp only [n, Complex.mul_im]
      constructor <;> linarith
    · simp only [zsmul_eq_mul]
      field_simp
