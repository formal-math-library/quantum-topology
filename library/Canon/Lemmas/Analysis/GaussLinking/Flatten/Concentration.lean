/-
Concentration of the flattened Gauss kernel at the crossings.
-/
import Canon.Lemmas.Analysis.GaussLinking.Flatten.Box
import Canon.Lemmas.Analysis.GaussLinking.PlaneIntegral

/-!
# Concentration of the flattened kernel

When two space curves are flattened towards the plane by the factor `l`, the Gauss integrand
becomes a function `l N / √(P + l² Z²)³` on the parameter plane, where `P` is the squared distance
of the plane projections, `Z` the difference of heights and `N` the numerator.  As `l → 0` the
mass of this function concentrates at the zeros of `P`, the crossings.

* `GaussLinking.integral_plane_linear`: the integral over the plane of
  `(|y₁ a - y₂ b|² + h²)^(-3/2)` is `2π / (|det (a, b)| |h|)`.
* `GaussLinking.tendsto_setIntegral_box`: the limit of the integral over a small box around a
  crossing, by rescaling and dominated convergence.
* `GaussLinking.tendsto_setIntegral_of_boxes`: the limit of the integral over a compact set
  containing finitely many crossings.
-/

open MeasureTheory Set Filter Topology Real

namespace GaussLinking

/-! ### Integrals over the plane -/

/-- The inverse cube of a square root as a real power. -/
theorem sqrt_cube_inv_eq_rpow {x : ℝ} (hx : 0 < x) :
    (Real.sqrt x ^ 3)⁻¹ = x ^ (-(3 : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_neg hx.le]
  norm_num

/-- `(1 + x² + y²)^(-3/2)` is integrable on the plane. -/
theorem integrable_plane_one :
    Integrable (fun y : ℝ × ℝ => (Real.sqrt (1 + y.1 ^ 2 + y.2 ^ 2) ^ 3)⁻¹) := by
  have h0 : Integrable (fun y : ℝ × ℝ => ((1 : ℝ) + ‖y‖ ^ 2) ^ (-(3 : ℝ) / 2)) := by
    apply integrable_rpow_neg_one_add_norm_sq
    simp
    norm_num
  have hc : Continuous (fun y : ℝ × ℝ => (Real.sqrt (1 + y.1 ^ 2 + y.2 ^ 2) ^ 3)⁻¹) := by
    refine Continuous.inv₀ (by fun_prop) fun y => ?_
    have : 0 < Real.sqrt (1 + y.1 ^ 2 + y.2 ^ 2) := Real.sqrt_pos.mpr (by positivity)
    positivity
  refine h0.mono' hc.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  have hn : ‖y‖ ^ 2 ≤ y.1 ^ 2 + y.2 ^ 2 := by
    rw [Prod.norm_def]
    rcases le_total ‖y.1‖ ‖y.2‖ with h | h
    · rw [max_eq_right h, Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg y.1]
    · rw [max_eq_left h, Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg y.2]
  have hpos : 0 < 1 + ‖y‖ ^ 2 := by positivity
  have hpos' : 0 < 1 + y.1 ^ 2 + y.2 ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_of_pos (by
    have : 0 < Real.sqrt (1 + y.1 ^ 2 + y.2 ^ 2) := Real.sqrt_pos.mpr hpos'
    positivity)]
  rw [← sqrt_cube_inv_eq_rpow hpos]
  have hs : 0 < Real.sqrt (1 + ‖y‖ ^ 2) := Real.sqrt_pos.mpr hpos
  apply inv_anti₀ (by positivity)
  apply pow_le_pow_left₀ hs.le
  apply Real.sqrt_le_sqrt
  linarith

/-- A function on the plane bounded below by a positive multiple of `1 + x² + y²` has an
integrable `-3/2`-th power. -/
theorem integrable_plane_of_le {Q : ℝ × ℝ → ℝ} (hQ : Continuous Q) {κ : ℝ} (hκ : 0 < κ)
    (hle : ∀ y, κ * (1 + y.1 ^ 2 + y.2 ^ 2) ≤ Q y) :
    Integrable (fun y : ℝ × ℝ => (Real.sqrt (Q y) ^ 3)⁻¹) := by
  have hQpos : ∀ y, 0 < Q y := fun y => lt_of_lt_of_le (by positivity) (hle y)
  have hc : Continuous (fun y : ℝ × ℝ => (Real.sqrt (Q y) ^ 3)⁻¹) := by
    refine Continuous.inv₀ (by fun_prop) fun y => ?_
    have : 0 < Real.sqrt (Q y) := Real.sqrt_pos.mpr (hQpos y)
    positivity
  refine (integrable_plane_one.const_mul ((Real.sqrt κ ^ 3)⁻¹)).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  have hs : 0 < Real.sqrt (Q y) := Real.sqrt_pos.mpr (hQpos y)
  have hsκ : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  have hpos' : 0 < 1 + y.1 ^ 2 + y.2 ^ 2 := by positivity
  have hs1 : 0 < Real.sqrt (1 + y.1 ^ 2 + y.2 ^ 2) := Real.sqrt_pos.mpr hpos'
  rw [Real.norm_eq_abs, abs_of_pos (by positivity), ← mul_inv, ← mul_pow, ← Real.sqrt_mul hκ.le]
  apply inv_anti₀ (by
    have : 0 < Real.sqrt (κ * (1 + y.1 ^ 2 + y.2 ^ 2)) := Real.sqrt_pos.mpr (by positivity)
    positivity)
  apply pow_le_pow_left₀ (Real.sqrt_nonneg _)
  exact Real.sqrt_le_sqrt (hle y)


/-- The integral of `(|y₁ a - y₂ b|² + h²)^(-3/2)` over the plane, for linearly independent
vectors `a = (a₁, a₂)` and `b = (b₁, b₂)` and `h ≠ 0`. -/
theorem integral_plane_linear (a₁ a₂ b₁ b₂ h : ℝ) (hD : a₁ * b₂ - a₂ * b₁ ≠ 0) (hh : h ≠ 0) :
    ∫ y : ℝ × ℝ, (Real.sqrt ((a₁ * y.1 - b₁ * y.2) ^ 2 + (a₂ * y.1 - b₂ * y.2) ^ 2 + h ^ 2) ^ 3)⁻¹
      = 2 * π / (|a₁ * b₂ - a₂ * b₁| * |h|) := by
  have hdet : det3 ((a₁, a₂, 0) : ℝ × ℝ × ℝ) (-b₁, -b₂, 0) (0, 0, h)
      = -((a₁ * b₂ - a₂ * b₁) * h) := by
    simp only [det3]; ring
  have hne : det3 ((a₁, a₂, 0) : ℝ × ℝ × ℝ) (-b₁, -b₂, 0) (0, 0, h) ≠ 0 := by
    rw [hdet]; exact neg_ne_zero.mpr (mul_ne_zero hD hh)
  have key := integral_planeKernel hne
  rw [hdet, abs_neg, abs_mul] at key
  rw [← key]
  congr 1
  funext y
  simp only [planeKernel, dot3, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, one_div]
  congr 3
  ring

/-! ### The local limit -/

/-- Change of variables `x = p + l • y` in the plane. -/
theorem integral_eq_sq_mul_integral_comp (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) {l : ℝ} (hl : 0 < l) :
    ∫ x, f x = l ^ 2 * ∫ y, f (p + l • y) := by
  have h1 := Measure.integral_comp_smul (volume : Measure (ℝ × ℝ)) (fun z => f (p + z)) l
  have h2 : ∫ z, f (p + z) = ∫ x, f x := integral_add_left_eq_self f p
  rw [h1, h2]
  have : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  rw [this, abs_of_pos (by positivity), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity),
    one_mul]

/-- The local limit: the mass of the flattened kernel concentrating at a crossing. -/
theorem tendsto_setIntegral_box {N P Z q : ℝ × ℝ → ℝ} (hN : Continuous N) (hP : Continuous P)
    (hZ : Continuous Z) (p : ℝ × ℝ) {ρ m h₀ : ℝ} (hρ : 0 < ρ) (hm : 0 < m) (hh₀ : 0 < h₀)
    (hPm : ∀ x ∈ box p ρ, m * ((x.1 - p.1) ^ 2 + (x.2 - p.2) ^ 2) ≤ P x)
    (hZh : ∀ x ∈ box p ρ, h₀ ≤ |Z x|)
    (hq : ∀ y : ℝ × ℝ, Tendsto (fun l : ℝ => P (p + l • y) / l ^ 2) (𝓝[>] 0) (𝓝 (q y))) :
    Tendsto (fun l : ℝ => ∫ x in box p ρ, l * N x / Real.sqrt (P x + l ^ 2 * Z x ^ 2) ^ 3)
      (𝓝[>] 0) (𝓝 (∫ y : ℝ × ℝ, N p / Real.sqrt (q y + Z p ^ 2) ^ 3)) := by
  -- the rescaled integrand
  set F : ℝ → ℝ × ℝ → ℝ := fun l x => l * N x / Real.sqrt (P x + l ^ 2 * Z x ^ 2) ^ 3 with hF
  set G : ℝ → ℝ × ℝ → ℝ := fun l y => l ^ 2 * (box p ρ).indicator (F l) (p + l • y) with hG
  have hFm : ∀ l, Measurable (F l) := by
    intro l
    have := hN.measurable; have := hP.measurable; have := hZ.measurable
    simp only [hF]
    fun_prop
  have hGm : ∀ l, Measurable (G l) := by
    intro l
    simp only [hG]
    refine measurable_const.mul ?_
    exact ((hFm l).indicator (measurableSet_box p ρ)).comp (by fun_prop)
  -- the integral over the box is the integral of the rescaled integrand
  have hchange : ∀ l : ℝ, 0 < l → ∫ x in box p ρ, F l x = ∫ y, G l y := by
    intro l hl
    rw [← integral_indicator (measurableSet_box p ρ),
      integral_eq_sq_mul_integral_comp _ p hl, ← integral_const_mul]
  -- the bound
  obtain ⟨M, hM⟩ := (isCompact_box p ρ).exists_bound_of_continuousOn hN.continuousOn
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM p (by simp [mem_box, hρ.le]))
  set bound : ℝ × ℝ → ℝ := fun y => M * (Real.sqrt (m * (y.1 ^ 2 + y.2 ^ 2) + h₀ ^ 2) ^ 3)⁻¹
    with hbound
  have hbound_int : Integrable bound := by
    refine (integrable_plane_of_le (Q := fun y : ℝ × ℝ => m * (y.1 ^ 2 + y.2 ^ 2) + h₀ ^ 2)
      (κ := min m (h₀ ^ 2)) (by fun_prop) (lt_min hm (by positivity)) fun y => ?_).const_mul M
    have h1 : min m (h₀ ^ 2) ≤ m := min_le_left _ _
    have h2 : min m (h₀ ^ 2) ≤ h₀ ^ 2 := min_le_right _ _
    have h3 : 0 < min m (h₀ ^ 2) := lt_min hm (by positivity)
    nlinarith [sq_nonneg y.1, sq_nonneg y.2]
  have hGbound : ∀ l : ℝ, 0 < l → ∀ y, ‖G l y‖ ≤ bound y := by
    intro l hl y
    have hb0 : 0 ≤ bound y := by
      simp only [hbound]
      have : 0 ≤ Real.sqrt (m * (y.1 ^ 2 + y.2 ^ 2) + h₀ ^ 2) := Real.sqrt_nonneg _
      positivity
    by_cases hx : p + l • y ∈ box p ρ
    · simp only [hG, indicator_of_mem hx, hF]
      have hx1 : (p + l • y).1 - p.1 = l * y.1 := by simp
      have hx2 : (p + l • y).2 - p.2 = l * y.2 := by simp
      have hPx := hPm _ hx
      rw [hx1, hx2] at hPx
      have hZx := hZh _ hx
      have hNx := hM _ hx
      set x := p + l • y with hxdef
      have hZsq : h₀ ^ 2 ≤ Z x ^ 2 := by
        rw [← sq_abs (Z x)]
        exact pow_le_pow_left₀ hh₀.le hZx 2
      have hlow : l ^ 2 * (m * (y.1 ^ 2 + y.2 ^ 2) + h₀ ^ 2) ≤ P x + l ^ 2 * Z x ^ 2 := by
        nlinarith [sq_nonneg l, sq_pos_of_pos hl]
      have hA : 0 < m * (y.1 ^ 2 + y.2 ^ 2) + h₀ ^ 2 := by positivity
      have hsA : 0 < Real.sqrt (m * (y.1 ^ 2 + y.2 ^ 2) + h₀ ^ 2) := Real.sqrt_pos.mpr hA
      have hs : l * Real.sqrt (m * (y.1 ^ 2 + y.2 ^ 2) + h₀ ^ 2)
          ≤ Real.sqrt (P x + l ^ 2 * Z x ^ 2) := by
        have e : l * Real.sqrt (m * (y.1 ^ 2 + y.2 ^ 2) + h₀ ^ 2)
            = Real.sqrt (l ^ 2 * (m * (y.1 ^ 2 + y.2 ^ 2) + h₀ ^ 2)) := by
          rw [Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq hl.le]
        rw [e]
        exact Real.sqrt_le_sqrt hlow
      have hs3 : (l * Real.sqrt (m * (y.1 ^ 2 + y.2 ^ 2) + h₀ ^ 2)) ^ 3
          ≤ Real.sqrt (P x + l ^ 2 * Z x ^ 2) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hs 3
      have hden : 0 < Real.sqrt (P x + l ^ 2 * Z x ^ 2) ^ 3 :=
        lt_of_lt_of_le (by positivity) hs3
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul,
        abs_of_pos (by positivity : (0:ℝ) < l ^ 2), abs_of_pos hl, abs_of_pos hden]
      rw [Real.norm_eq_abs] at hNx
      calc l ^ 2 * (l * |N x| / Real.sqrt (P x + l ^ 2 * Z x ^ 2) ^ 3)
          = l ^ 3 * |N x| / Real.sqrt (P x + l ^ 2 * Z x ^ 2) ^ 3 := by ring
        _ ≤ l ^ 3 * M / (l * Real.sqrt (m * (y.1 ^ 2 + y.2 ^ 2) + h₀ ^ 2)) ^ 3 := by
            apply div_le_div₀ (by positivity) (by gcongr) (by positivity) hs3
        _ = bound y := by
            simp only [hbound]
            field_simp
    · simp only [hG, indicator_of_notMem hx, mul_zero, norm_zero]
      exact hb0
  -- pointwise convergence
  have hp_mem : p ∈ box p ρ := by simp [mem_box, hρ.le]
  have hZp : h₀ ≤ |Z p| := hZh p hp_mem
  have hlim : ∀ y : ℝ × ℝ, Tendsto (fun l : ℝ => G l y) (𝓝[>] 0)
      (𝓝 (N p / Real.sqrt (q y + Z p ^ 2) ^ 3)) := by
    intro y
    have hcont : Tendsto (fun l : ℝ => p + l • y) (𝓝[>] 0) (𝓝 p) := by
      have : Tendsto (fun l : ℝ => p + l • y) (𝓝 0) (𝓝 (p + (0 : ℝ) • y)) := by
        apply Continuous.tendsto
        fun_prop
      simpa using this.mono_left nhdsWithin_le_nhds
    have hNl : Tendsto (fun l : ℝ => N (p + l • y)) (𝓝[>] 0) (𝓝 (N p)) :=
      (hN.tendsto p).comp hcont
    have hZl : Tendsto (fun l : ℝ => Z (p + l • y)) (𝓝[>] 0) (𝓝 (Z p)) :=
      (hZ.tendsto p).comp hcont
    have hq0 : 0 ≤ q y := by
      refine ge_of_tendsto (hq y) ?_
      have hev : ∀ᶠ l : ℝ in 𝓝[>] 0, p + l • y ∈ box p ρ := by
        have hnb : box p ρ ∈ 𝓝 p := by
          rw [box]
          have e : p = (p.1, p.2) := rfl
          rw [e]
          exact prod_mem_nhds (Icc_mem_nhds (by simp; linarith) (by simp; linarith))
            (Icc_mem_nhds (by simp; linarith) (by simp; linarith))
        exact hcont hnb
      filter_upwards [hev, self_mem_nhdsWithin] with l hl hl0
      have := hPm _ hl
      have h0 : 0 ≤ P (p + l • y) := le_trans (by positivity) this
      positivity
    have hden_pos : 0 < q y + Z p ^ 2 := by
      have : 0 < Z p ^ 2 := by
        rw [← sq_abs]
        have : 0 < |Z p| := lt_of_lt_of_le hh₀ hZp
        positivity
      linarith
    have hden : Tendsto (fun l : ℝ => Real.sqrt (P (p + l • y) / l ^ 2 + Z (p + l • y) ^ 2) ^ 3)
        (𝓝[>] 0) (𝓝 (Real.sqrt (q y + Z p ^ 2) ^ 3)) :=
      ((Real.continuous_sqrt.tendsto _).comp ((hq y).add (hZl.pow 2))).pow 3
    have hmain := hNl.div hden (by
      have : 0 < Real.sqrt (q y + Z p ^ 2) := Real.sqrt_pos.mpr hden_pos
      positivity)
    refine hmain.congr' ?_
    have hev : ∀ᶠ l : ℝ in 𝓝[>] 0, p + l • y ∈ box p ρ := by
      have hnb : box p ρ ∈ 𝓝 p := by
        rw [box]
        have e : p = (p.1, p.2) := rfl
        rw [e]
        exact prod_mem_nhds (Icc_mem_nhds (by simp; linarith) (by simp; linarith))
          (Icc_mem_nhds (by simp; linarith) (by simp; linarith))
      exact hcont hnb
    filter_upwards [hev, self_mem_nhdsWithin] with l hl hl0
    have hl0' : (0 : ℝ) < l := hl0
    show N (p + l • y) / Real.sqrt (P (p + l • y) / l ^ 2 + Z (p + l • y) ^ 2) ^ 3 = G l y
    simp only [hG, indicator_of_mem hl, hF]
    have e1 : P (p + l • y) + l ^ 2 * Z (p + l • y) ^ 2
        = l ^ 2 * (P (p + l • y) / l ^ 2 + Z (p + l • y) ^ 2) := by
      field_simp
    rw [e1, Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq hl0'.le, mul_pow]
    generalize Real.sqrt (P (p + l • y) / l ^ 2 + Z (p + l • y) ^ 2) = s
    by_cases hs0 : s = 0
    · subst hs0; simp
    · field_simp
  -- dominated convergence
  have hDCT := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure (ℝ × ℝ)))
    (l := 𝓝[>] (0:ℝ)) (F := G) bound
    (Eventually.of_forall fun l => (hGm l).aestronglyMeasurable)
    (by
      filter_upwards [self_mem_nhdsWithin] with l hl
      exact Eventually.of_forall (hGbound l hl))
    hbound_int (Eventually.of_forall hlim)
  refine hDCT.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with l hl
  exact (hchange l hl).symm


/-! ### The limit over a compact set -/

/-- The limit of the integral of the flattened kernel over a compact set: the mass concentrates
at the finitely many zeros of `P`. -/
theorem tendsto_setIntegral_of_boxes {N P Z : ℝ × ℝ → ℝ} {q : ℝ × ℝ → ℝ × ℝ → ℝ}
    (hN : Continuous N) (hP : Continuous P) (hZ : Continuous Z) (hP0 : ∀ x, 0 ≤ P x)
    {S : Set (ℝ × ℝ)} (hS : IsCompact S) (C : Finset (ℝ × ℝ)) {ρ : ℝ} {m h₀ : ℝ × ℝ → ℝ}
    (hρ : 0 < ρ) (hm : ∀ p ∈ C, 0 < m p) (hh₀ : ∀ p ∈ C, 0 < h₀ p)
    (hsub : ∀ p ∈ C, box p ρ ⊆ S)
    (hdisj : ∀ p ∈ C, ∀ p' ∈ C, p ≠ p' → Disjoint (box p ρ) (box p' ρ))
    (hPm : ∀ p ∈ C, ∀ x ∈ box p ρ, m p * ((x.1 - p.1) ^ 2 + (x.2 - p.2) ^ 2) ≤ P x)
    (hZh : ∀ p ∈ C, ∀ x ∈ box p ρ, h₀ p ≤ |Z x|)
    (hzero : ∀ x ∈ S, P x = 0 → x ∈ C)
    (hq : ∀ p ∈ C, ∀ y : ℝ × ℝ,
      Tendsto (fun l : ℝ => P (p + l • y) / l ^ 2) (𝓝[>] 0) (𝓝 (q p y))) :
    Tendsto (fun l : ℝ => ∫ x in S, l * N x / Real.sqrt (P x + l ^ 2 * Z x ^ 2) ^ 3) (𝓝[>] 0)
      (𝓝 (∑ p ∈ C, ∫ y : ℝ × ℝ, N p / Real.sqrt (q p y + Z p ^ 2) ^ 3)) := by
  classical
  set F : ℝ → ℝ × ℝ → ℝ := fun l x => l * N x / Real.sqrt (P x + l ^ 2 * Z x ^ 2) ^ 3 with hF
  set U : Set (ℝ × ℝ) := ⋃ p ∈ C, box p ρ with hU
  have hSm : MeasurableSet S := hS.measurableSet
  have hUm : MeasurableSet U := Finset.measurableSet_biUnion C fun p _ => measurableSet_box p ρ
  have hUS : U ⊆ S := iUnion₂_subset hsub
  -- positivity of the denominator on `S`
  have hpos : ∀ l : ℝ, 0 < l → ∀ x ∈ S, 0 < P x + l ^ 2 * Z x ^ 2 := by
    intro l hl x hx
    rcases (hP0 x).eq_or_lt with h0 | h0
    · have hxC : x ∈ C := hzero x hx h0.symm
      have hZx : 0 < |Z x| := lt_of_lt_of_le (hh₀ x hxC) (hZh x hxC x (self_mem_box x hρ.le))
      have : 0 < Z x ^ 2 := by rw [← sq_abs]; positivity
      have : 0 < l ^ 2 * Z x ^ 2 := by positivity
      linarith
    · have : 0 ≤ l ^ 2 * Z x ^ 2 := by positivity
      linarith
  have hFcont : ∀ l : ℝ, 0 < l → ContinuousOn (F l) S := by
    intro l hl
    simp only [hF]
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_
    have : 0 < Real.sqrt (P x + l ^ 2 * Z x ^ 2) := Real.sqrt_pos.mpr (hpos l hl x hx)
    positivity
  have hFint : ∀ l : ℝ, 0 < l → IntegrableOn (F l) S := fun l hl =>
    (hFcont l hl).integrableOn_compact hS
  -- splitting of the integral
  have hsplit : ∀ l : ℝ, 0 < l →
      ∫ x in S, F l x = (∑ p ∈ C, ∫ x in box p ρ, F l x) + ∫ x in S \ U, F l x := by
    intro l hl
    have h1 : ∫ x in U, F l x = ∑ p ∈ C, ∫ x in box p ρ, F l x := by
      refine integral_biUnion_finset C (fun p _ => measurableSet_box p ρ) ?_ fun p hp =>
        (hFint l hl).mono_set (hsub p hp)
      intro p hp p' hp' hne
      exact hdisj p hp p' hp' hne
    have h2 : ∫ x in S, F l x = (∫ x in U, F l x) + ∫ x in S \ U, F l x := by
      have hSU : S = U ∪ S \ U := (union_sdiff_cancel hUS).symm
      conv_lhs => rw [hSU]
      exact setIntegral_union disjoint_sdiff_right (hSm.diff hUm) ((hFint l hl).mono_set hUS)
        ((hFint l hl).mono_set sdiff_subset)
    rw [h2, h1]
  -- the bound away from the crossings
  set S' : Set (ℝ × ℝ) := S \ ⋃ p ∈ C, openBox p ρ with hS'
  have hS'c : IsCompact S' := hS.diff (isOpen_biUnion fun p _ => isOpen_openBox p ρ)
  have hS'pos : ∀ x ∈ S', 0 < P x := by
    intro x hx
    rcases (hP0 x).eq_or_lt with h0 | h0
    · exfalso
      have hxC : x ∈ C := hzero x hx.1 h0.symm
      exact hx.2 (mem_biUnion hxC (self_mem_openBox x hρ))
    · exact h0
  obtain ⟨δ, hδ, hδP⟩ : ∃ δ > 0, ∀ x ∈ S', δ ≤ P x := by
    rcases S'.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := hS'c.exists_isMinOn hne hP.continuousOn
      exact ⟨P x₀, hS'pos x₀ hx₀, fun x hx => hmin hx⟩
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hN.continuousOn
  have hVS' : S \ U ⊆ S' := by
    intro x hx
    refine ⟨hx.1, fun hxU => hx.2 ?_⟩
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hxU
    exact mem_biUnion hp (openBox_subset_box p ρ hxp)
  have hVfin : volume (S \ U) < ⊤ :=
    lt_of_le_of_lt (measure_mono sdiff_subset) hS.measure_lt_top
  have hsδ : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hrem : ∀ l : ℝ, 0 < l →
      ‖∫ x in S \ U, F l x‖ ≤ l * (|M| / Real.sqrt δ ^ 3 * (volume (S \ U)).toReal) := by
    intro l hl
    have hb : ∀ x ∈ S \ U, ‖F l x‖ ≤ l * |M| / Real.sqrt δ ^ 3 := by
      intro x hx
      have hx' := hVS' hx
      have hPx := hδP x hx'
      have hNx : |N x| ≤ |M| := by
        have := hM x hx.1
        rw [Real.norm_eq_abs] at this
        exact this.trans (le_abs_self M)
      have hle : Real.sqrt δ ≤ Real.sqrt (P x + l ^ 2 * Z x ^ 2) := by
        apply Real.sqrt_le_sqrt
        have : 0 ≤ l ^ 2 * Z x ^ 2 := by positivity
        linarith
      have hle3 : Real.sqrt δ ^ 3 ≤ Real.sqrt (P x + l ^ 2 * Z x ^ 2) ^ 3 :=
        pow_le_pow_left₀ hsδ.le hle 3
      have hden : 0 < Real.sqrt (P x + l ^ 2 * Z x ^ 2) ^ 3 := lt_of_lt_of_le (by positivity) hle3
      simp only [hF]
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hl, abs_of_pos hden]
      exact div_le_div₀ (by positivity) (by gcongr) (by positivity) hle3
    have := norm_setIntegral_le_of_norm_le_const hVfin hb
    calc ‖∫ x in S \ U, F l x‖ ≤ l * |M| / Real.sqrt δ ^ 3 * (volume (S \ U)).toReal := this
      _ = l * (|M| / Real.sqrt δ ^ 3 * (volume (S \ U)).toReal) := by ring
  have hrem0 : Tendsto (fun l : ℝ => ∫ x in S \ U, F l x) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hup : Tendsto (fun l : ℝ => l * (|M| / Real.sqrt δ ^ 3 * (volume (S \ U)).toReal))
        (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun l : ℝ => l * (|M| / Real.sqrt δ ^ 3 * (volume (S \ U)).toReal))
          (𝓝 0) (𝓝 (0 * (|M| / Real.sqrt δ ^ 3 * (volume (S \ U)).toReal))) :=
        (continuous_id.mul continuous_const).tendsto 0
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun l => norm_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with l hl
    exact hrem l hl
  have hsum : Tendsto (fun l : ℝ => ∑ p ∈ C, ∫ x in box p ρ, F l x) (𝓝[>] 0)
      (𝓝 (∑ p ∈ C, ∫ y : ℝ × ℝ, N p / Real.sqrt (q p y + Z p ^ 2) ^ 3)) :=
    tendsto_finsetSum C fun p hp =>
      tendsto_setIntegral_box hN hP hZ p hρ (hm p hp) (hh₀ p hp) (hPm p hp) (hZh p hp) (hq p hp)
  have htot := hsum.add hrem0
  rw [add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with l hl
  exact (hsplit l hl).symm

end GaussLinking
