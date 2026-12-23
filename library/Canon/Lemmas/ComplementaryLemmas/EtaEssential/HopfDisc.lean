import Canon.AlgebraicTopology.Spectrum.StableStem.HopfInvariantOne
import Canon.Lemmas.Kirby.ProjectivePlaneCycles

/-!
# The projective plane as a disc attached along the Hopf map

The points of the complex projective plane are `[(1 - r) a : (1 - r) b : r]` with `(a, b)` in the
unit sphere of `ℂ²` and `0 ≤ r ≤ 1`.  The points with `r = 0` form the line at infinity, a Riemann
sphere, and `(a, b) ↦ [a : b : 0]` is the Hopf map.
-/

open Filter Topology OnePoint Kirby Kirby.ProjectivePlane
open scoped unitInterval

noncomputable section

namespace ComplementaryLemmas.EtaEssential

/-- The points `[y : 1 : 0]` of the projective plane, and `[1 : 0 : 0]` at infinity. -/
def infinityPoint : C(OnePoint ℂ, ProjectivePlane) where
  toFun y := y.elim (mk ⟨![1, 0, 0], fun h => one_ne_zero (congrFun h 0)⟩)
    fun y => mk ⟨![y, 1, 0], fun h => one_ne_zero (congrFun h 1)⟩
  continuous_toFun := by
    refine (continuous_iff _).2 ⟨?_, continuous_mk.comp (Continuous.subtype_mk (by fun_prop) _)⟩
    let g : ℂ → ProjectivePlane := fun z => mk ⟨![1, z, 0], fun h => one_ne_zero (congrFun h 0)⟩
    have hg : Continuous g := continuous_mk.comp (Continuous.subtype_mk (by fun_prop) _)
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    refine ((hg.tendsto 0).comp tendsto_inv₀_cobounded).congr' ?_
    filter_upwards [Bornology.eventually_ne_cobounded (0 : ℂ)] with y hy
    refine mk_eq_mk_iff.2 ⟨y⁻¹, funext fun i => ?_⟩
    fin_cases i <;> simp [hy]

/-- Different points of the Riemann sphere give different points of the plane. -/
theorem injective_infinityPoint : Function.Injective infinityPoint := by
  intro y y' h
  induction y using OnePoint.rec with
  | infty => induction y' using OnePoint.rec with
    | infty => rfl
    | coe y' =>
      obtain ⟨a, ha⟩ := mk_eq_mk_iff.1 h
      have h1 := congrFun ha 0
      have h2 := congrFun ha 1
      simp at h1 h2
      simp [h2] at h1
  | coe y => induction y' using OnePoint.rec with
    | infty =>
      obtain ⟨a, ha⟩ := mk_eq_mk_iff.1 h
      have h2 := congrFun ha 1
      simp at h2
    | coe y' =>
      obtain ⟨a, ha⟩ := mk_eq_mk_iff.1 h
      have h1 := congrFun ha 0
      have h2 := congrFun ha 1
      simp at h1 h2
      rw [← h1, h2, one_mul]

/-- The complex number `(‖x‖² + ‖t‖² - 1) / 2 + i x`. -/
def hopfNumerator (q : EuclideanSpace ℝ (Fin 1) × ℂ) : ℂ :=
  (((‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 - 1) / 2 : ℝ) : ℂ) + (q.1 0 : ℂ) * Complex.I

/-- The number `2 / (‖x‖² + ‖t‖² + 1)`. -/
def hopfScale (q : EuclideanSpace ℝ (Fin 1) × ℂ) : ℝ :=
  2 / (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 + 1)

/-- This number is positive. -/
theorem hopfScale_pos (q : EuclideanSpace ℝ (Fin 1) × ℂ) : 0 < hopfScale q := by
  unfold hopfScale
  positivity

/-- The product with `(‖x‖² + ‖t‖² - 1) / 2`. -/
theorem hopfScale_mul_re (q : EuclideanSpace ℝ (Fin 1) × ℂ) :
    hopfScale q * ((‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 - 1) / 2) = 1 - hopfScale q := by
  have : ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 + 1 ≠ 0 := by positivity
  rw [hopfScale]
  field_simp
  ring

/-- The point of the unit sphere of `ℂ²` over a point of `ℝ × ℂ`, seen from `(1, 0)`. -/
def hopfCoords : C(OnePoint (EuclideanSpace ℝ (Fin 1) × ℂ), ℂ × ℂ) where
  toFun w := w.elim (1, 0) fun q => (hopfScale q : ℂ) • (hopfNumerator q, q.2)
  continuous_toFun := by
    have hd : ∀ q : EuclideanSpace ℝ (Fin 1) × ℂ, ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 + 1 ≠ 0 := fun q => by
      positivity
    have hs : Continuous hopfScale := continuous_const.div (by fun_prop) hd
    have hn : Continuous hopfNumerator := by
      unfold hopfNumerator
      fun_prop
    refine (continuous_iff _).2 ⟨?_, (Complex.continuous_ofReal.comp hs).smul
      (hn.prodMk continuous_snd)⟩
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
      tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (g := fun q => 4 / (1 + ‖q‖)) (fun q => ?_)
      (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_norm_cobounded_atTop))
    have h1 : hopfScale q * (1 + ‖q‖) ≤ 4 / (1 + ‖q‖) := by
      have h : ‖q‖ ^ 2 ≤ ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := by
        rw [Prod.norm_def]
        rcases le_total ‖q.1‖ ‖q.2‖ with h | h
        · rw [max_eq_right h]; nlinarith [sq_nonneg ‖q.1‖]
        · rw [max_eq_left h]; nlinarith [sq_nonneg ‖q.2‖]
      rw [hopfScale, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (1 - ‖q‖)]
    have h2 : (hopfScale q : ℂ) * hopfNumerator q - 1 =
        hopfScale q * (-1 + (q.1 0 : ℂ) * Complex.I) := by
      have h := congrArg ((↑) : ℝ → ℂ) (hopfScale_mul_re q)
      rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one] at h
      rw [hopfNumerator, mul_add, h]
      ring
    have h3 : ‖q.1 0‖ ≤ ‖q‖ := (PiLp.norm_apply_le q.1 0).trans (norm_fst_le q)
    refine (max_le ?_ ?_).trans h1
    · refine (congrArg norm h2).le.trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hopfScale_pos q).le]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (hopfScale_pos q).le
      rw [norm_neg, norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
      exact add_le_add_right h3 1
    · refine (congrArg norm (sub_zero ((hopfScale q : ℂ) * q.2))).le.trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hopfScale_pos q).le]
      exact mul_le_mul_of_nonneg_left ((norm_snd_le q).trans (le_add_of_nonneg_left zero_le_one))
        (hopfScale_pos q).le

/-- The first coordinate in terms of the numerator. -/
theorem hopfCoords_coe_fst (q : EuclideanSpace ℝ (Fin 1) × ℂ) :
    (hopfCoords (q : OnePoint (EuclideanSpace ℝ (Fin 1) × ℂ))).1 = hopfScale q * hopfNumerator q :=
  rfl

/-- The second coordinate. -/
theorem hopfCoords_coe_snd (q : EuclideanSpace ℝ (Fin 1) × ℂ) :
    (hopfCoords (q : OnePoint (EuclideanSpace ℝ (Fin 1) × ℂ))).2 = hopfScale q * q.2 :=
  rfl

/-- The real part of the first coordinate. -/
theorem re_hopfCoords_coe (q : EuclideanSpace ℝ (Fin 1) × ℂ) :
    (hopfCoords (q : OnePoint (EuclideanSpace ℝ (Fin 1) × ℂ))).1.re = 1 - hopfScale q := by
  rw [hopfCoords_coe_fst, Complex.re_ofReal_mul, hopfNumerator, ← hopfScale_mul_re q,
    Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]

/-- The imaginary part of the first coordinate. -/
theorem im_hopfCoords_coe (q : EuclideanSpace ℝ (Fin 1) × ℂ) :
    (hopfCoords (q : OnePoint (EuclideanSpace ℝ (Fin 1) × ℂ))).1.im = hopfScale q * q.1 0 := by
  rw [hopfCoords_coe_fst, Complex.im_ofReal_mul, hopfNumerator, Complex.add_im, Complex.ofReal_im,
    Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]

/-- The values of the Hopf map. -/
theorem hopfMap_coe (q : EuclideanSpace ℝ (Fin 1) × ℂ) (hq : q.2 ≠ 0) :
    Complex.hopfMap (q : OnePoint (EuclideanSpace ℝ (Fin 1) × ℂ)) =
      ((hopfNumerator q / q.2 : ℂ) : OnePoint ℂ) := by
  refine (if_neg hq).trans (congrArg OnePoint.some ?_)
  rw [div_eq_mul_inv (hopfNumerator q), Complex.inv_def, Complex.normSq_eq_norm_sq,
    Complex.real_smul]
  exact (mul_comm _ _).trans (mul_assoc _ _ _)

/-- The points of the sphere go to the line at infinity by the Hopf map. -/
theorem infinityPoint_hopfMap (w : OnePoint (EuclideanSpace ℝ (Fin 1) × ℂ))
    (h : ![(hopfCoords w).1, (hopfCoords w).2, 0] ≠ 0) :
    infinityPoint (Complex.hopfMap w) = mk ⟨![(hopfCoords w).1, (hopfCoords w).2, 0], h⟩ := by
  induction w using OnePoint.rec with
  | infty => rfl
  | coe q =>
    have hs : (hopfScale q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hopfScale_pos q).ne'
    by_cases hq : q.2 = 0
    · rw [show Complex.hopfMap (q : OnePoint (EuclideanSpace ℝ (Fin 1) × ℂ)) = ∞ from if_pos hq]
      have e : (hopfCoords (q : OnePoint (EuclideanSpace ℝ (Fin 1) × ℂ))).2 = 0 :=
        (congrArg ((hopfScale q : ℂ) * ·) hq).trans (mul_zero _)
      have h1 : (hopfCoords (q : OnePoint (EuclideanSpace ℝ (Fin 1) × ℂ))).1 ≠ 0 := fun h1 =>
        h (by rw [h1, e]; ext i; fin_cases i <;> rfl)
      refine mk_eq_mk_iff.2 ⟨((hopfCoords (q : OnePoint (EuclideanSpace ℝ (Fin 1) × ℂ))).1)⁻¹,
        funext fun i => ?_⟩
      fin_cases i <;> simp [e, h1]
    · rw [hopfMap_coe q hq]
      refine mk_eq_mk_iff.2 ⟨(hopfScale q * q.2 : ℂ)⁻¹, funext fun i => ?_⟩
      fin_cases i
      · simp [hopfCoords_coe_fst]
        field_simp
      · simp [hopfCoords_coe_snd]
        field_simp
      · simp

/-- The points of the sphere have norm one. -/
theorem norm_hopfCoords (w : OnePoint (EuclideanSpace ℝ (Fin 1) × ℂ)) :
    ‖(hopfCoords w).1‖ ^ 2 + ‖(hopfCoords w).2‖ ^ 2 = 1 := by
  induction w using OnePoint.rec with
  | infty => simp [show hopfCoords ∞ = (1, 0) from rfl]
  | coe q =>
    have e3 : ‖hopfNumerator q‖ ^ 2 = ((‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 - 1) / 2) ^ 2 + ‖q.1‖ ^ 2 := by
      rw [hopfNumerator, Complex.sq_norm, Complex.normSq_add_mul_I, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    have e4 : ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 + 1 ≠ 0 := by positivity
    rw [hopfCoords_coe_fst, hopfCoords_coe_snd, norm_mul, norm_mul, mul_pow, mul_pow, e3,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, hopfScale]
    field_simp
    ring

/-- The point of `ℝ × ℂ` under a point of the unit sphere. -/
def hopfPoint (v : ℂ × ℂ) : OnePoint (EuclideanSpace ℝ (Fin 1) × ℂ) :=
  if v.1.re = 1 then ∞ else
    ((!₂[(1 - v.1.re)⁻¹ * v.1.im], ((1 - v.1.re)⁻¹ : ℝ) • v.2) : EuclideanSpace ℝ (Fin 1) × ℂ)

/-- It inverts the coordinates. -/
theorem hopfPoint_hopfCoords (w : OnePoint (EuclideanSpace ℝ (Fin 1) × ℂ)) :
    hopfPoint (hopfCoords w) = w := by
  induction w using OnePoint.rec with
  | infty => exact if_pos rfl
  | coe q =>
    have hs := hopfScale_pos q
    unfold hopfPoint
    rw [re_hopfCoords_coe, im_hopfCoords_coe, hopfCoords_coe_snd, if_neg (by linarith),
      sub_sub_cancel, inv_mul_cancel_left₀ hs.ne']
    refine congrArg OnePoint.some (Prod.ext ?_ ?_)
    · ext i
      fin_cases i
      rfl
    · simp [hs.ne']

/-- The coordinates take every value on the unit sphere. -/
theorem hopfCoords_hopfPoint {v : ℂ × ℂ} (hv : ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 = 1) :
    hopfCoords (hopfPoint v) = v := by
  have h1 : ‖v.1‖ ^ 2 = v.1.re ^ 2 + v.1.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  unfold hopfPoint
  split_ifs with h
  · have h2 : v.1.im = 0 := by nlinarith [sq_nonneg ‖v.2‖]
    have h3 : v.2 = 0 := norm_eq_zero.1 (by nlinarith [sq_nonneg ‖v.2‖])
    exact Prod.ext (Complex.ext h.symm h2.symm) h3.symm
  · have hd : 1 - v.1.re ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    set q : EuclideanSpace ℝ (Fin 1) × ℂ :=
      (!₂[(1 - v.1.re)⁻¹ * v.1.im], ((1 - v.1.re)⁻¹ : ℝ) • v.2) with hq
    have e1 : ‖q.1‖ ^ 2 = ((1 - v.1.re)⁻¹ * v.1.im) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
      rfl
    have e2 : ‖q.2‖ ^ 2 = ((1 - v.1.re)⁻¹) ^ 2 * ‖v.2‖ ^ 2 := by
      rw [hq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have e3 : ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 = 2 * (1 - v.1.re)⁻¹ - 1 := by
      rw [e1, e2]
      field_simp
      linear_combination hv - h1
    have e4 : hopfScale q = 1 - v.1.re := by
      rw [hopfScale, e3]
      field_simp
      ring
    refine Prod.ext (Complex.ext ?_ ?_) ?_
    · rw [re_hopfCoords_coe, e4, sub_sub_cancel]
    · rw [im_hopfCoords_coe, e4]
      exact mul_inv_cancel_left₀ hd _
    · rw [hopfCoords_coe_snd, e4, hq, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hd, Complex.ofReal_one, one_mul]

/-- The homogeneous coordinates `((1 - r) a, (1 - r) b, r)`. -/
def discVector (p : I × OnePoint (EuclideanSpace ℝ (Fin 1) × ℂ)) : Fin 3 → ℂ :=
  ![((1 - p.1 : ℝ) : ℂ) * (hopfCoords p.2).1, ((1 - p.1 : ℝ) : ℂ) * (hopfCoords p.2).2,
    ((p.1 : ℝ) : ℂ)]

/-- The first two of these coordinates have norm `1 - r`. -/
theorem norm_discVector (p : I × OnePoint (EuclideanSpace ℝ (Fin 1) × ℂ)) :
    ‖discVector p 0‖ ^ 2 + ‖discVector p 1‖ ^ 2 = (1 - (p.1 : ℝ)) ^ 2 := by
  change ‖((1 - p.1 : ℝ) : ℂ) * (hopfCoords p.2).1‖ ^ 2 +
    ‖((1 - p.1 : ℝ) : ℂ) * (hopfCoords p.2).2‖ ^ 2 = _
  rw [norm_mul, norm_mul, mul_pow, mul_pow, ← mul_add, norm_hopfCoords, mul_one, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

/-- These coordinates are not all zero. -/
theorem discVector_ne_zero (p : I × OnePoint (EuclideanSpace ℝ (Fin 1) × ℂ)) :
    discVector p ≠ 0 := fun h => by
  have h1 := norm_discVector p
  have h2 : ((p.1 : ℝ) : ℂ) = 0 := congrFun h 2
  rw [Complex.ofReal_eq_zero] at h2
  rw [h, h2] at h1
  simp at h1

/-- The point `[(1 - r) a : (1 - r) b : r]` of the plane. -/
def discPoint : C(I × OnePoint (EuclideanSpace ℝ (Fin 1) × ℂ), ProjectivePlane) where
  toFun p := mk ⟨discVector p, discVector_ne_zero p⟩
  continuous_toFun := continuous_mk.comp (Continuous.subtype_mk (by unfold discVector; fun_prop) _)

/-- The centre of the disc. -/
theorem discPoint_zero (w : OnePoint (EuclideanSpace ℝ (Fin 1) × ℂ)) :
    discPoint (0, w) = infinityPoint (Complex.hopfMap w) := by
  have h : ![(hopfCoords w).1, (hopfCoords w).2, 0] = discVector (0, w) := by
    simp [discVector]
  rw [infinityPoint_hopfMap w (h ▸ discVector_ne_zero _)]
  exact congrArg mk (Subtype.ext h.symm)

/-- Every point of the plane is of this form. -/
theorem surjective_discPoint : Function.Surjective discPoint := by
  intro p
  obtain ⟨v, rfl⟩ := surjective_mk p
  obtain ⟨ζ, hζ, hv⟩ := Complex.exists_norm_eq_mul_self (v.1 2)
  set n : ℝ := √(‖v.1 0‖ ^ 2 + ‖v.1 1‖ ^ 2) with hn
  have hn2 : n ^ 2 = ‖v.1 0‖ ^ 2 + ‖v.1 1‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hn0 : 0 ≤ n := Real.sqrt_nonneg _
  obtain ⟨u, hu, h1, h2⟩ : ∃ u : ℂ × ℂ, ‖u.1‖ ^ 2 + ‖u.2‖ ^ 2 = 1 ∧
      (n : ℂ) * u.1 = ζ * v.1 0 ∧ (n : ℂ) * u.2 = ζ * v.1 1 := by
    by_cases h : n = 0
    · have h0 : v.1 0 = 0 := norm_eq_zero.1 (by nlinarith [sq_nonneg ‖v.1 1‖])
      have h1 : v.1 1 = 0 := norm_eq_zero.1 (by nlinarith [sq_nonneg ‖v.1 0‖])
      exact ⟨(1, 0), by simp, by simp [h, h0], by simp [h, h1]⟩
    · have hc : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h
      refine ⟨(ζ * v.1 0 / n, ζ * v.1 1 / n), ?_, mul_div_cancel₀ _ hc, mul_div_cancel₀ _ hc⟩
      simp only [norm_div, norm_mul, hζ, one_mul, Complex.norm_real, Real.norm_of_nonneg hn0]
      rw [div_pow, div_pow, ← add_div, ← hn2, div_self (pow_ne_zero 2 h)]
  have hs : 0 < n + ‖v.1 2‖ := by
    refine lt_of_le_of_ne (by positivity) fun h => v.2 (funext fun i => norm_eq_zero.1 ?_)
    have h0 : n = 0 := by linarith [norm_nonneg (v.1 2)]
    rw [h0] at h hn2
    fin_cases i
    · change ‖v.1 0‖ = 0
      nlinarith [sq_nonneg ‖v.1 1‖]
    · change ‖v.1 1‖ = 0
      nlinarith [sq_nonneg ‖v.1 0‖]
    · exact (zero_add ‖v.1 2‖ ▸ h).symm
  have hr : ‖v.1 2‖ / (n + ‖v.1 2‖) ∈ I := ⟨by positivity, (div_le_one hs).2 (by linarith)⟩
  refine ⟨(⟨_, hr⟩, hopfPoint u), mk_eq_mk_iff.2 ⟨ζ / (n + ‖v.1 2‖ : ℝ), funext fun i => ?_⟩⟩
  have h3 : 1 - ‖v.1 2‖ / (n + ‖v.1 2‖) = n / (n + ‖v.1 2‖) := by
    field_simp
    ring
  have hs' : ((n + ‖v.1 2‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  simp only [discVector, hopfCoords_hopfPoint hu, h3, Complex.ofReal_div]
  fin_cases i
  · change _ * v.1 0 = _ * u.1
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, h1]
  · change _ * v.1 1 = _ * u.2
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, h2]
  · change _ * v.1 2 = _
    rw [div_mul_eq_mul_div, ← hv]
    rfl

/-- The points of the disc over a point of the plane. -/
theorem eq_of_discPoint_eq {p p' : I × OnePoint (EuclideanSpace ℝ (Fin 1) × ℂ)}
    (h : discPoint p = discPoint p') : p.1 = p'.1 ∧ (p.1 = 1 ∨ p.2 = p'.2 ∨
      p.1 = 0 ∧ Complex.hopfMap p.2 = Complex.hopfMap p'.2) := by
  obtain ⟨a, ha⟩ := mk_eq_mk_iff.1 h
  have hi (i : Fin 3) : a * discVector p' i = discVector p i := congrFun ha i
  have h1 : ‖a‖ * (1 - (p'.1 : ℝ)) = 1 - p.1 := by
    have h2 := norm_discVector p
    rw [← hi, ← hi, norm_mul, norm_mul, mul_pow, mul_pow, ← mul_add, norm_discVector,
      ← mul_pow] at h2
    exact (sq_eq_sq₀ (mul_nonneg (norm_nonneg a) (sub_nonneg.2 p'.1.2.2))
      (sub_nonneg.2 p.1.2.2)).1 h2
  have h2 : ‖a‖ * (p'.1 : ℝ) = p.1 := by
    have h3 := congrArg norm (hi 2)
    rw [norm_mul] at h3
    change ‖a‖ * ‖((p'.1 : ℝ) : ℂ)‖ = ‖((p.1 : ℝ) : ℂ)‖ at h3
    rwa [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg p'.1.2.1,
      Real.norm_of_nonneg p.1.2.1] at h3
  have h3 : p.1 = p'.1 := Subtype.ext (by
    have h4 : ‖a‖ = 1 := by linarith
    rw [← h2, h4, one_mul])
  refine ⟨h3, or_iff_not_imp_left.2 fun h5 => ?_⟩
  by_cases h6 : p.1 = 0
  · refine Or.inr ⟨h6, injective_infinityPoint ?_⟩
    rw [← discPoint_zero, ← discPoint_zero]
    exact (congrArg discPoint (Prod.ext h6 rfl : p = (0, p.2))).symm.trans
      (h.trans (congrArg discPoint (Prod.ext (h3 ▸ h6) rfl)))
  · refine Or.inl ?_
    have h7 : a = 1 := by
      have h8 : a * ((p'.1 : ℝ) : ℂ) = ((p.1 : ℝ) : ℂ) := hi 2
      rw [← h3] at h8
      exact (mul_eq_right₀ (Complex.ofReal_ne_zero.2 fun h => h6 (Subtype.ext h))).1 h8
    have h9 : ((1 - p.1 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (sub_ne_zero.2 fun h => h5 (Subtype.ext h.symm))
    rw [← hopfPoint_hopfCoords p.2, ← hopfPoint_hopfCoords p'.2]
    rw [h7] at hi
    refine congrArg hopfPoint (Prod.ext (mul_left_cancel₀ h9 ?_) (mul_left_cancel₀ h9 ?_))
    · refine (hi 0).symm.trans ?_
      rw [one_mul, h3]
      rfl
    · refine (hi 1).symm.trans ?_
      rw [one_mul, h3]
      rfl

/-- The line at infinity is the set of the points with third coordinate zero. -/
theorem exists_infinityPoint_eq_iff (v : { v : Fin 3 → ℂ // v ≠ 0 }) :
    (∃ y, infinityPoint y = mk v) ↔ v.1 2 = 0 := by
  constructor
  · rintro ⟨y, h⟩
    obtain ⟨u, hu, e⟩ : ∃ u : { v : Fin 3 → ℂ // v ≠ 0 }, u.1 2 = 0 ∧ mk v = mk u := by
      cases y <;> exact ⟨_, rfl, h.symm⟩
    obtain ⟨a, ha⟩ := mk_eq_mk_iff.1 e
    rw [← ha, Pi.smul_apply, hu, smul_zero]
  · intro h
    by_cases h1 : v.1 1 = 0
    · have h0 : v.1 0 ≠ 0 := fun h0 => v.2 (by ext i; fin_cases i <;> assumption)
      refine ⟨∞, mk_eq_mk_iff.2 ⟨(v.1 0)⁻¹, funext fun i => ?_⟩⟩
      fin_cases i <;> simp [h0, h1, h]
    · refine ⟨((v.1 0 / v.1 1 : ℂ) : OnePoint ℂ), mk_eq_mk_iff.2 ⟨(v.1 1)⁻¹, funext fun i => ?_⟩⟩
      fin_cases i <;> simp [h1, h, div_eq_inv_mul]

/-- The Hopf map is surjective. -/
theorem surjective_hopfMap : Function.Surjective Complex.hopfMap := by
  intro y
  obtain ⟨⟨r, w⟩, h⟩ := surjective_discPoint (infinityPoint y)
  have h0 : r = 0 := Subtype.ext (Complex.ofReal_eq_zero.1
    ((exists_infinityPoint_eq_iff ⟨_, discVector_ne_zero (r, w)⟩).1 ⟨y, h.symm⟩))
  exact ⟨w, injective_infinityPoint ((discPoint_zero w).symm.trans (h0 ▸ h))⟩

/-- The Riemann sphere at infinity is the line at infinity. -/
theorem exists_infinityPoint_eq_line (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ y, infinityPoint y = line isLinePair_infinity n := by
  change ∃ y, infinityPoint y = lineFun isLinePair_infinity n
  unfold lineFun
  split_ifs
  · exact (exists_infinityPoint_eq_iff _).2 (by simp)
  · exact (exists_infinityPoint_eq_iff _).2 (by simp)

end ComplementaryLemmas.EtaEssential
