/-
Compact parameters for the values of a family over the triangle.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTurnModel
import Canon.Lemmas.FloerAnalysis.TRI.VertexCoordinate

/-!
# Compact parameters for the values of a family over the triangle

A family over the triangle that is a path on each of the three ends has all its values at a
compact set.  In the half plane, where the vertices are `∞`, `1` and `0`, a point is folded to
that set by two radial projections in the coordinates of the ends, continuously, and relatively
close points have close folds.  In particular the maps `H ↦ H + t (H - 1)` move the folds
uniformly little when `t` is small against `1` and `‖H‖`.  The folded points are parametrised
smoothly by an open set of the plane through `(x, y) ↦ x + i y²`.

## Main definitions

* `FloerAnalysis.planeParameterPoint`, `FloerAnalysis.planeParameterSet`: the parametrisation.

## Main results

* `FloerAnalysis.exists_foldedParameter`: the folded parameters.
-/

open Complex Set Metric Filter HeegaardFloer
open scoped Real ContDiff Topology

noncomputable section

namespace FloerAnalysis

/-! ### The radial projection onto a disc -/

/-- The radial projection onto the closed disc of radius `R`. -/
def radialProjection (R : ℝ) (a : ℂ) : ℂ :=
  ((R / max R ‖a‖ : ℝ) : ℂ) * a

/-- Its modulus. -/
theorem norm_radialProjection {R : ℝ} (hR : 0 < R) (a : ℂ) :
    ‖radialProjection R a‖ = R * ‖a‖ / max R ‖a‖ := by
  rw [radialProjection, norm_mul, norm_real,
    Real.norm_of_nonneg (div_nonneg hR.le (hR.le.trans (le_max_left _ _))), div_mul_eq_mul_div]

/-- It fixes the disc. -/
theorem radialProjection_of_le {R : ℝ} (hR : 0 < R) {a : ℂ} (ha : ‖a‖ ≤ R) :
    radialProjection R a = a := by
  rw [radialProjection, max_eq_left ha, div_self hR.ne', ofReal_one, one_mul]

/-- It is continuous. -/
theorem continuous_radialProjection {R : ℝ} (hR : 0 < R) : Continuous (radialProjection R) :=
  (continuous_ofReal.comp (continuous_const.div (continuous_const.max continuous_norm)
    fun _ => (hR.trans_le (le_max_left _ _)).ne')).mul continuous_id

/-- It moves two points closer in proportion to the larger of `R` and the first. -/
theorem norm_radialProjection_sub_le {R : ℝ} (hR : 0 < R) (a b : ℂ) :
    ‖radialProjection R a - radialProjection R b‖ ≤ 2 * R * ‖a - b‖ / max R ‖a‖ := by
  set α := max R ‖a‖
  set β := max R ‖b‖
  have hα : 0 < α := hR.trans_le (le_max_left _ _)
  have hβ : 0 < β := hR.trans_le (le_max_left _ _)
  have e : radialProjection R a - radialProjection R b =
      ((R / α : ℝ) : ℂ) * (a - b) + ((R / α - R / β : ℝ) : ℂ) * b := by
    simp only [radialProjection]
    push_cast
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_of_nonneg (div_nonneg hR.le hα.le),
    Real.norm_eq_abs, show R / α - R / β = R * (β - α) / (α * β) by field_simp,
    abs_div, abs_mul, abs_of_pos hR, abs_of_pos (mul_pos hα hβ)]
  have h1 : |β - α| ≤ ‖a - b‖ := by
    refine (abs_max_sub_max_le_max R ‖b‖ R ‖a‖).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), norm_sub_rev a b]
    exact abs_norm_sub_norm_le b a
  have h2 : ‖b‖ ≤ β := le_max_right _ _
  calc R / α * ‖a - b‖ + R * |β - α| / (α * β) * ‖b‖
      ≤ R / α * ‖a - b‖ + R * ‖a - b‖ / (α * β) * β := by gcongr
    _ = 2 * R * ‖a - b‖ / α := by field_simp; ring

/-- It has the same argument. -/
theorem arg_radialProjection {R : ℝ} (hR : 0 < R) (a : ℂ) :
    arg (radialProjection R a) = arg a :=
  arg_real_mul _ (div_pos hR (hR.trans_le (le_max_left _ _)))

/-! ### The fold -/

/-- Into the annulus between `1 / R` and `R`. -/
def annulusFold (R : ℝ) (H : ℂ) : ℂ :=
  radialProjection R (radialProjection R H⁻¹)⁻¹

/-- Into the annulus and out of a neighbourhood of `1`. -/
def halfPlaneFold (R : ℝ) (H : ℂ) : ℂ :=
  (radialProjection R ((1 + annulusFold R H) / (1 - annulusFold R H)) - 1) /
    (radialProjection R ((1 + annulusFold R H) / (1 - annulusFold R H)) + 1)

/-- The fold into the annulus is a positive multiple, and where it moves it goes to the rims. -/
theorem annulusFold_spec {R : ℝ} (hR : 1 ≤ R) {H : ℂ} (hH : H ≠ 0) :
    (∃ c : ℝ, 0 < c ∧ annulusFold R H = (c : ℂ) * H) ∧ 1 / R ≤ ‖annulusFold R H‖ ∧
      ‖annulusFold R H‖ ≤ R ∧ (1 / R ≤ ‖H‖ → ‖H‖ ≤ R → annulusFold R H = H) ∧
      (R ≤ ‖H‖ → ‖annulusFold R H‖ = R) ∧ (‖H‖ ≤ 1 / R → ‖annulusFold R H‖ = 1 / R) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  set c₁ : ℝ := R / max R ‖H⁻¹‖
  have hc₁ : 0 < c₁ := div_pos hR0 (hR0.trans_le (le_max_left _ _))
  set v : ℂ := (radialProjection R H⁻¹)⁻¹
  have hv : v = ((c₁⁻¹ : ℝ) : ℂ) * H := by
    rw [show v = ((c₁ : ℂ) * H⁻¹)⁻¹ from rfl, mul_inv, inv_inv, ofReal_inv]
  have hvn : ‖v‖ = max (1 / R) ‖H‖ := by
    rw [hv, norm_mul, norm_real, Real.norm_of_nonneg (inv_nonneg.2 hc₁.le),
      show c₁⁻¹ = max R ‖H⁻¹‖ / R from inv_div _ _, norm_inv, div_mul_eq_mul_div,
      max_mul_of_nonneg _ _ (norm_nonneg H), inv_mul_cancel₀ (norm_ne_zero_iff.2 hH),
      ← max_div_div_right hR0.le, mul_div_cancel_left₀ _ hR0.ne', max_comm]
  have hn : ‖annulusFold R H‖ = R * ‖v‖ / max R ‖v‖ := norm_radialProjection hR0 v
  have h1R : 1 / R ≤ R := (div_le_one hR0).2 hR |>.trans hR
  have hbig : R ≤ ‖v‖ → ‖annulusFold R H‖ = R := fun h => by
    rw [hn, max_eq_right h, mul_div_assoc, div_self (hR0.trans_le h).ne', mul_one]
  have hsmall : ‖v‖ ≤ R → ‖annulusFold R H‖ = ‖v‖ := fun h =>
    congrArg norm (radialProjection_of_le hR0 h)
  refine ⟨⟨R / max R ‖v‖ * c₁⁻¹, mul_pos (div_pos hR0 (hR0.trans_le (le_max_left _ _)))
    (inv_pos.2 hc₁), ?_⟩, ?_, ?_, fun h1 h2 => ?_, fun h => hbig ?_, fun h => ?_⟩
  · show radialProjection R v = _
    rw [radialProjection, ofReal_mul, mul_assoc, ← hv]
  · rcases le_total R ‖v‖ with h | h
    · rw [hbig h]; exact h1R
    · rw [hsmall h, hvn]; exact le_max_left _ _
  · rw [hn, div_le_iff₀ (hR0.trans_le (le_max_left _ _))]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hR0.le
  · show radialProjection R (radialProjection R H⁻¹)⁻¹ = H
    rw [radialProjection_of_le hR0 (a := H⁻¹) ?_, inv_inv, radialProjection_of_le hR0 h2]
    rw [norm_inv, inv_le_comm₀ (norm_pos_iff.2 hH) hR0]
    simpa using h1
  · rw [hvn]; exact h.trans (le_max_right _ _)
  · rw [hsmall (by rw [hvn, max_eq_left h]; exact h1R), hvn, max_eq_left h]

/-- The fold into the annulus stays away from `1` no less than the point, up to `1 / 2`. -/
theorem min_le_norm_one_sub_annulusFold {R : ℝ} (hR : 4 ≤ R) {H : ℂ} (hH : H ≠ 0) :
    min ‖1 - H‖ (1 / 2) ≤ ‖1 - annulusFold R H‖ := by
  obtain ⟨-, -, -, hid, hbig, hsmall⟩ := annulusFold_spec (le_trans (by norm_num) hR) hH
  rcases le_total R ‖H‖ with h | h
  · have := norm_sub_norm_le (annulusFold R H) 1
    rw [hbig h, norm_one, norm_sub_rev] at this
    exact (min_le_right _ _).trans (by linarith)
  rcases le_total ‖H‖ (1 / R) with h' | h'
  · have := norm_sub_norm_le (1 : ℂ) (annulusFold R H)
    rw [hsmall h', norm_one] at this
    have : 1 / R ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (le_trans (by norm_num) hR)
    exact (min_le_right _ _).trans (by linarith)
  · rw [hid h' h]
    exact min_le_left _ _

/-- The fold into the annulus moves relatively close points little. -/
theorem norm_annulusFold_sub_le {R : ℝ} (hR : 1 ≤ R) {H H' : ℂ} (hH : H ≠ 0) (hH' : H' ≠ 0) :
    ‖annulusFold R H' - annulusFold R H‖ ≤ 4 * R * ‖H' - H‖ / ‖H'‖ := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  set u := radialProjection R H⁻¹
  set u' := radialProjection R H'⁻¹
  have hne : ∀ {K : ℂ}, K ≠ 0 → radialProjection R K⁻¹ ≠ 0 := fun hK =>
    mul_ne_zero (ofReal_ne_zero.2 (div_pos hR0 (hR0.trans_le (le_max_left _ _))).ne')
      (inv_ne_zero hK)
  have hu : u ≠ 0 := hne hH
  have hu' : u' ≠ 0 := hne hH'
  have h1 := norm_radialProjection_sub_le hR0 H⁻¹ H'⁻¹
  rw [show 2 * R * ‖H⁻¹ - H'⁻¹‖ / max R ‖H⁻¹‖ =
      ‖u‖ * (2 * (‖H' - H‖ / ‖H'‖)) by
    rw [norm_radialProjection hR0, inv_sub_inv hH hH', norm_div, norm_mul, norm_inv]
    have := norm_ne_zero_iff.2 hH
    have := norm_ne_zero_iff.2 hH'
    field_simp] at h1
  have h2 : ‖u'⁻¹ - u⁻¹‖ ≤ 2 * (‖H' - H‖ / ‖H'‖) * ‖u'⁻¹‖ := by
    rw [inv_sub_inv hu' hu, norm_div, norm_mul, norm_inv, div_le_iff₀ (by positivity)]
    refine h1.trans (le_of_eq ?_)
    have := norm_ne_zero_iff.2 hu'
    field_simp
  refine (norm_radialProjection_sub_le hR0 u'⁻¹ u⁻¹).trans ?_
  rw [div_le_iff₀ (hR0.trans_le (le_max_left _ _))]
  refine (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left (le_max_right R _)
    (by positivity))) (by positivity : (0 : ℝ) ≤ 2 * R)).trans_eq ?_
  ring

/-- Bounds along the second projection. -/
theorem annulusFold_ne {R : ℝ} (hR : 4 ≤ R) {H : ℂ} (hH : H ≠ 0) (h1 : H ≠ 1) :
    annulusFold R H ≠ 1 := fun e => by
  have := min_le_norm_one_sub_annulusFold hR hH
  rw [e, sub_self, norm_zero] at this
  exact (lt_min (norm_pos_iff.2 (sub_ne_zero.2 h1.symm)) (by norm_num : (0 : ℝ) < 1 / 2)).not_ge
    this

/-- The projected point in the coordinate at `1`: where it is and how far from `±1`. -/
theorem projection_bounds {R : ℝ} (hR : 4 ≤ R) {A : ℂ} (hA : 1 / R ≤ ‖A‖) (hA' : ‖A‖ ≤ R)
    (hA1 : A ≠ 1) :
    2 / (R + 1) ≤ ‖radialProjection R ((1 + A) / (1 - A)) + 1‖ ∧
      2 / (R * (R + 1)) ≤ ‖radialProjection R ((1 + A) / (1 - A)) - 1‖ ∧
      ‖radialProjection R ((1 + A) / (1 - A))‖ ≤ R := by
  have hR0 : 0 < R := by linarith
  set G := (1 + A) / (1 - A)
  have h1A : (1 : ℂ) - A ≠ 0 := sub_ne_zero.2 hA1.symm
  have hnA : ‖1 - A‖ ≤ R + 1 := by
    have := norm_sub_le (1 : ℂ) A
    rw [norm_one] at this
    linarith
  have hn : ‖radialProjection R G‖ ≤ R := by
    rw [norm_radialProjection hR0, div_le_iff₀ (hR0.trans_le (le_max_left _ _))]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hR0.le
  have hd : 2 / (R * (R + 1)) ≤ 2 / (R + 1) :=
    div_le_div_of_nonneg_left zero_le_two (by linarith) (by nlinarith)
  rcases le_total ‖G‖ R with h | h
  · rw [radialProjection_of_le hR0 h]
    have e1 : G + 1 = 2 / (1 - A) := by
      rw [div_add_one h1A]; ring
    have e2 : G - 1 = 2 * A / (1 - A) := by
      rw [div_sub_one h1A]; ring
    rw [e1, e2, norm_div, norm_div, norm_mul, Complex.norm_ofNat]
    refine ⟨div_le_div_of_nonneg_left zero_le_two (norm_pos_iff.2 h1A) hnA, ?_, h⟩
    calc 2 / (R * (R + 1)) = 2 * (1 / R) / (R + 1) := by field_simp
      _ ≤ 2 * ‖A‖ / ‖1 - A‖ := by
          gcongr
  · have hP : ‖radialProjection R G‖ = R := by
      rw [norm_radialProjection hR0, max_eq_right h, mul_div_assoc,
        div_self (hR0.trans_le h).ne', mul_one]
    have h₁ := norm_sub_norm_le (radialProjection R G) (-1)
    rw [sub_neg_eq_add, norm_neg, norm_one, hP] at h₁
    have h₂ := norm_sub_norm_le (radialProjection R G) 1
    rw [norm_one, hP] at h₂
    have : 2 / (R + 1) ≤ 1 := (div_le_one (add_pos (zero_lt_four.trans_le hR) zero_lt_one)).2
        (by linarith)
    exact ⟨by linarith, by linarith, hn⟩

/-- **Relatively close points have close folds.** -/
theorem norm_halfPlaneFold_sub_le {R : ℝ} (hR : 4 ≤ R) {H H' : ℂ} (hH : H ≠ 0) (h1 : H ≠ 1)
    (hH' : H' ≠ 0) (h1' : H' ≠ 1) :
    ‖halfPlaneFold R H' - halfPlaneFold R H‖ ≤
      8 * R ^ 2 * (R + 1) ^ 2 * (‖H' - H‖ / (‖H'‖ * min ‖1 - H'‖ (1 / 2))) := by
  have hR0 : 0 < R := zero_lt_four.trans_le hR
  set A := annulusFold R H
  set A' := annulusFold R H'
  obtain ⟨-, hA, hA2, -, -, -⟩ := annulusFold_spec (R := R) (le_trans (by norm_num) hR) hH
  obtain ⟨-, hA', hA2', -, -, -⟩ := annulusFold_spec (R := R) (by linarith) hH'
  have hne := annulusFold_ne hR hH h1
  have hne' := annulusFold_ne hR hH' h1'
  set G := (1 + A) / (1 - A)
  set G' := (1 + A') / (1 - A')
  set P := radialProjection R G
  set P' := radialProjection R G'
  obtain ⟨hb, -, -⟩ := projection_bounds hR hA hA2 hne
  obtain ⟨hb', -, -⟩ := projection_bounds hR hA' hA2' hne'
  set m := min ‖1 - H'‖ (1 / 2)
  have hm : 0 < m := lt_min (norm_pos_iff.2 (sub_ne_zero.2 h1'.symm)) (by norm_num)
  have hmA : m ≤ ‖1 - A'‖ := min_le_norm_one_sub_annulusFold hR hH'
  have h1A : (1 : ℂ) - A ≠ 0 := sub_ne_zero.2 hne.symm
  have h1A' : (1 : ℂ) - A' ≠ 0 := sub_ne_zero.2 hne'.symm
  -- the projection in the coordinate at `1`
  have hP : ‖P - P'‖ ≤ 4 * R * ‖A' - A‖ / m := by
    refine (norm_radialProjection_sub_le hR0 G G').trans ?_
    have e : G - G' = -2 * (A' - A) / ((1 - A) * (1 - A')) := by
      rw [div_sub_div _ _ h1A h1A']; ring
    have hone : 1 ≤ ‖1 - A‖ * max R ‖G‖ := by
      have h2 : (2 : ℝ) ≤ ‖1 + A‖ + ‖1 - A‖ := by
        have := norm_add_le (1 + A) (1 - A)
        rw [show 1 + A + (1 - A) = (2 : ℂ) by ring, Complex.norm_ofNat] at this
        exact this
      rcases le_total ‖1 + A‖ 1 with h | h
      · nlinarith [le_max_left R ‖G‖, norm_nonneg (1 - A)]
      · refine h.trans ?_
        calc ‖1 + A‖ = ‖1 - A‖ * ‖G‖ := by
              rw [norm_div, mul_div_cancel₀ _ (norm_ne_zero_iff.2 h1A)]
          _ ≤ ‖1 - A‖ * max R ‖G‖ :=
              mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)
    rw [e, norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
      show 2 * R * (2 * ‖A' - A‖ / (‖1 - A‖ * ‖1 - A'‖)) / max R ‖G‖ =
        4 * R * ‖A' - A‖ / (‖1 - A'‖ * (‖1 - A‖ * max R ‖G‖)) by
        have := norm_ne_zero_iff.2 h1A
        have := norm_ne_zero_iff.2 h1A'
        have := (hR0.trans_le (le_max_left R ‖G‖)).ne'
        field_simp; ring]
    refine div_le_div_of_nonneg_left (by positivity) hm ?_
    calc m = m * 1 := (mul_one m).symm
      _ ≤ ‖1 - A'‖ * (‖1 - A‖ * max R ‖G‖) := mul_le_mul hmA hone zero_le_one (norm_nonneg _)
  -- back to the plane
  have hR1 : 0 < 2 / (R + 1) := by positivity
  have hP0 : P + 1 ≠ 0 := norm_pos_iff.1 (hR1.trans_le hb)
  have hP0' : P' + 1 ≠ 0 := norm_pos_iff.1 (hR1.trans_le hb')
  have e : halfPlaneFold R H' - halfPlaneFold R H = 2 * (P' - P) / ((P' + 1) * (P + 1)) := by
    show (P' - 1) / (P' + 1) - (P - 1) / (P + 1) = _
    rw [div_sub_div _ _ hP0' hP0]
    ring
  rw [e, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, norm_sub_rev P' P]
  calc 2 * ‖P - P'‖ / (‖P' + 1‖ * ‖P + 1‖)
      ≤ 2 * (4 * R * (4 * R * ‖H' - H‖ / ‖H'‖) / m) / (2 / (R + 1) * (2 / (R + 1))) := by
        gcongr
        refine hP.trans ?_
        gcongr
        exact norm_annulusFold_sub_le (le_trans (by norm_num) hR) hH hH'
    _ = 8 * R ^ 2 * (R + 1) ^ 2 * (‖H' - H‖ / (‖H'‖ * m)) := by
        field_simp
        ring

/-- The fold is continuous off `0` and `1`. -/
theorem continuousOn_halfPlaneFold {R : ℝ} (hR : 4 ≤ R) :
    ContinuousOn (halfPlaneFold R) {H | H ≠ 0 ∧ H ≠ 1} := by
  have hR0 : 0 < R := zero_lt_four.trans_le hR
  have hA : ContinuousOn (annulusFold R) {H | H ≠ 0 ∧ H ≠ 1} :=
    (continuous_radialProjection hR0).comp_continuousOn
      (((continuous_radialProjection hR0).comp_continuousOn
        (continuousOn_inv₀.mono fun H hH => hH.1)).inv₀ fun H hH =>
          mul_ne_zero (ofReal_ne_zero.2 (div_pos hR0 (hR0.trans_le (le_max_left _ _))).ne')
            (inv_ne_zero hH.1))
  have hP := (continuous_radialProjection hR0).comp_continuousOn
    (((continuousOn_const (c := (1 : ℂ))).add hA).div ((continuousOn_const (c := (1 : ℂ))).sub hA)
      fun H hH =>
      sub_ne_zero.2 (annulusFold_ne hR hH.1 hH.2).symm)
  refine (hP.sub continuousOn_const).div (hP.add continuousOn_const) fun H hH => ?_
  obtain ⟨-, ha, ha', -, -, -⟩ := annulusFold_spec (R := R) (le_trans (by norm_num) hR) hH.1
  exact norm_pos_iff.1 ((by positivity : (0 : ℝ) < 2 / (R + 1)).trans_le
    (projection_bounds hR ha ha' (annulusFold_ne hR hH.1 hH.2)).1)

/-- The folded points fill a compact part of the closed half plane off `0` and `1`. -/
theorem halfPlaneFold_bounds {R : ℝ} (hR : 4 ≤ R) {H : ℂ} (hH : H ≠ 0) (h1 : H ≠ 1)
    (him : 0 ≤ H.im) :
    0 ≤ (halfPlaneFold R H).im ∧ ‖halfPlaneFold R H‖ ≤ (R + 1) ^ 2 ∧
      2 / (R * (R + 1) ^ 2) ≤ ‖halfPlaneFold R H‖ ∧
      2 / (R + 1) ≤ ‖halfPlaneFold R H - 1‖ := by
  have hR0 : 0 < R := zero_lt_four.trans_le hR
  set A := annulusFold R H with hAdef
  obtain ⟨⟨c, hc, hcA⟩, hA, hA', -, -, -⟩ := annulusFold_spec (R := R) (le_trans (by norm_num) hR)
      hH
  have hne := annulusFold_ne hR hH h1
  obtain ⟨hb, hb', hn⟩ := projection_bounds hR hA hA' hne
  set P := radialProjection R ((1 + A) / (1 - A))
  have hR1 : 0 < 2 / (R + 1) := by positivity
  have hP0 : P + 1 ≠ 0 := norm_pos_iff.1 (hR1.trans_le hb)
  have hup : ‖P + 1‖ ≤ R + 1 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have hPim : 0 ≤ P.im := by
    have hAim : 0 ≤ A.im := by rw [hAdef, hcA, im_ofReal_mul]; exact mul_nonneg hc.le him
    have hG : ((1 + A) / (1 - A)).im = 2 * A.im / normSq (1 - A) := by
      rw [div_im]; simp only [add_re, add_im, sub_re, sub_im, one_re, one_im]; ring
    show 0 ≤ (radialProjection R ((1 + A) / (1 - A))).im
    rw [radialProjection, im_ofReal_mul, hG]
    exact mul_nonneg (div_nonneg hR0.le (hR0.le.trans (le_max_left _ _)))
      (div_nonneg (by linarith) (normSq_nonneg _))
  show 0 ≤ ((P - 1) / (P + 1)).im ∧ ‖(P - 1) / (P + 1)‖ ≤ _ ∧ _ ≤ ‖(P - 1) / (P + 1)‖ ∧
    _ ≤ ‖(P - 1) / (P + 1) - 1‖
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show ((P - 1) / (P + 1)).im = 2 * P.im / normSq (P + 1) by
      rw [div_im]; simp only [add_re, add_im, sub_re, sub_im, one_re, one_im]; ring]
    exact div_nonneg (mul_nonneg zero_le_two hPim) (normSq_nonneg _)
  · rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hP0)]
    calc ‖P - 1‖ ≤ R + 1 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
      _ ≤ (R + 1) ^ 2 * (2 / (R + 1)) := by field_simp; linarith
      _ ≤ (R + 1) ^ 2 * ‖P + 1‖ := by gcongr
  · rw [norm_div]
    calc 2 / (R * (R + 1) ^ 2) = 2 / (R * (R + 1)) / (R + 1) := by field_simp
      _ ≤ ‖P - 1‖ / ‖P + 1‖ := div_le_div₀ (norm_nonneg _) hb' (norm_pos_iff.2 hP0) hup
  · rw [show (P - 1) / (P + 1) - 1 = -2 / (P + 1) by rw [div_sub_one hP0]; ring, norm_div,
      norm_neg, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_left zero_le_two (norm_pos_iff.2 hP0) hup

/-! ### The parameters -/

/-- The point of the disc at a parameter. -/
def planeParameterPoint (c : ℝ × ℝ) : ℂ :=
  -I * ((c.1 : ℂ) + ((c.2 ^ 2 : ℝ) : ℂ) * I - I) / ((c.1 : ℂ) + ((c.2 ^ 2 : ℝ) : ℂ) * I + I)

/-- The parameters of the points of the triangle without its vertices. -/
def planeParameterSet : Set (ℝ × ℝ) :=
  {c | (c.1 : ℂ) + ((c.2 ^ 2 : ℝ) : ℂ) * I ≠ 0 ∧ (c.1 : ℂ) + ((c.2 ^ 2 : ℝ) : ℂ) * I ≠ 1}

/-- The parameters are an open set. -/
theorem isOpen_planeParameterSet : IsOpen planeParameterSet :=
  have hc : Continuous fun c : ℝ × ℝ => (c.1 : ℂ) + ((c.2 ^ 2 : ℝ) : ℂ) * I := by fun_prop
  (isOpen_ne_fun hc continuous_const).inter (isOpen_ne_fun hc continuous_const)

/-- The parametrisation is smooth. -/
theorem contDiff_planeParameterPoint : ContDiff ℝ ∞ planeParameterPoint := by
  have hw : ContDiff ℝ ∞ fun c : ℝ × ℝ => (c.1 : ℂ) + ((c.2 ^ 2 : ℝ) : ℂ) * I :=
    (ofRealCLM.contDiff.comp contDiff_fst).add
      ((ofRealCLM.contDiff.comp (contDiff_snd.pow 2)).mul contDiff_const)
  unfold planeParameterPoint
  simp only [div_eq_mul_inv _ (_ + I)]
  refine (contDiff_const.mul (hw.sub contDiff_const)).mul
    ((hw.add contDiff_const).inv fun c h => ?_)
  have := congrArg Complex.im h
  simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero,
    zero_add, zero_im] at this
  exact (sq_nonneg c.2).not_gt ((lt_add_of_pos_right _ zero_lt_one).trans_eq this)

/-- A point of the closed half plane has its point of the disc. -/
theorem planePoint_spec {w : ℂ} (hw : 0 ≤ w.im) :
    -I * (w - I) / (w + I) ≠ -I ∧ ‖-I * (w - I) / (w + I)‖ ≤ 1 ∧
      halfPlanePoint (-I * (w - I) / (w + I)) = w := by
  have hne : w + I ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp only [add_im, I_im, zero_im] at this
    linarith
  have h2 : 1 - I * (-I * (w - I) / (w + I)) = 2 * I / (w + I) := by
    rw [eq_div_iff hne, sub_mul, mul_assoc I, div_mul_cancel₀ _ hne]
    linear_combination (w - I) * I_mul_I
  have h1 : 1 + I * (-I * (w - I) / (w + I)) = 2 * w / (w + I) := by
    rw [eq_div_iff hne, add_mul, mul_assoc I, div_mul_cancel₀ _ hne]
    linear_combination (-(w - I)) * I_mul_I
  refine ⟨fun h => ?_, ?_, ?_⟩
  · rw [h, mul_neg, I_mul_I, sub_neg_eq_add, eq_div_iff hne] at h2
    have := congrArg Complex.im h2
    simp only [add_re, one_re, mul_im, add_im, one_im, I_im, I_re] at this
    norm_num at this
  · rw [norm_div, norm_mul, norm_neg, norm_I, one_mul, div_le_one (norm_pos_iff.2 hne)]
    simp only [Complex.norm_def, normSq_apply, sub_re, sub_im, add_re, add_im, I_re, I_im,
      sub_zero, add_zero]
    exact Real.sqrt_le_sqrt (by nlinarith)
  · rw [halfPlanePoint, h1, h2, mul_div_assoc', div_div_div_cancel_right₀ hne,
      div_eq_iff (by simp)]
    ring

/-- The parameters give points of the triangle without its vertices. -/
theorem planeParameterPoint_mem {c : ℝ × ℝ} (hc : c ∈ planeParameterSet) :
    planeParameterPoint c ∈ puncturedTriangle := by
  obtain ⟨h1, h2, h3⟩ := planePoint_spec (w := (c.1 : ℂ) + ((c.2 ^ 2 : ℝ) : ℂ) * I)
    (by simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_one, mul_zero, zero_add,
      add_zero]; positivity)
  refine ⟨mem_closedBall_zero_iff.2 h2, ?_⟩
  rintro (h | h | h)
  · exact h1 h
  · refine hc.2 (h3.symm.trans ?_)
    show halfPlanePoint (planeParameterPoint c) = 1
    rw [h, halfPlanePoint, div_eq_iff (one_sub_I_mul_ne_zero fun e => by
      simpa using congrArg Complex.im e)]
    linear_combination -I_mul_I
  · refine hc.1 (h3.symm.trans ?_)
    show halfPlanePoint (planeParameterPoint c) = 0
    rw [h, halfPlanePoint]
    simp

/-- The folded parameter of a point. -/
def foldedParameter (R : ℝ) (z : ℂ) : ℝ × ℝ :=
  ((halfPlaneFold R (halfPlanePoint z)).re, Real.sqrt (halfPlaneFold R (halfPlanePoint z)).im)

/-- The point of the half plane of a point of the triangle avoids `0` and `1`. -/
theorem halfPlanePoint_ne_of_mem {z : ℂ} (hz : z ∈ puncturedTriangle) :
    0 ≤ (halfPlanePoint z).im ∧ halfPlanePoint z ≠ 0 ∧ halfPlanePoint z ≠ 1 ∧ z ≠ -I := by
  have hv := hz.2
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hv
  refine ⟨im_halfPlanePoint_nonneg (mem_closedBall_zero_iff.1 hz.1),
    StripDisc.halfPlanePoint_ne_zero hv.2.2 hv.1, fun e => hv.2.1 ?_, hv.1⟩
  refine eq_of_halfPlanePoint_eq hv.1 (fun e' => by simpa using congrArg Complex.im e') ?_
  rw [e, halfPlanePoint, eq_div_iff (one_sub_I_mul_ne_zero fun e' => by
    simpa using congrArg Complex.im e')]
  linear_combination I_mul_I

/-- The point at a folded parameter is that of the folded half plane point. -/
theorem halfPlanePoint_foldedParameter {R : ℝ} (hR : 4 ≤ R) {z : ℂ} (hz : z ∈ puncturedTriangle) :
    foldedParameter R z ∈ planeParameterSet ∧
      planeParameterPoint (foldedParameter R z) ≠ -I ∧
      halfPlanePoint (planeParameterPoint (foldedParameter R z)) =
        halfPlaneFold R (halfPlanePoint z) := by
  obtain ⟨him, h0, h1, -⟩ := halfPlanePoint_ne_of_mem hz
  obtain ⟨hi, -, hlow, hone⟩ := halfPlaneFold_bounds hR h0 h1 him
  set w := halfPlaneFold R (halfPlanePoint z)
  have e : ((foldedParameter R z).1 : ℂ) + (((foldedParameter R z).2 ^ 2 : ℝ) : ℂ) * I = w := by
    simp only [foldedParameter]
    rw [Real.sq_sqrt hi]
    exact re_add_im w
  obtain ⟨g1, -, g2⟩ := planePoint_spec hi
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [e]; exact norm_pos_iff.1 ((by positivity : (0 : ℝ) < _).trans_le hlow)
  · rw [e]
    exact sub_ne_zero.1 (norm_pos_iff.1 ((by positivity : (0 : ℝ) < _).trans_le hone))
  · rw [planeParameterPoint, e]; exact g1
  · rw [planeParameterPoint, e]; exact g2

/-- **The folded parameters.**  A family that is paths on the three ends takes at every point its
value at the folded one; the parameters form a compact set, depend continuously on the point, and
move uniformly little along `H ↦ H + t (H - 1)` for `t` small against `1` and `‖H‖`. -/
theorem exists_foldedParameter (T : ℝ) :
    ∃ (θ : ℂ → ℝ × ℝ) (S : Set (ℝ × ℝ)), IsCompact S ∧ S ⊆ planeParameterSet ∧
      MapsTo θ puncturedTriangle S ∧ ContinuousOn θ puncturedTriangle ∧
      (∀ (α : Type*) (F : ℂ → α) (Pab Pbc Pac : ℝ → α),
        (∀ z ∈ puncturedTriangle, z ∈ incomingEnd T → F z = Pab (stripCoordinate z)) →
        (∀ z ∈ puncturedTriangle, I * z ∈ incomingEnd T → F z = Pbc (stripCoordinate (I * z))) →
        (∀ z ∈ puncturedTriangle, z ∈ outgoingEnd T → F z = Pac (stripCoordinate z)) →
        ∀ z ∈ puncturedTriangle, F z = F (planeParameterPoint (θ z))) ∧
      ∀ η > 0, ∃ ε > 0, ∀ z ∈ puncturedTriangle, ∀ z' ∈ puncturedTriangle, ∀ t : ℝ,
        halfPlanePoint z' = halfPlanePoint z + (t : ℂ) * (halfPlanePoint z - 1) → 0 ≤ t →
        t ≤ ε → t ≤ ε * ‖halfPlanePoint z‖ → ‖θ z' - θ z‖ ≤ η := by
  set R : ℝ := 4 + 2 * Real.exp (π * |T|) with hRdef
  have hexp : 0 < Real.exp (π * |T|) := Real.exp_pos _
  have hR : 4 ≤ R := le_add_of_nonneg_right (mul_nonneg zero_le_two hexp.le)
  have hRT : Real.exp (π * T) < R ∧ 1 / R < Real.exp (-(π * T)) := by
    have h1 : Real.exp (π * T) ≤ Real.exp (π * |T|) := Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (le_abs_self T) Real.pi_pos.le)
    refine ⟨by linarith, ?_⟩
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (Real.exp_pos _) (by linarith)
  set r₀ := 2 / (R * (R + 1) ^ 2)
  set r₁ := 2 / (R + 1)
  set S := {c : ℝ × ℝ | r₀ ≤ ‖(c.1 : ℂ) + ((c.2 ^ 2 : ℝ) : ℂ) * I‖ ∧
    ‖(c.1 : ℂ) + ((c.2 ^ 2 : ℝ) : ℂ) * I‖ ≤ (R + 1) ^ 2 ∧
    r₁ ≤ ‖(c.1 : ℂ) + ((c.2 ^ 2 : ℝ) : ℂ) * I - 1‖}
  have hSc : IsCompact S := by
    have hw : Continuous fun c : ℝ × ℝ => (c.1 : ℂ) + ((c.2 ^ 2 : ℝ) : ℂ) * I := by fun_prop
    refine Metric.isCompact_of_isClosed_isBounded ((isClosed_le continuous_const hw.norm).inter
      ((isClosed_le hw.norm continuous_const).inter
        (isClosed_le continuous_const (hw.sub continuous_const).norm)))
      (isBounded_iff_forall_norm_le.2 ⟨(R + 1) ^ 2, fun c hc => ?_⟩)
    have h1 := (abs_re_le_norm _).trans hc.2.1
    have h2 := (abs_im_le_norm _).trans hc.2.1
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero] at h1
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, mul_zero, I_im, mul_one, zero_add,
      add_zero, abs_pow, sq_abs] at h2
    refine norm_prod_le_iff.2 ⟨h1, abs_le_of_sq_le_sq ?_ (by positivity)⟩
    nlinarith [one_le_pow₀ (a := R + 1) (by linarith) (n := 2)]
  refine ⟨foldedParameter R, S, hSc, fun c hc => ⟨?_, ?_⟩, fun z hz => ?_, ?_, ?_, ?_⟩
  · exact norm_pos_iff.1 ((by positivity : 0 < r₀).trans_le hc.1)
  · exact sub_ne_zero.1 (norm_pos_iff.1 ((by positivity : 0 < r₁).trans_le hc.2.2))
  · obtain ⟨him, h0, h1, -⟩ := halfPlanePoint_ne_of_mem hz
    obtain ⟨hi, hup, hlow, hone⟩ := halfPlaneFold_bounds hR h0 h1 him
    have e : ((foldedParameter R z).1 : ℂ) + (((foldedParameter R z).2 ^ 2 : ℝ) : ℂ) * I =
        halfPlaneFold R (halfPlanePoint z) := by
      simp only [foldedParameter]
      rw [Real.sq_sqrt hi]
      exact re_add_im _
    show r₀ ≤ _ ∧ _ ∧ _
    rw [e]
    exact ⟨hlow, hup, hone⟩
  · have hH : ContinuousOn halfPlanePoint puncturedTriangle :=
      (continuous_const.mul (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
        |>.div (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
          fun z hz => one_sub_I_mul_ne_zero (halfPlanePoint_ne_of_mem hz).2.2.2
    have hfold := (continuousOn_halfPlaneFold hR).comp hH fun z hz =>
      ⟨(halfPlanePoint_ne_of_mem hz).2.1, (halfPlanePoint_ne_of_mem hz).2.2.1⟩
    exact (continuous_re.comp_continuousOn hfold).prodMk
      (Real.continuous_sqrt.comp_continuousOn (continuous_im.comp_continuousOn hfold))
  · intro α F Pab Pbc Pac hab hbc hac z hz
    obtain ⟨him, h0, h1, hzI⟩ := halfPlanePoint_ne_of_mem hz
    obtain ⟨hmem, hqI, hq⟩ := halfPlanePoint_foldedParameter hR hz
    set q := planeParameterPoint (foldedParameter R z)
    have hqt : q ∈ puncturedTriangle := planeParameterPoint_mem hmem
    set H := halfPlanePoint z
    set A := annulusFold R H with hA
    obtain ⟨⟨c, hc, hcA⟩, -, -, hid, hbig, hsmall⟩ := annulusFold_spec (R := R)
        (le_add_of_le_of_nonneg (by norm_num) (mul_nonneg zero_le_two hexp.le)) h0
    have hfix : ‖(1 + A) / (1 - A)‖ ≤ R → halfPlaneFold R H = A := fun h => by
      rw [halfPlaneFold, ← hA, radialProjection_of_le
          (add_pos zero_lt_four (mul_pos zero_lt_two hexp)) h]
      have h1A : (1 : ℂ) - A ≠ 0 := sub_ne_zero.2 (annulusFold_ne hR h0 h1).symm
      rw [div_sub_one h1A, div_add_one h1A, div_div_div_cancel_right₀ h1A]
      ring
    have hrim : (R ≤ ‖H‖ ∨ ‖H‖ ≤ 1 / R) → ‖(1 + A) / (1 - A)‖ ≤ R := fun hor => by
      have hA12 : ‖A‖ ≤ 1 / 4 ∨ 4 ≤ ‖A‖ := hor.elim (fun h => Or.inr (by rw [hA, hbig h]; exact hR))
        fun h => Or.inl (by rw [hA, hsmall h]; exact one_div_le_one_div_of_le four_pos hR)
      rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 (annulusFold_ne hR h0 h1).symm))]
      have h₁ := norm_add_le (1 : ℂ) A
      rw [norm_one] at h₁
      rcases hA12 with h | h
      · have h₂ := norm_sub_norm_le (1 : ℂ) A
        rw [norm_one] at h₂
        nlinarith
      · have h₂ := norm_sub_norm_le A 1
        rw [norm_one, norm_sub_rev] at h₂
        nlinarith
    have hsc : ∀ {u v : ℂ} {k : ℝ}, 0 < k → halfPlanePoint v = (k : ℂ) * halfPlanePoint u →
        stripCoordinate v = stripCoordinate u := fun {u v k} hk h => by
      rw [← vertexCoordinate_zero u]
      exact vertexCoordinate_eq_of_halfPlanePoint hk (by simpa using h)
    rcases le_total R ‖H‖ with hbigH | hRH
    · have e := hfix (hrim (Or.inl hbigH))
      have hqA : halfPlanePoint q = A := hq.trans e
      rw [hab z hz ((mem_incomingEnd_iff_halfPlanePoint hzI).2 (hRT.1.trans_le hbigH)),
        hab q hqt ((mem_incomingEnd_iff_halfPlanePoint hqI).2 (by
          rw [hqA, hA, hbig hbigH]; exact hRT.1)),
        hsc hc (hqA.trans hcA)]
    rcases le_total ‖H‖ (1 / R) with hsmallH | hHR
    · have e := hfix (hrim (Or.inr hsmallH))
      have hqA : halfPlanePoint q = A := hq.trans e
      rw [hac z hz ((mem_outgoingEnd_iff_halfPlanePoint hzI).2 (hsmallH.trans_lt hRT.2)),
        hac q hqt ((mem_outgoingEnd_iff_halfPlanePoint hqI).2 (by
          rw [hqA, hA, hsmall hsmallH]; exact hRT.2)),
        hsc hc (hqA.trans hcA)]
    have eA : A = H := hid hHR hRH
    rcases le_or_gt ‖(1 + H) / (1 - H)‖ R with hG | hG
    · have e := hfix (by rw [eA]; exact hG)
      congr 1
      exact eq_of_halfPlanePoint_eq hzI hqI (by rw [hq, e, eA])
    -- near the vertex `-1`
    have hR0 : 0 < R := add_pos zero_lt_four (mul_pos zero_lt_two hexp)
    set P := radialProjection R ((1 + H) / (1 - H)) with hP
    have hPn : ‖P‖ = R := by
      rw [hP, norm_radialProjection hR0, max_eq_right hG.le, mul_div_assoc,
        div_self (hR0.trans hG).ne', mul_one]
    have hqP : halfPlanePoint q = (P - 1) / (P + 1) := by rw [hq, halfPlaneFold, ← hA, eA]
    have hP1 : P + 1 ≠ 0 := fun h => by
      rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_one] at hPn
      linarith
    have hv := hz.2
    have hvq := hqt.2
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hv hvq
    obtain ⟨i1, i2⟩ := halfPlanePoint_I_mul hzI hv.2.1
    obtain ⟨j1, j2⟩ := halfPlanePoint_I_mul hqI hvq.2.1
    have e : (1 + (P - 1) / (P + 1)) / (1 - (P - 1) / (P + 1)) = P := by
      rw [one_add_div hP1, one_sub_div hP1, div_div_div_cancel_right₀ hP1]
      ring
    rw [hqP, e] at j2
    rw [hbc z hz ((mem_incomingEnd_iff_halfPlanePoint i1).2 (by rw [i2]; exact hRT.1.trans hG)),
      hbc q hqt ((mem_incomingEnd_iff_halfPlanePoint j1).2 (by rw [j2, hPn]; exact hRT.1))]
    congr 1
    exact (hsc (div_pos hR0 (hR0.trans_le (le_max_left R _))) (by rw [j2, hP, i2]; rfl)).symm
  · intro η hη
    set C := 8 * R ^ 2 * (R + 1) ^ 2 * 16 with hC
    have hC0 : 0 < C := by positivity
    obtain ⟨ν, hν, hν1, hν2⟩ : ∃ ν > 0, ν ≤ η / 2 ∧ Real.sqrt ν ≤ η / 2 :=
      ⟨min (η / 2) ((η / 2) ^ 2), lt_min (half_pos hη) (by positivity), min_le_left _ _,
        (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq (Real.sqrt_sq (half_pos hη).le)⟩
    refine ⟨min (1 / 2) (ν / C), lt_min (by norm_num) (div_pos hν hC0), ?_⟩
    intro z hz z' hz' t e ht ht1 ht2
    set ε := min (1 / 2 : ℝ) (ν / C)
    have hε2 : ε ≤ 1 / 2 := min_le_left _ _
    obtain ⟨him, h0, h1, -⟩ := halfPlanePoint_ne_of_mem hz
    obtain ⟨him', h0', h1', -⟩ := halfPlanePoint_ne_of_mem hz'
    set H := halfPlanePoint z
    set H' := halfPlanePoint z'
    have hpos : 0 < ‖H‖ := norm_pos_iff.2 h0
    have hΔ : ‖H' - H‖ = t * ‖1 - H‖ := by
      rw [e, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg ht, norm_sub_rev]
    have hH' : ‖H‖ / 2 ≤ ‖H'‖ := by
      have h := norm_sub_norm_le ((1 + t : ℝ) * H) (t : ℂ)
      rw [show ((1 + t : ℝ) : ℂ) * H - (t : ℂ) = H' by rw [e]; push_cast; ring, norm_mul,
        norm_real, norm_real, Real.norm_of_nonneg (add_nonneg zero_le_one ht), Real.norm_of_nonneg
            ht] at h
      nlinarith
    have hm : min ‖1 - H‖ (1 / 2) ≤ min ‖1 - H'‖ (1 / 2) := by
      refine min_le_min ?_ le_rfl
      rw [show 1 - H' = ((1 + t : ℝ) : ℂ) * (1 - H) by rw [e]; push_cast; ring, norm_mul,
        norm_real, Real.norm_of_nonneg (add_nonneg zero_le_one ht)]
      exact le_mul_of_one_le_left (norm_nonneg (1 - H)) (le_add_of_nonneg_right ht)
    have hm0 : 0 < min ‖1 - H‖ (1 / 2) :=
      lt_min (norm_pos_iff.2 (sub_ne_zero.2 h1.symm)) (by norm_num)
    have hkey : ‖H' - H‖ / (‖H'‖ * min ‖1 - H'‖ (1 / 2)) ≤ 16 * ε := by
      refine (div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos (half_pos hpos) hm0)
        (mul_le_mul hH' hm hm0.le (norm_nonneg _))).trans ?_
      rw [hΔ, div_le_iff₀ (mul_pos (half_pos hpos) hm0)]
      have hup : ‖1 - H‖ ≤ 1 + ‖H‖ := (norm_sub_le _ _).trans_eq (by rw [norm_one])
      rcases min_cases ‖1 - H‖ (1 / 2 : ℝ) with ⟨hc, -⟩ | ⟨hc, -⟩ <;> rw [hc]
      · nlinarith [norm_nonneg (1 - H), mul_le_mul_of_nonneg_right ht2 (norm_nonneg (1 - H))]
      · nlinarith [mul_le_mul_of_nonneg_left hup ht, mul_le_mul_of_nonneg_right ht1 hpos.le]
    have hd : ‖halfPlaneFold R H' - halfPlaneFold R H‖ ≤ ν := by
      refine (norm_halfPlaneFold_sub_le hR h0 h1 h0' h1').trans ?_
      refine (mul_le_mul_of_nonneg_left hkey (by positivity)).trans ?_
      calc 8 * R ^ 2 * (R + 1) ^ 2 * (16 * ε) = C * ε := by ring
        _ ≤ C * (ν / C) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC0.le
        _ = ν := mul_div_cancel₀ _ hC0.ne'
    set w' := halfPlaneFold R H'
    set w := halfPlaneFold R H
    have hre : |w'.re - w.re| ≤ ν := by
      rw [← sub_re]; exact (abs_re_le_norm _).trans hd
    have hi : |w'.im - w.im| ≤ ν := by
      rw [← sub_im]; exact (abs_im_le_norm _).trans hd
    have hi' := (halfPlaneFold_bounds hR h0' h1' him').1
    have hi0 := (halfPlaneFold_bounds hR h0 h1 him).1
    have hs : ∀ a b : ℝ, 0 ≤ b → a - b ≤ ν → Real.sqrt a - Real.sqrt b ≤ Real.sqrt ν := by
      intro a b hb hab
      have : Real.sqrt a ≤ Real.sqrt b + Real.sqrt ν :=
        (Real.sqrt_le_sqrt (sub_le_iff_le_add'.1 hab : a ≤ b + ν)).trans
          ((Real.sqrt_le_left (by positivity)).2 (by
            rw [add_sq, Real.sq_sqrt hb, Real.sq_sqrt hν.le]
            nlinarith [Real.sqrt_nonneg b, Real.sqrt_nonneg ν]))
      exact sub_le_iff_le_add'.2 this
    refine norm_prod_le_iff.2 ⟨hre.trans (hν1.trans (by linarith)), ?_⟩
    refine le_trans (abs_le.2 ⟨?_, ?_⟩ : |Real.sqrt w'.im - Real.sqrt w.im| ≤ Real.sqrt ν)
      (hν2.trans (by linarith))
    · linarith [hs w.im w'.im hi' (by linarith [(abs_le.1 hi).1])]
    · exact hs w'.im w.im hi0 ((abs_le.1 hi).2)

end FloerAnalysis

end
