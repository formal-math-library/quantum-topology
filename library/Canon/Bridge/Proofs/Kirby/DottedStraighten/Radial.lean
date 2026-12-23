/-
A radial homeomorphism of the 4-ball that straightens pushed caps.
-/
import Canon.Bridge.Proofs.Kirby.DottedStraighten.Coordinates

/-!
# Sliding the slices of the ball radially

In the slice of the ball over `z`, the disc `‖w‖ < √(1 - ‖z‖²)`, the map `u ↦ k u / (1 + (k-1) u)`
of `u = ‖w‖ / √(1 - ‖z‖²)` moves the points radially.  For a suitable factor `k` depending on
`‖z‖` it carries a cap of radius `1/2`, joined radially to its circle `‖w‖ = 1/2` of the sphere,
onto a flat disc `‖w‖ = 1/2`, and it fixes the sphere.

## Main definitions and results

* `Kirby.Straightening.slideHomeomorph`: the homeomorphism of a positive continuous factor.
* `Kirby.Straightening.pushFactor`, `Kirby.Straightening.slide_push`
-/

noncomputable section

open Set Metric Filter Topology

namespace Kirby.Straightening

/-- The radius of the slice over a point with `‖z‖ = r`. -/
def sliceRadius (r : ℝ) : ℝ := √(1 - r ^ 2)

/-- The second coordinate of a point of the slide. -/
def slide (k : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  join (firstCoord p)
    ((if ‖p‖ < 1 then
      sliceRadius ‖firstCoord p‖ * k ‖firstCoord p‖ /
        (sliceRadius ‖firstCoord p‖ + (k ‖firstCoord p‖ - 1) * ‖secondCoord p‖)
    else 1) • secondCoord p)

/-- A slide keeps the first coordinate. -/
@[simp] theorem firstCoord_slide (k : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 4)) :
    firstCoord (slide k p) = firstCoord p := firstCoord_join _ _

/-- Outside the open ball nothing moves. -/
theorem slide_of_one_le (k : ℝ → ℝ) {p : EuclideanSpace ℝ (Fin 4)} (hp : 1 ≤ ‖p‖) :
    slide k p = p := by
  rw [slide, if_neg hp.not_gt, one_smul, join_coords]

/-- In the open ball the second coordinate is shorter than the radius of its slice. -/
theorem norm_secondCoord_lt_sliceRadius {p : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ < 1) :
    ‖secondCoord p‖ < sliceRadius ‖firstCoord p‖ := by
  refine Real.lt_sqrt_of_sq_lt ?_
  nlinarith [norm_sq_eq p, norm_nonneg p]

/-- The denominator of the slide is positive. -/
theorem slide_den_pos {k R q : ℝ} (hk : 0 < k) (hq : 0 ≤ q) (hqR : q < R) :
    0 < R + (k - 1) * q := by nlinarith [mul_nonneg hk.le hq]

variable {k : ℝ → ℝ}

/-- The length of the second coordinate of the slide in the open ball. -/
theorem norm_secondCoord_slide (hk : ∀ r, 0 < k r) {p : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ < 1) :
    ‖secondCoord (slide k p)‖ = sliceRadius ‖firstCoord p‖ * k ‖firstCoord p‖ * ‖secondCoord p‖ /
      (sliceRadius ‖firstCoord p‖ + (k ‖firstCoord p‖ - 1) * ‖secondCoord p‖) := by
  rw [slide, secondCoord_join, if_pos hp, norm_smul, Real.norm_of_nonneg, div_mul_eq_mul_div]
  exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hk _).le)
    (slide_den_pos (hk _) (norm_nonneg _) (norm_secondCoord_lt_sliceRadius hp)).le

/-- In the open ball the second coordinate of the slide stays in its slice. -/
theorem norm_secondCoord_slide_lt (hk : ∀ r, 0 < k r) {p : EuclideanSpace ℝ (Fin 4)}
    (hp : ‖p‖ < 1) : ‖secondCoord (slide k p)‖ < sliceRadius ‖firstCoord p‖ := by
  have hq := norm_secondCoord_lt_sliceRadius hp
  have hR : 0 < sliceRadius ‖firstCoord p‖ := (norm_nonneg _).trans_lt hq
  rw [norm_secondCoord_slide hk hp, div_lt_iff₀ (slide_den_pos (hk _) (norm_nonneg _) hq)]
  nlinarith [mul_lt_mul_of_pos_left hq hR, hk ‖firstCoord p‖]

/-- The slide keeps the open ball. -/
theorem norm_slide_lt_one (hk : ∀ r, 0 < k r) {p : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ < 1) :
    ‖slide k p‖ < 1 := by
  have h := norm_secondCoord_slide_lt hk hp
  have hz : ‖firstCoord p‖ ^ 2 ≤ 1 := by
    nlinarith [norm_sq_eq p, norm_nonneg p, sq_nonneg ‖secondCoord p‖]
  rw [sliceRadius, Real.lt_sqrt (norm_nonneg _)] at h
  have hn := norm_sq_eq (slide k p)
  rw [firstCoord_slide] at hn
  nlinarith [norm_nonneg (slide k p)]

/-- The slide is continuous. -/
theorem continuous_slide (hc : Continuous k) (hk : ∀ r, 0 < k r) : Continuous (slide k) := by
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  set B : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun p => join (firstCoord p)
    ((sliceRadius ‖firstCoord p‖ * k ‖firstCoord p‖ /
      (sliceRadius ‖firstCoord p‖ + (k ‖firstCoord p‖ - 1) * ‖secondCoord p‖)) • secondCoord p)
    with hB
  have hBc : ∀ p, sliceRadius ‖firstCoord p‖ + (k ‖firstCoord p‖ - 1) * ‖secondCoord p‖ ≠ 0 →
      ContinuousAt B p := fun p hp => by
    have hr : Continuous fun q => sliceRadius ‖firstCoord q‖ :=
      (continuous_const.sub (continuous_firstCoord.norm.pow 2)).sqrt
    have hkc : Continuous fun q => k ‖firstCoord q‖ := hc.comp continuous_firstCoord.norm
    exact continuous_join.continuousAt.comp (continuous_firstCoord.continuousAt.prodMk
      (((hr.mul hkc).continuousAt.div (hr.add ((hkc.sub continuous_const).mul
        continuous_secondCoord'.norm)).continuousAt hp).smul
          continuous_secondCoord'.continuousAt))
  rcases lt_trichotomy ‖p₀‖ 1 with h | h | h
  · refine (hBc p₀ (slide_den_pos (hk _) (norm_nonneg _)
      (norm_secondCoord_lt_sliceRadius h)).ne').congr ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with p hp
    simp [hB, slide, hp]
  · have hz : ‖firstCoord p₀‖ ^ 2 ≤ 1 := by
      nlinarith [norm_sq_eq p₀, sq_nonneg ‖secondCoord p₀‖]
    have hR : sliceRadius ‖firstCoord p₀‖ = ‖secondCoord p₀‖ := by
      rw [sliceRadius, Real.sqrt_eq_iff_eq_sq (by linarith) (norm_nonneg _)]
      nlinarith [norm_sq_eq p₀]
    have h₀ : slide k p₀ = p₀ := slide_of_one_le k h.ge
    rcases eq_or_ne ‖secondCoord p₀‖ 0 with hw | hw
    · -- the slices shrink to a point
      show Tendsto (slide k) (𝓝 p₀) (𝓝 (slide k p₀))
      refine squeeze_zero_norm' (f := fun p => slide k p - slide k p₀)
        (a := fun p => ‖p - p₀‖ + (sliceRadius ‖firstCoord p‖ + 2 * ‖secondCoord p‖)) ?_ ?_
        |> fun h => by simpa using h.add_const (slide k p₀)
      · refine Eventually.of_forall fun p => ?_
        rw [h₀]
        have hs : ‖slide k p - p‖ ≤ sliceRadius ‖firstCoord p‖ + 2 * ‖secondCoord p‖ := by
          have hsq : ‖slide k p - p‖ = ‖secondCoord (slide k p) - secondCoord p‖ := by
            have : slide k p - p = join 0 (secondCoord (slide k p) - secondCoord p) := by
              refine ext_coords ?_ ?_ <;>
                simp only [firstCoord_join, secondCoord_join] <;>
                apply Complex.ext <;> simp [firstCoord, secondCoord, slide, join]
            rw [this, ← Real.sqrt_sq (norm_nonneg (join _ _)), norm_sq_join]
            simp
          rw [hsq]
          refine (norm_sub_le _ _).trans ?_
          rcases lt_or_ge ‖p‖ 1 with hp | hp
          · linarith [(norm_secondCoord_slide_lt hk hp).le, norm_nonneg (secondCoord p)]
          · rw [slide_of_one_le k hp]
            linarith [show 0 ≤ sliceRadius ‖firstCoord p‖ from Real.sqrt_nonneg _]
        calc ‖slide k p - p₀‖ ≤ ‖slide k p - p‖ + ‖p - p₀‖ := norm_sub_le_norm_sub_add_norm_sub ..
          _ ≤ _ := by linarith
      · have ht : Continuous fun p : EuclideanSpace ℝ (Fin 4) =>
            ‖p - p₀‖ + (sliceRadius ‖firstCoord p‖ + 2 * ‖secondCoord p‖) := by
          have hr : Continuous fun q => sliceRadius ‖firstCoord q‖ :=
            (continuous_const.sub (continuous_firstCoord.norm.pow 2)).sqrt
          exact (continuous_id.sub continuous_const).norm.add
            (hr.add (continuous_const.mul continuous_secondCoord'.norm))
        simpa [hR, hw] using ht.tendsto p₀
    · have hden : sliceRadius ‖firstCoord p₀‖ +
          (k ‖firstCoord p₀‖ - 1) * ‖secondCoord p₀‖ ≠ 0 := by
        rw [hR, show ‖secondCoord p₀‖ + (k ‖firstCoord p₀‖ - 1) * ‖secondCoord p₀‖ =
          k ‖firstCoord p₀‖ * ‖secondCoord p₀‖ by ring]
        exact mul_ne_zero (hk _).ne' hw
      have hB₀ : B p₀ = p₀ := by
        simp only [hB]
        rw [hR, show ‖secondCoord p₀‖ + (k ‖firstCoord p₀‖ - 1) * ‖secondCoord p₀‖ =
          ‖secondCoord p₀‖ * k ‖firstCoord p₀‖ by ring, div_self (mul_ne_zero hw (hk _).ne'),
          one_smul, join_coords]
      have h1 : Tendsto B (𝓝 p₀) (𝓝 p₀) := by simpa only [hB₀] using (hBc p₀ hden).tendsto
      rw [ContinuousAt, h₀]
      refine (h1.if' (tendsto_id (α := EuclideanSpace ℝ (Fin 4)))
        (p := fun p : EuclideanSpace ℝ (Fin 4) => ‖p‖ < 1)).congr fun p => ?_
      rcases lt_or_ge ‖p‖ 1 with hp | hp
      · simp [hB, slide, hp]
      · simp [slide_of_one_le k hp, hp.not_gt]
  · exact continuousAt_id.congr (by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with p hp
      exact (slide_of_one_le k hp.le).symm)

/-- The slide of the inverse factor undoes the slide. -/
theorem slide_slide (hk : ∀ r, 0 < k r) (p : EuclideanSpace ℝ (Fin 4)) :
    slide (fun r => (k r)⁻¹) (slide k p) = p := by
  rcases lt_or_ge ‖p‖ 1 with hp | hp
  · refine ext_coords (by simp) ?_
    have hd := slide_den_pos (hk ‖firstCoord p‖) (norm_nonneg _)
      (norm_secondCoord_lt_sliceRadius hp)
    have hR := (norm_nonneg _).trans_lt (norm_secondCoord_lt_sliceRadius hp)
    have hk0 := hk ‖firstCoord p‖
    rw [slide, secondCoord_join, if_pos (norm_slide_lt_one hk hp), firstCoord_slide,
      norm_secondCoord_slide hk hp, slide, secondCoord_join, if_pos hp, smul_smul]
    have : sliceRadius ‖firstCoord p‖ * (k ‖firstCoord p‖)⁻¹ /
        (sliceRadius ‖firstCoord p‖ + ((k ‖firstCoord p‖)⁻¹ - 1) *
          (sliceRadius ‖firstCoord p‖ * k ‖firstCoord p‖ * ‖secondCoord p‖ /
            (sliceRadius ‖firstCoord p‖ + (k ‖firstCoord p‖ - 1) * ‖secondCoord p‖))) *
        (sliceRadius ‖firstCoord p‖ * k ‖firstCoord p‖ /
          (sliceRadius ‖firstCoord p‖ + (k ‖firstCoord p‖ - 1) * ‖secondCoord p‖)) = 1 := by
      set R := sliceRadius ‖firstCoord p‖
      set κ := k ‖firstCoord p‖
      set q := ‖secondCoord p‖
      have hA : R + (κ⁻¹ - 1) * (R * κ * q / (R + (κ - 1) * q)) =
          R * R / (R + (κ - 1) * q) := by
        rw [eq_div_iff hd.ne', add_mul, mul_assoc, div_mul_cancel₀ _ hd.ne']
        linear_combination q * R * (mul_inv_cancel₀ hk0.ne')
      rw [hA]
      field_simp
    rw [this, one_smul]
  · rw [slide_of_one_le k hp, slide_of_one_le _ hp]

/-- The homeomorphism of 4-space given by a positive continuous factor. -/
def slideHomeomorph (hc : Continuous k) (hk : ∀ r, 0 < k r) :
    EuclideanSpace ℝ (Fin 4) ≃ₜ EuclideanSpace ℝ (Fin 4) where
  toFun := slide k
  invFun := slide fun r => (k r)⁻¹
  left_inv := slide_slide hk
  right_inv p := by simpa using slide_slide (k := fun r => (k r)⁻¹) (fun r => inv_pos.2 (hk r)) p
  continuous_toFun := continuous_slide hc hk
  continuous_invFun := continuous_slide (hc.inv₀ fun r => (hk r).ne') fun r => inv_pos.2 (hk r)

/-- The homeomorphism of a slide is the slide. -/
@[simp] theorem slideHomeomorph_apply (hc : Continuous k) (hk : ∀ r, 0 < k r)
    (p : EuclideanSpace ℝ (Fin 4)) : slideHomeomorph hc hk p = slide k p := rfl

/-! ### The factor that straightens the caps -/

/-- The modulus of the second coordinate of the pushed cap over a point with `‖z‖ = r`. -/
def pushModulus (r : ℝ) : ℝ :=
  if r ≤ √3 / 4 then √(1 / 4 - r ^ 2) else r / √3

/-- The factor on the part over the cap. -/
def capFactor (r : ℝ) : ℝ :=
  (sliceRadius r - √(1 / 4 - r ^ 2)) / (2 * √(1 / 4 - r ^ 2) * (sliceRadius r - 1 / 2))

/-- The factor on the part over the radial annulus. -/
def annulusFactor (r : ℝ) : ℝ :=
  (sliceRadius r + 1 / 2) / (√3 / 2 * r * (sliceRadius r + r / √3))

/-- The factor that straightens a pushed cap. -/
def pushFactor (r : ℝ) : ℝ :=
  capFactor (min |r| (√3 / 4)) * annulusFactor (min (max |r| (√3 / 4)) (√3 / 2)) /
    annulusFactor (√3 / 4)

/-- The cap factor is positive and continuous over the cap. -/
theorem capFactor_aux {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ √3 / 4) :
    0 < √(1 / 4 - r ^ 2) ∧ √(1 / 4 - r ^ 2) < sliceRadius r ∧ 1 / 2 < sliceRadius r := by
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hr2 : r ^ 2 ≤ 3 / 16 := by nlinarith [Real.sqrt_nonneg 3]
  refine ⟨Real.sqrt_pos.2 (by linarith), Real.sqrt_lt_sqrt (by linarith) (by linarith),
    Real.lt_sqrt_of_sq_lt (by linarith)⟩

/-- The cap factor is positive. -/
theorem capFactor_pos {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ √3 / 4) : 0 < capFactor r := by
  obtain ⟨h1, h2, h3⟩ := capFactor_aux hr0 hr
  exact div_pos (by linarith) (by positivity)

/-- The annulus factor is positive. -/
theorem annulusFactor_pos {r : ℝ} (hr : 0 < r) : 0 < annulusFactor r := by
  have : 0 ≤ sliceRadius r := Real.sqrt_nonneg _
  unfold annulusFactor
  positivity

/-- The straightening factor is positive. -/
theorem pushFactor_pos (r : ℝ) : 0 < pushFactor r := by
  have h3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  exact div_pos (mul_pos (capFactor_pos (le_min (abs_nonneg r) (by positivity)) (min_le_right ..))
    (annulusFactor_pos (lt_min (lt_of_lt_of_le (by positivity) (le_max_right ..))
      (by positivity)))) (annulusFactor_pos (by positivity))

/-- The straightening factor is continuous. -/
theorem continuous_pushFactor : Continuous pushFactor := by
  have h3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have hR : Continuous sliceRadius := (continuous_const.sub (continuous_pow 2)).sqrt
  have hl : Continuous fun r : ℝ => √(1 / 4 - r ^ 2) :=
    (continuous_const.sub (continuous_pow 2)).sqrt
  have h1 : ContinuousOn capFactor (Icc 0 (√3 / 4)) := by
    refine ContinuousOn.div (hR.sub hl).continuousOn
      ((continuous_const.mul hl).mul (hR.sub continuous_const)).continuousOn fun r hr => ?_
    obtain ⟨a, b, c⟩ := capFactor_aux hr.1 hr.2
    exact (mul_pos (mul_pos two_pos a) (by linarith)).ne'
  have h2 : ContinuousOn annulusFactor (Ioi 0) := by
    refine ContinuousOn.div (hR.add continuous_const).continuousOn
      ((continuous_const.mul continuous_id).mul
        (hR.add (continuous_id.div_const _))).continuousOn fun r (hr : 0 < r) => ?_
    have : 0 ≤ sliceRadius r := Real.sqrt_nonneg _
    exact (mul_pos (mul_pos (by positivity) hr)
      (show 0 < sliceRadius r + r / √3 by positivity)).ne'
  exact ((h1.comp_continuous (continuous_abs.min continuous_const) fun r =>
    ⟨le_min (abs_nonneg r) (by positivity), min_le_right ..⟩).mul
    (h2.comp_continuous ((continuous_abs.max (continuous_const (y := √3 / 4))).min
      (continuous_const (y := √3 / 2))) fun r =>
      lt_min (lt_of_lt_of_le (show (0 : ℝ) < √3 / 4 by positivity) (le_max_right ..))
        (show (0 : ℝ) < √3 / 2 by positivity))).div_const _

/-- The two factors agree over the rim of the cap. -/
theorem capFactor_eq_annulusFactor : capFactor (√3 / 4) = annulusFactor (√3 / 4) := by
  have h3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have hq := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hl : √(1 / 4 - (√3 / 4) ^ 2) = 1 / 4 := by
    rw [show 1 / 4 - (√3 / 4) ^ 2 = (1 / 4 : ℝ) ^ 2 by ring_nf; rw [hq]; norm_num,
      Real.sqrt_sq (by norm_num)]
  obtain ⟨-, -, hR⟩ := capFactor_aux (r := √3 / 4) (by positivity) le_rfl
  have hRq : sliceRadius (√3 / 4) ^ 2 = 13 / 16 := by
    rw [sliceRadius, Real.sq_sqrt (by nlinarith)]
    nlinarith
  rw [capFactor, annulusFactor, hl, show √3 / 2 * (√3 / 4) = 3 / 8 by ring_nf; rw [hq]; norm_num,
    show √3 / 4 / √3 = 1 / 4 by field_simp]
  rw [div_eq_div_iff (mul_pos (mul_pos two_pos (by norm_num)) (by linarith)).ne'
    (mul_pos (by norm_num) (by linarith)).ne']
  linear_combination (-1 / 8 : ℝ) * hRq

/-- The factor carries the pushed cap to the modulus `1/2`. -/
theorem pushFactor_spec {r : ℝ} (hr0 : 0 ≤ r) (hr : r < √3 / 2) :
    0 < pushModulus r ∧ pushModulus r < sliceRadius r ∧
      sliceRadius r * pushFactor r * pushModulus r /
        (sliceRadius r + (pushFactor r - 1) * pushModulus r) = 1 / 2 := by
  have h3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have hq := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have key : ∀ {R l κ : ℝ}, 0 < l → l < R → 1 / 2 < R →
      κ * (2 * l * (R - 1 / 2)) = R - l → R * κ * l / (R + (κ - 1) * l) = 1 / 2 := by
    intro R l κ hl hlR hR hκ
    have hκ0 : 0 < κ := pos_of_mul_pos_left (hκ ▸ sub_pos.2 hlR) (by positivity)
    rw [div_eq_iff (slide_den_pos hκ0 hl.le hlR).ne']
    linarith
  have hR : 1 / 2 < sliceRadius r := Real.lt_sqrt_of_sq_lt (by nlinarith)
  rcases le_or_gt r (√3 / 4) with h | h
  · obtain ⟨a, b, -⟩ := capFactor_aux hr0 h
    have hm : pushModulus r = √(1 / 4 - r ^ 2) := if_pos h
    have hf : pushFactor r = capFactor r := by
      rw [pushFactor, abs_of_nonneg hr0, min_eq_left h, max_eq_right h,
        min_eq_left (by linarith), mul_div_assoc,
        div_self (annulusFactor_pos (by positivity)).ne', mul_one]
    rw [hm, hf]
    refine ⟨a, b, key a b hR ?_⟩
    rw [capFactor, div_mul_cancel₀]
    exact (mul_pos (mul_pos two_pos a) (by linarith)).ne'
  · have hm : pushModulus r = r / √3 := if_neg h.not_ge
    have hlt : r / √3 < 1 / 2 := by rw [div_lt_iff₀ h3]; linarith
    have hr' : 0 < r := lt_trans (by positivity) h
    have hf : pushFactor r = annulusFactor r := by
      rw [pushFactor, abs_of_nonneg hr0, min_eq_right h.le, max_eq_left h.le,
        min_eq_left hr.le, capFactor_eq_annulusFactor,
        mul_div_cancel_left₀ _ (annulusFactor_pos (by positivity)).ne']
    rw [hm, hf]
    refine ⟨by positivity, by linarith, key (by positivity) (by linarith) hR ?_⟩
    have hRq : sliceRadius r ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (by nlinarith)
    have hd : sliceRadius r + r / √3 ≠ 0 := by positivity
    rw [annulusFactor]
    field_simp
    nlinarith

/-- **Straightening a pushed cap.**  A point of the ball whose second coordinate is the modulus of
the pushed cap times a unit `e` goes to the point with second coordinate `e / 2`. -/
theorem slide_push {p : EuclideanSpace ℝ (Fin 4)} {e : ℂ} (he : ‖e‖ = 1)
    (hr : ‖firstCoord p‖ < √3 / 2)
    (hw : secondCoord p = pushModulus ‖firstCoord p‖ • e) :
    ‖p‖ < 1 ∧ slide pushFactor p = join (firstCoord p) ((1 / 2 : ℝ) • e) := by
  obtain ⟨h1, h2, h3⟩ := pushFactor_spec (norm_nonneg _) hr
  have hn : ‖secondCoord p‖ = pushModulus ‖firstCoord p‖ := by
    rw [hw, norm_smul, he, mul_one, Real.norm_of_nonneg h1.le]
  have hp : ‖p‖ < 1 := by
    have h := Real.lt_sqrt (h1.le) |>.1 h2
    nlinarith [norm_sq_eq p, norm_nonneg p]
  refine ⟨hp, ?_⟩
  rw [slide, if_pos hp, hn, hw, smul_smul, div_mul_eq_mul_div, h3]

end Kirby.Straightening

end
