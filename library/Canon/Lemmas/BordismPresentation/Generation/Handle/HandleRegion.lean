/-
The region of a handle in a Morse chart.
-/
import Canon.Lemmas.BordismPresentation.Generation.Handle.Chart
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The region `‖x‖² ≤ η`, `‖y‖² - ‖x‖² ≤ η`

This region of `U × V` is a product of two balls.  The standard flow leads out of it through the
level `η` only and into it through the contact set `‖x‖² = η`, which each curve off the axis
`x = 0` meets once, at the level `‖x‖² ‖y‖² / η - η`.

## Main definitions

* `BordismPresentation.Handle.region η`, `BordismPresentation.Handle.contact η`: the region and
  the part of its boundary where the flow enters.
* `BordismPresentation.Handle.regionParam η`: the product structure.
* `BordismPresentation.Handle.stretch η d`: the change of levels which carries `η` to `d` and
  fixes the levels up to `η / 2`.
-/

open Set

noncomputable section

namespace BordismPresentation.Handle

variable {U V : Type*} [NormedAddCommGroup U] [NormedAddCommGroup V]

/-- The region of a handle: `‖x‖² ≤ η` and `‖y‖² - ‖x‖² ≤ η`. -/
def region (η : ℝ) : Set (U × V) :=
  {z | ‖z.1‖ ^ 2 ≤ η ∧ quad z ≤ η}

/-- The part `‖x‖² = η` of the region, where the standard flow enters it. -/
def contact (η : ℝ) : Set (U × V) :=
  {z | ‖z.1‖ ^ 2 = η ∧ quad z ≤ η}

/-- The level at which the standard curve through a point meets the contact set. -/
def contactLevel (η : ℝ) (z : U × V) : ℝ :=
  (‖z.1‖ * ‖z.2‖) ^ 2 / η - η

/-- The change of levels which fixes those up to `η / 2` and carries `η` to `d`. -/
def stretch (η d q : ℝ) : ℝ :=
  max q (η / 2 + (q - η / 2) * ((d - η / 2) / (η / 2)))

section Stretch

variable {η d q r : ℝ}

/-- The change of levels is continuous. -/
theorem continuous_stretch (η d : ℝ) : Continuous (stretch η d) := by
  unfold stretch; fun_prop

/-- Levels do not decrease. -/
theorem le_stretch (η d q : ℝ) : q ≤ stretch η d q :=
  le_max_left _ _

/-- The low levels are fixed. -/
theorem stretch_of_le (hη : 0 < η) (hd : η ≤ d) (hq : q ≤ η / 2) : stretch η d q = q := by
  refine max_eq_left ?_
  have h1 : 1 ≤ (d - η / 2) / (η / 2) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  nlinarith

/-- The top level goes to `d`. -/
theorem stretch_self (hη : 0 < η) (hd : η ≤ d) : stretch η d η = d := by
  have e : η / 2 + (η - η / 2) * ((d - η / 2) / (η / 2)) = d := by
    field_simp
    ring
  rw [stretch, e]
  exact max_eq_right hd

/-- The change of levels is strictly increasing. -/
theorem strictMono_stretch (hη : 0 < η) (hd : η ≤ d) : StrictMono (stretch η d) := fun q r hqr => by
  have h1 : 0 < (d - η / 2) / (η / 2) := by
    have : 0 < d - η / 2 := by linarith
    positivity
  exact max_lt_max hqr (add_lt_add_right
    (mul_lt_mul_of_pos_right (sub_lt_sub_right hqr _) h1) _)

end Stretch

variable {η : ℝ} {z : U × V}

/-- The level of the form in the region is at least `-η`. -/
theorem neg_le_quad_of_mem_region (hz : z ∈ region η) : -η ≤ quad z := by
  have := hz.1
  unfold quad
  nlinarith [sq_nonneg ‖z.2‖]

/-- The region lies in the slab of width `2 η`. -/
theorem region_subset_slab (hη : 0 < η) : region η ⊆ (slab η (2 * η) : Set (U × V)) := by
  intro z hz
  refine ⟨abs_le.2 ⟨neg_le_quad_of_mem_region hz, hz.2⟩, ?_⟩
  have h2 : ‖z.2‖ ^ 2 ≤ 2 * η := by
    have := hz.2
    unfold quad at this
    linarith [hz.1]
  nlinarith [hz.1, norm_nonneg z.1, norm_nonneg z.2, sq_nonneg (‖z.1‖ - ‖z.2‖)]

/-- The region lies in the slab of height and width `2 η`. -/
theorem region_subset_wide (hη : 0 < η) : region η ⊆ (slab (2 * η) (2 * η) : Set (U × V)) :=
  fun _ hz => ⟨(region_subset_slab hη hz).1.trans (by linarith), (region_subset_slab hη hz).2⟩

/-- The contact set is part of the region. -/
theorem contact_subset_region : contact η ⊆ (region η : Set (U × V)) :=
  fun _ hz => ⟨hz.1.le, hz.2⟩

/-- A point of the contact set is off the axis `x = 0`. -/
theorem fst_ne_zero_of_mem_contact (hη : 0 < η) (hz : z ∈ contact η) : z.1 ≠ 0 := fun h => by
  have := hz.1
  rw [h, norm_zero] at this
  linarith

/-- On the contact set the contact level is the level of the form. -/
theorem contactLevel_of_mem_contact (hη : 0 < η) (hz : z ∈ contact η) :
    contactLevel η z = quad z := by
  rw [contactLevel, quad, mul_pow, hz.1]
  field_simp

/-- In the region a point lies at or above its contact level. -/
theorem contactLevel_le_quad (hη : 0 < η) (hz : z ∈ region η) : contactLevel η z ≤ quad z := by
  rw [contactLevel, quad, mul_pow, sub_le_iff_le_add, div_le_iff₀ hη]
  nlinarith [hz.1, sq_nonneg ‖z.2‖, sq_nonneg ‖z.1‖]

variable [NormedSpace ℝ U] [NormedSpace ℝ V]

/-- Along a live curve the contact level is constant. -/
theorem contactLevel_stdCurve {s : ℝ} (h : IsLive z s) :
    contactLevel η (stdCurve z s) = contactLevel η z := by
  rw [contactLevel, norm_mul_norm_stdCurve h, contactLevel]

/-- A live curve is outside `‖x‖² < η` below its contact level and inside above it. -/
theorem norm_sq_fst_stdCurve_le (hη : 0 < η) {s : ℝ} (h : IsLive z s)
    (hs : contactLevel η z ≤ quad z + s) : ‖(stdCurve z s).1‖ ^ 2 ≤ η := by
  rw [← quad_stdCurve h, ← contactLevel_stdCurve h, contactLevel, quad, mul_pow,
    sub_le_iff_le_add, div_le_iff₀ hη] at hs
  by_contra hcon
  nlinarith [not_le.1 hcon, sq_nonneg ‖(stdCurve z s).2‖, sq_nonneg ‖(stdCurve z s).1‖]

/-- A live curve is strictly inside `‖x‖² < η` above its contact level. -/
theorem norm_sq_fst_stdCurve_lt (hη : 0 < η) {s : ℝ} (h : IsLive z s)
    (hs : contactLevel η z < quad z + s) : ‖(stdCurve z s).1‖ ^ 2 < η := by
  rw [← quad_stdCurve h, ← contactLevel_stdCurve h, contactLevel, quad, mul_pow,
    sub_lt_iff_lt_add, div_lt_iff₀ hη] at hs
  by_contra hcon
  nlinarith [not_lt.1 hcon, sq_nonneg ‖(stdCurve z s).2‖, sq_nonneg ‖(stdCurve z s).1‖]

/-- A live curve from the region stays in it up to the level `η`. -/
theorem stdCurve_mem_region (hη : 0 < η) (hz : z ∈ region η) {s : ℝ} (hl : IsLive z s)
    (hs : 0 ≤ s) (hs' : quad z + s ≤ η) : stdCurve z s ∈ region η :=
  ⟨norm_sq_fst_stdCurve_le hη hl ((contactLevel_le_quad hη hz).trans (le_add_of_nonneg_right hs)),
    by rwa [quad_stdCurve hl]⟩

/-- The point where a curve from the region, off the axis `x = 0`, has entered it. -/
theorem exists_mem_contact (hη : 0 < η) (hz : z ∈ region η) (h1 : z.1 ≠ 0) :
    IsLive z (contactLevel η z - quad z) ∧
      stdCurve z (contactLevel η z - quad z) ∈ contact η := by
  have hle := contactLevel_le_quad hη hz
  have hl : IsLive z (contactLevel η z - quad z) := ⟨fun h => absurd h h1, fun h => by
    simp [contactLevel, h, hη]⟩
  refine ⟨hl, ?_, by rw [quad_stdCurve hl]; linarith [hz.2]⟩
  have e := (norm_sq_stdCurve hl).1
  rw [e, stdRoot, show quad z + (contactLevel η z - quad z) = contactLevel η z by ring,
    ← mul_pow, contactLevel]
  have hsq : ((‖z.1‖ * ‖z.2‖) ^ 2 / η - η) ^ 2 + 4 * (‖z.1‖ * ‖z.2‖) ^ 2 =
      ((‖z.1‖ * ‖z.2‖) ^ 2 / η + η) ^ 2 := by
    field_simp
    ring
  rw [hsq, Real.sqrt_sq (by positivity)]
  ring

/-- The product structure of the region, on the two closed unit balls. -/
def regionParam (η : ℝ) (q : U × V) : U × V :=
  (√η • q.1, √(η * ‖q.1‖ ^ 2 + η) • q.2)

/-- The product structure is continuous. -/
theorem continuous_regionParam (η : ℝ) : Continuous (regionParam η : U × V → U × V) := by
  unfold regionParam; fun_prop

/-- The squares of the lengths of the coordinates in the product structure. -/
theorem norm_sq_regionParam (hη : 0 < η) (q : U × V) :
    ‖(regionParam η q).1‖ ^ 2 = η * ‖q.1‖ ^ 2 ∧
      ‖(regionParam η q).2‖ ^ 2 = (η * ‖q.1‖ ^ 2 + η) * ‖q.2‖ ^ 2 := by
  constructor <;>
    simp only [regionParam, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  · rw [Real.sq_sqrt hη.le]
  · rw [Real.sq_sqrt (by positivity)]

/-- The two balls are carried into the region, and the product with the sphere into the contact
set. -/
theorem regionParam_mem (hη : 0 < η) {q : U × V} (h1 : ‖q.1‖ ≤ 1) (h2 : ‖q.2‖ ≤ 1) :
    regionParam η q ∈ region η ∧ (‖q.1‖ = 1 → regionParam η q ∈ contact η) := by
  obtain ⟨e1, e2⟩ := norm_sq_regionParam hη q
  have a1 : ‖q.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg q.1]
  have a2 : ‖q.2‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg q.2]
  have hq : quad (regionParam η q) ≤ η := by
    rw [quad, e1, e2]
    nlinarith [mul_le_mul_of_nonneg_left a2 (show (0 : ℝ) ≤ η * ‖q.1‖ ^ 2 + η by positivity)]
  exact ⟨⟨by rw [e1]; nlinarith, hq⟩, fun h => ⟨by rw [e1, h]; ring, hq⟩⟩

/-- Every point of the region comes from the two balls, and from the product with the sphere
exactly when it is a point of the contact set. -/
theorem exists_regionParam_eq (hη : 0 < η) (hz : z ∈ region η) :
    ∃ q : U × V, ‖q.1‖ ≤ 1 ∧ ‖q.2‖ ≤ 1 ∧ regionParam η q = z ∧
      (z ∈ contact η → ‖q.1‖ = 1) := by
  have hs : 0 < √η := Real.sqrt_pos.2 hη
  have hn : ‖(√η)⁻¹ • z.1‖ ^ 2 = ‖z.1‖ ^ 2 / η := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hη.le]
    ring
  have hden : η * ‖(√η)⁻¹ • z.1‖ ^ 2 + η = ‖z.1‖ ^ 2 + η := by
    rw [hn]; field_simp
  have hpos : 0 < √(‖z.1‖ ^ 2 + η) := Real.sqrt_pos.2 (by positivity)
  refine ⟨((√η)⁻¹ • z.1, (√(‖z.1‖ ^ 2 + η))⁻¹ • z.2), ?_, ?_, ?_, fun hc => ?_⟩
  · refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [hn, one_pow, div_le_one hη]
    exact hz.1
  · refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by positivity),
      one_pow, ← div_eq_inv_mul, div_le_one (by positivity)]
    have := hz.2
    unfold quad at this
    linarith
  · simp only [regionParam, hden, smul_smul]
    rw [mul_inv_cancel₀ hs.ne', mul_inv_cancel₀ hpos.ne', one_smul, one_smul]
  · refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [hn, hc.1, one_pow, div_self hη.ne']

/-- The product structure is injective. -/
theorem injective_regionParam (hη : 0 < η) :
    Function.Injective (regionParam η : U × V → U × V) := by
  intro q r h
  simp only [regionParam, Prod.mk.injEq] at h
  have h1 : q.1 = r.1 := smul_right_injective U (Real.sqrt_pos.2 hη).ne' h.1
  have h2 := h.2
  rw [h1] at h2
  exact Prod.ext h1
    (smul_right_injective V (Real.sqrt_pos.2 (by positivity : 0 < η * ‖r.1‖ ^ 2 + η)).ne' h2)

/-- The region is compact. -/
theorem isCompact_region [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] (hη : 0 < η) :
    IsCompact (region η : Set (U × V)) := by
  have h : (region η : Set (U × V)) =
      regionParam η '' (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1) := by
    ext z
    constructor
    · intro hz
      obtain ⟨q, h1, h2, hq, -⟩ := exists_regionParam_eq hη hz
      exact ⟨q, ⟨by simpa using h1, by simpa using h2⟩, hq⟩
    · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
      exact (regionParam_mem hη (by simpa using h1) (by simpa using h2)).1
  have : ProperSpace U := FiniteDimensional.proper ℝ U
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  rw [h]
  exact ((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1)).image
    (continuous_regionParam η)

/-- The contact set is compact. -/
theorem isCompact_contact [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] (hη : 0 < η) :
    IsCompact (contact η : Set (U × V)) := by
  refine (isCompact_region hη).of_isClosed_subset ?_ contact_subset_region
  have h1 : Continuous fun z : U × V => ‖z.1‖ ^ 2 := by fun_prop
  have h2 : Continuous (quad : U × V → ℝ) := by unfold quad; fun_prop
  exact (isClosed_eq h1 continuous_const).inter (isClosed_le h2 continuous_const)

end BordismPresentation.Handle
