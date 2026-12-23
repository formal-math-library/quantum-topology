/-
The disc with two holes as a collar of its outer circle and a band between the holes.
-/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Topology.UnitInterval

/-!
# A band between the two holes of a pair of pants

The closed unit disc without the open discs of radius `1 / 12` about `-1 / 4` and `1 / 4` is the
union of the part outside the open stadium around the two holes, a collar of the outer circle,
and of the band which is left inside the stadium, between the holes.

## Main definitions

* `BordismPresentation.Generation.OnLeg`: the two inner circles.

## Main results

* `BordismPresentation.Generation.exists_band_decomposition`: the decomposition, with the weight
  which vanishes on the arcs of the legs outside the band.
-/

open Set Metric Topology
open scoped unitInterval

noncomputable section

namespace BordismPresentation.Generation

/-- The point lies on one of the two inner circles. -/
def OnLeg (z : ℂ) : Prop := ‖z + 1 / 4‖ = 1 / 12 ∨ ‖z - 1 / 4‖ = 1 / 12

/-- The square of the distance of a point to the segment between the two centres. -/
private def sqDist (z : ℂ) : ℝ := (max (|z.re| - 1 / 4) 0) ^ 2 + z.im ^ 2

/-- The closed stadium. -/
private def stadium : Set ℂ := {z | sqDist z ≤ 1 / 144}

private theorem continuous_sqDist : Continuous sqDist := by unfold sqDist; fun_prop

private theorem sq_norm_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

private theorem sq_norm_add (z : ℂ) : ‖z + 1 / 4‖ ^ 2 = (z.re + 1 / 4) ^ 2 + z.im ^ 2 := by
  rw [sq_norm_eq]; norm_num

private theorem sq_norm_sub (z : ℂ) : ‖z - 1 / 4‖ ^ 2 = (z.re - 1 / 4) ^ 2 + z.im ^ 2 := by
  rw [sq_norm_eq]; norm_num

private theorem convex_stadium : Convex ℝ stadium := by
  intro x hx y hy a b ha hb hab
  simp only [stadium, mem_ofPred_eq, sqDist] at hx hy ⊢
  have e1 : (a • x + b • y).re = a * x.re + b * y.re := by simp
  have e2 : (a • x + b • y).im = a * x.im + b * y.im := by simp
  rw [e1, e2]
  set u := max (|x.re| - 1 / 4) 0
  set v := max (|y.re| - 1 / 4) 0
  have hu : 0 ≤ u := le_max_right _ _
  have hv : 0 ≤ v := le_max_right _ _
  have hle : max (|a * x.re + b * y.re| - 1 / 4) 0 ≤ a * u + b * v := by
    refine max_le ?_ (by positivity)
    have h1 := abs_add_le (a * x.re) (b * y.re)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h1
    have h2 := mul_le_mul_of_nonneg_left (le_max_left (|x.re| - 1 / 4) 0 : _ ≤ u) ha
    have h3 := mul_le_mul_of_nonneg_left (le_max_left (|y.re| - 1 / 4) 0 : _ ≤ v) hb
    nlinarith
  have h4 := pow_le_pow_left₀ (le_max_right _ _) hle 2
  obtain rfl : b = 1 - a := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb,
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v)),
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x.im - y.im))]

private theorem stadium_mem_nhds : stadium ∈ 𝓝 (0 : ℂ) :=
  Filter.mem_of_superset ((isOpen_Iio.preimage continuous_sqDist).mem_nhds
    (show sqDist 0 < 1 / 144 by norm_num [sqDist])) fun w h =>
      le_of_lt (show sqDist w < 1 / 144 from h)

private theorem gauge_le_one_iff {z : ℂ} : gauge stadium z ≤ 1 ↔ sqDist z ≤ 1 / 144 := by
  rw [gauge_le_one_iff_mem_closure convex_stadium stadium_mem_nhds,
    stadium, (isClosed_le continuous_sqDist continuous_const).closure_eq]
  rfl

private theorem gauge_lt_one_iff {z : ℂ} : gauge stadium z < 1 ↔ sqDist z < 1 / 144 := by
  constructor
  · intro h
    obtain ⟨b, hb, hb1, k, hk, rfl⟩ :=
      exists_lt_of_gauge_lt (absorbent_nhds_zero stadium_mem_nhds) h
    simp only [stadium, mem_ofPred_eq, sqDist] at hk
    show sqDist (b • k) < 1 / 144
    have e : sqDist (b • k) ≤ b ^ 2 * ((max (|k.re| - 1 / 4) 0) ^ 2 + k.im ^ 2) := by
      simp only [sqDist, Complex.smul_re, Complex.smul_im, smul_eq_mul, abs_mul, abs_of_pos hb]
      have hle : max (b * |k.re| - 1 / 4) 0 ≤ b * max (|k.re| - 1 / 4) 0 :=
        max_le (by nlinarith [mul_le_mul_of_nonneg_left (le_max_left (|k.re| - 1 / 4) 0) hb.le])
          (by positivity)
      have := pow_le_pow_left₀ (le_max_right _ _) hle 2
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hk (sq_nonneg b),
      (pow_lt_one₀ hb.le hb1 two_ne_zero : b ^ 2 < 1)]
  · intro h
    rw [gauge_lt_one_iff_mem_interior convex_stadium stadium_mem_nhds]
    exact interior_maximal (fun w hw => le_of_lt hw)
      (isOpen_Iio.preimage continuous_sqDist) (show z ∈ sqDist ⁻¹' Iio (1 / 144) from h)

private theorem one_le_gauge_iff {z : ℂ} : 1 ≤ gauge stadium z ↔ 1 / 144 ≤ sqDist z := by
  rw [← not_lt, ← not_lt, gauge_lt_one_iff]

private theorem gauge_eq_one_iff {z : ℂ} : gauge stadium z = 1 ↔ sqDist z = 1 / 144 := by
  rw [le_antisymm_iff, gauge_le_one_iff, one_le_gauge_iff, ← le_antisymm_iff]

private theorem one_lt_gauge (x : Circle) : 1 < gauge stadium (x : ℂ) := by
  rw [← not_le, gauge_le_one_iff, not_le]
  have h := sq_norm_eq (x : ℂ)
  rw [Circle.norm_coe, one_pow, ← sq_abs] at h
  simp only [sqDist]
  rcases le_or_gt |(x : ℂ).re| (1 / 2) with hc | hc
  · nlinarith [abs_nonneg (x : ℂ).re, sq_nonneg (max (|(x : ℂ).re| - 1 / 4) 0)]
  · rw [max_eq_left (by linarith)]
    nlinarith [sq_nonneg (x : ℂ).im]

/-- Off the two holes the squared distances to the centres are at least that of the segment. -/
private theorem mem_pants_of_le {z : ℂ} (h : 1 / 144 ≤ sqDist z) (hn : ‖z‖ ≤ 1) :
    z ∈ {z : ℂ | ‖z‖ ≤ 1 ∧ 1 / 12 ≤ ‖z + 1 / 4‖ ∧ 1 / 12 ≤ ‖z - 1 / 4‖} := by
  refine ⟨hn, ?_, ?_⟩
  all_goals
    refine (pow_le_pow_iff_left₀ (by norm_num) (norm_nonneg _) two_ne_zero).1 ?_
    first | rw [sq_norm_add] | rw [sq_norm_sub]
    simp only [sqDist] at h
    rcases max_choice (|z.re| - 1 / 4) 0 with hm | hm <;> rw [hm] at h
    · rcases abs_cases z.re with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] at h <;> nlinarith
    · nlinarith [sq_nonneg (z.re + 1 / 4), sq_nonneg (z.re - 1 / 4)]

private theorem onLeg_iff {z : ℂ} : OnLeg z ↔ (|z.re| - 1 / 4) ^ 2 + z.im ^ 2 = 1 / 144 ∨
    (|z.re| + 1 / 4) ^ 2 + z.im ^ 2 = 1 / 144 := by
  have h1 : ‖z + 1 / 4‖ = 1 / 12 ↔ (z.re + 1 / 4) ^ 2 + z.im ^ 2 = 1 / 144 := by
    rw [← sq_norm_add, ← pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero]; norm_num
  have h2 : ‖z - 1 / 4‖ = 1 / 12 ↔ (z.re - 1 / 4) ^ 2 + z.im ^ 2 = 1 / 144 := by
    rw [← sq_norm_sub, ← pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero]; norm_num
  rw [OnLeg, h1, h2]
  rcases abs_cases z.re with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] <;>
    constructor <;> rintro (h | h) <;> first | (left; linear_combination h) |
      (right; linear_combination h)

private theorem not_plus_leg {z : ℂ} : (|z.re| + 1 / 4) ^ 2 + z.im ^ 2 ≠ 1 / 144 := fun h => by
  nlinarith [abs_nonneg z.re, sq_nonneg z.im]

/-- **The band between the holes.**  The pants are the union of a collar `Π` of the outer circle
and a band `β`; they meet in the two ends `l = 0, 1` of the band inside the inner edge `ρ = 1` of
the collar.  The legs are the points of that edge of weight zero and the long sides `w = 0, 1`
of the band.  The collar is radial, the ends of the band are the flat sides of the stadium and
the weight falls linearly to zero from the middle of each. -/
theorem exists_band_decomposition : ∃ (coll : C(Circle × I, ℂ)) (band : C(I × I, ℂ))
    (f : C(Circle, I)),
    Function.Injective coll ∧ Function.Injective band ∧
    range coll ∪ range band =
      {z : ℂ | ‖z‖ ≤ 1 ∧ 1 / 12 ≤ ‖z + 1 / 4‖ ∧ 1 / 12 ≤ ‖z - 1 / 4‖} ∧
    (∀ x, coll (x, 0) = x) ∧
    (∀ x ρ, ‖coll (x, ρ)‖ = 1 ↔ ρ = 0) ∧ (∀ p, ‖band p‖ < 1) ∧
    (∀ x ρ l w, coll (x, ρ) = band (l, w) → ρ = 1 ∧ (l = 0 ∨ l = 1)) ∧
    (∀ l w, (l = 0 ∨ l = 1) → ∃ x, coll (x, 1) = band (l, w)) ∧
    (∀ x, (f x : ℝ) ≠ 0 → ∃ l w, (l = 0 ∨ l = 1) ∧ coll (x, 1) = band (l, w)) ∧
    (∀ x ρ, OnLeg (coll (x, ρ)) ↔ ρ = 1 ∧ (f x : ℝ) = 0) ∧
    (∀ l w, OnLeg (band (l, w)) ↔ w = 0 ∨ w = 1) ∧
    (∀ x ρ, ‖coll (x, ρ)‖ • (x : ℂ) = coll (x, ρ)) ∧
    (∀ l w, (l = 0 ∨ l = 1) → band (l, w) =
      ((2 * (w : ℝ) - 1) / 4 : ℝ) + ((2 * (l : ℝ) - 1) / 12 : ℝ) * Complex.I) ∧
    (∀ x, (f x : ℝ) = max 0 (1 - 4 * |(coll (x, 1)).re|)) ∧
    ∀ l w : I, (l : ℝ) = 1 / 2 → band (l, w) = ((2 * (w : ℝ) - 1) / 6 : ℝ) := by
  let g : Circle → ℝ := fun x => gauge stadium (x : ℂ)
  have hg1 : ∀ x, 1 < g x := one_lt_gauge
  have hgc : Continuous g :=
    (continuous_gauge convex_stadium stadium_mem_nhds).comp continuous_subtype_val
  let sc : Circle × I → ℝ := fun p => (1 - (p.2 : ℝ)) + (p.2 : ℝ) / g p.1
  have hsc0 : ∀ p, 1 / g p.1 ≤ sc p ∧ sc p ≤ 1 := fun p => by
    have h0 : 0 < g p.1 := one_pos.trans (hg1 _)
    have h1 : 1 / g p.1 ≤ 1 := (div_le_one h0).2 (hg1 _).le
    have e : sc p = 1 - (p.2 : ℝ) * (1 - 1 / g p.1) := by simp only [sc]; ring
    rw [e]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right p.2.2.2 (sub_nonneg.2 h1), p.2.2.1]
  have hsc : ∀ p, 0 < sc p := fun p =>
    lt_of_lt_of_le (div_pos one_pos (one_pos.trans (hg1 _))) (hsc0 p).1
  have hscc : Continuous sc := by
    refine (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_snd).div (hgc.comp continuous_fst) fun p => ?_)
    exact (one_pos.trans (hg1 _)).ne'
  let coll : C(Circle × I, ℂ) := ⟨fun p => sc p • (p.1 : ℂ), by fun_prop⟩
  have hnorm : ∀ p, ‖coll p‖ = sc p := fun p => by
    show ‖sc p • (p.1 : ℂ)‖ = sc p
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (hsc p).le]
  have hgauge : ∀ p, gauge stadium (coll p) = sc p * g p.1 := fun p =>
    gauge_smul_of_nonneg (hsc p).le _
  have hg_le : ∀ p, 1 ≤ gauge stadium (coll p) := fun p => by
    rw [hgauge, ← div_le_iff₀ (one_pos.trans (hg1 _))]
    exact (hsc0 p).1
  have hg_eq : ∀ p, gauge stadium (coll p) = 1 ↔ p.2 = 1 := fun p => by
    have h0 : g p.1 ≠ 0 := (one_pos.trans (hg1 _)).ne'
    rw [hgauge]
    simp only [sc]
    constructor
    · intro h
      field_simp at h
      refine Subtype.ext ?_
      show (p.2 : ℝ) = 1
      have : (1 - (p.2 : ℝ)) * (g p.1 - 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h1 | h1 <;> linarith [hg1 p.1]
    · intro h
      rw [h, Icc.coe_one]
      field_simp
      ring
  have hdir : ∀ p q, coll p = coll q → p = q := fun p q h => by
    have hs : sc p = sc q := by rw [← hnorm, h, hnorm]
    have hx : p.1 = q.1 := by
      refine Subtype.ext (smul_right_injective ℂ (hsc p).ne' ?_)
      show sc p • (p.1 : ℂ) = sc p • (q.1 : ℂ)
      rw [show sc p • (q.1 : ℂ) = coll q by rw [hs]; rfl, ← h]; rfl
    refine Prod.ext hx (Subtype.ext ?_)
    have h0 : (0 : ℝ) < 1 - 1 / g q.1 :=
      sub_pos.2 ((div_lt_one (one_pos.trans (hg1 _))).2 (hg1 _))
    simp only [sc, hx] at hs
    have : ((p.2 : ℝ) - q.2) * (1 - 1 / g q.1) = 0 := by linear_combination -hs
    linarith [(mul_eq_zero.1 this).resolve_right h0.ne']
  -- the half width of the band
  let hw : I → ℝ := fun l => 1 / 4 - Real.sqrt (1 / 144 - ((2 * (l : ℝ) - 1) / 12) ^ 2)
  have hlq : ∀ l : I, 0 ≤ 1 / 144 - ((2 * (l : ℝ) - 1) / 12) ^ 2 := fun l => by
    nlinarith [l.2.1, l.2.2]
  have hsq : ∀ l : I, Real.sqrt (1 / 144 - ((2 * (l : ℝ) - 1) / 12) ^ 2) ≤ 1 / 12 := fun l => by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by nlinarith [sq_nonneg ((2 * (l : ℝ) - 1) / 12)]⟩
  have hwpos : ∀ l, 0 < hw l ∧ hw l ≤ 1 / 4 := fun l =>
    ⟨by simp only [hw]; linarith [hsq l], sub_le_self _ (Real.sqrt_nonneg _)⟩
  have hwsq : ∀ l, (1 / 4 - hw l) ^ 2 + ((2 * (l : ℝ) - 1) / 12) ^ 2 = 1 / 144 := fun l => by
    simp only [hw, sub_sub_cancel]
    rw [Real.sq_sqrt (hlq l)]; ring
  let band : C(I × I, ℂ) :=
    ⟨fun p => ((2 * (p.2 : ℝ) - 1) * hw p.1 : ℝ) +
      ((2 * (p.1 : ℝ) - 1) / 12 : ℝ) * Complex.I, by fun_prop⟩
  have hre : ∀ p, (band p).re = (2 * (p.2 : ℝ) - 1) * hw p.1 := fun p => by simp [band]
  have him : ∀ p, (band p).im = (2 * (p.1 : ℝ) - 1) / 12 := fun p => by simp [band]
  have habs : ∀ p, |(band p).re| ≤ hw p.1 := fun p => by
    rw [hre, abs_mul, abs_of_pos (hwpos _).1]
    exact mul_le_of_le_one_left (hwpos _).1.le
      (abs_le.2 ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩)
  have hbd : ∀ p, sqDist (band p) = ((2 * (p.1 : ℝ) - 1) / 12) ^ 2 := fun p => by
    rw [sqDist, max_eq_right (by linarith [habs p, (hwpos p.1).2]), him]; ring
  have hbnorm : ∀ p, ‖band p‖ < 1 := fun p => by
    refine (pow_lt_pow_iff_left₀ (norm_nonneg _) zero_le_one two_ne_zero).1 ?_
    rw [sq_norm_eq, him, ← sq_abs, one_pow]
    nlinarith [abs_nonneg (band p).re, habs p, (hwpos p.1).2, hlq p.1]
  have hbend : ∀ l w, sqDist (band (l, w)) = 1 / 144 ↔ l = 0 ∨ l = 1 := fun l w => by
    rw [hbd]
    constructor
    · intro h
      have : (l : ℝ) * (l - 1) = 0 := by ring_nf at h ⊢; linarith
      rcases mul_eq_zero.1 this with h1 | h1
      · exact .inl (Subtype.ext h1)
      · exact .inr (Subtype.ext (by show (l : ℝ) = 1; linarith))
    · rintro (rfl | rfl) <;> norm_num
  have hcover : ∀ z, ‖z‖ ≤ 1 → 1 ≤ gauge stadium z → z ∈ range coll := by
    intro z hz h1
    have hz0 : z ≠ 0 := by rintro rfl; simp [gauge_zero] at h1; linarith
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
    let x : Circle := ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])⟩
    have hgx : g x = ‖z‖⁻¹ * gauge stadium z :=
      gauge_smul_of_nonneg (inv_nonneg.2 hn.le) _
    have h0 : 0 < 1 - 1 / g x :=
      sub_pos.2 ((div_lt_one (one_pos.trans (hg1 _))).2 (hg1 _))
    have hlow : 1 / g x ≤ ‖z‖ := by
      rw [div_le_iff₀ (one_pos.trans (hg1 _)), hgx, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
      exact h1
    let ρ : I := ⟨(1 - ‖z‖) / (1 - 1 / g x), div_nonneg (by linarith [hz]) h0.le,
      (div_le_one h0).2 (by linarith)⟩
    refine ⟨(x, ρ), ?_⟩
    have hs : sc (x, ρ) = ‖z‖ := by
      have := div_mul_cancel₀ (1 - ‖z‖) h0.ne'
      simp only [sc, ρ]
      linear_combination -this
    show sc (x, ρ) • (‖z‖⁻¹ • z) = z
    rw [hs, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hmem : ∀ p, coll p ∈
      {z : ℂ | ‖z‖ ≤ 1 ∧ 1 / 12 ≤ ‖z + 1 / 4‖ ∧ 1 / 12 ≤ ‖z - 1 / 4‖} := fun p =>
    mem_pants_of_le (one_le_gauge_iff.1 (hg_le p)) ((hnorm p).le.trans (hsc0 p).2)
  let f : C(Circle, I) := ⟨fun x => ⟨max 0 (1 - 4 * |(coll (x, 1)).re|),
    le_max_left _ _, max_le zero_le_one (by linarith [abs_nonneg (coll (x, 1)).re])⟩, by fun_prop⟩
  have hf : ∀ x, (f x : ℝ) = 0 ↔ 1 / 4 ≤ |(coll (x, 1)).re| := fun x => by
    show max 0 (1 - 4 * |(coll (x, 1)).re|) = 0 ↔ _
    rw [max_eq_left_iff]; constructor <;> intro h <;> linarith
  refine ⟨coll, band, f, hdir, fun p q h => ?_, ?_, fun x => ?_, fun x ρ => ?_, hbnorm,
    fun x ρ l w h => ?_, fun l w hl => ?_, fun x hx => ?_, fun x ρ => ?_, fun l w => ?_,
    fun x ρ => congrArg (· • (x : ℂ)) (hnorm (x, ρ)), fun l w hl => ?_, fun x => rfl,
    fun l w hl => ?_⟩
  · have h1 : p.1 = q.1 := Subtype.ext (by
      have := congrArg Complex.im h; rw [him, him] at this; linarith)
    have h2 := congrArg Complex.re h
    rw [hre, hre, h1] at h2
    refine Prod.ext h1 (Subtype.ext ?_)
    linarith [mul_right_cancel₀ (hwpos q.1).1.ne' h2]
  · refine Subset.antisymm (union_subset (range_subset_iff.2 hmem)
      (range_subset_iff.2 fun p => ⟨(hbnorm p).le, ?_, ?_⟩)) fun z hz => ?_
    · refine (pow_le_pow_iff_left₀ (by norm_num) (norm_nonneg _) two_ne_zero).1 ?_
      rw [sq_norm_add, him]
      nlinarith [hwsq p.1, (abs_le.1 (habs p)).1, (hwpos p.1).2]
    · refine (pow_le_pow_iff_left₀ (by norm_num) (norm_nonneg _) two_ne_zero).1 ?_
      rw [sq_norm_sub, him]
      nlinarith [hwsq p.1, (abs_le.1 (habs p)).2, (hwpos p.1).2]
    · rcases le_or_gt 1 (gauge stadium z) with hc | hc
      · exact .inl (hcover z hz.1 hc)
      · rw [gauge_lt_one_iff] at hc
        have hy : z.im ^ 2 < 1 / 144 := by
          have := sq_nonneg (max (|z.re| - 1 / 4) 0)
          simp only [sqDist] at hc; linarith
        let l : I := ⟨(12 * z.im + 1) / 2, by nlinarith, by nlinarith⟩
        have hl : ((2 * (l : ℝ) - 1) / 12) = z.im := by simp only [l]; ring
        have h2 : 1 / 144 ≤ (z.re + 1 / 4) ^ 2 + z.im ^ 2 := by
          rw [← sq_norm_add]; nlinarith [hz.2.1]
        have h3 : 1 / 144 ≤ (z.re - 1 / 4) ^ 2 + z.im ^ 2 := by
          rw [← sq_norm_sub]; nlinarith [hz.2.2]
        have hre' : |z.re| ≤ hw l := by
          have hsq' := hwsq l
          rw [hl] at hsq'
          simp only [sqDist] at hc
          rcases le_or_gt |z.re| (1 / 4) with h4 | h4
          · have hp : 1 / 144 ≤ (1 / 4 - |z.re|) ^ 2 + z.im ^ 2 := by
              rcases abs_cases z.re with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] <;> linarith
            have := (pow_le_pow_iff_left₀ (by linarith [(hwpos l).2] : (0 : ℝ) ≤ 1 / 4 - hw l)
              (by linarith) two_ne_zero).1 (by linarith : (1 / 4 - hw l) ^ 2 ≤ (1 / 4 - |z.re|) ^ 2)
            linarith
          · rw [max_eq_left (by linarith)] at hc
            rcases abs_cases z.re with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] at hc <;> nlinarith
        have hb := abs_le.1 hre'
        have hd : 0 < 2 * hw l := by linarith [(hwpos l).1]
        let w : I := ⟨(z.re + hw l) / (2 * hw l), div_nonneg (by linarith) hd.le,
          (div_le_one hd).2 (by linarith)⟩
        refine .inr ⟨(l, w), Complex.ext ?_ ((him _).trans hl)⟩
        rw [hre]
        show (2 * ((z.re + hw l) / (2 * hw l)) - 1) * hw l = z.re
        have := (hwpos l).1.ne'
        field_simp
        ring
  · show sc (x, 0) • (x : ℂ) = x
    simp [sc]
  · rw [hnorm]
    constructor
    · intro h
      have h0 : (0 : ℝ) < 1 - 1 / g x :=
        sub_pos.2 ((div_lt_one (one_pos.trans (hg1 _))).2 (hg1 _))
      simp only [sc] at h
      have : (ρ : ℝ) * (1 - 1 / g x) = 0 := by linear_combination -h
      exact Subtype.ext ((mul_eq_zero.1 this).resolve_right h0.ne')
    · rintro rfl
      simp [sc]
  · have h1 : sqDist (band (l, w)) = 1 / 144 := le_antisymm (by
      rw [hbd]; nlinarith [hlq l]) (h ▸ one_le_gauge_iff.1 (hg_le (x, ρ)))
    exact ⟨(hg_eq (x, ρ)).1 (gauge_eq_one_iff.2 (h ▸ h1)), (hbend l w).1 h1⟩
  · have hb : gauge stadium (band (l, w)) = 1 := gauge_eq_one_iff.2 ((hbend l w).2 hl)
    obtain ⟨⟨x, ρ⟩, hx⟩ :=
      hcover _ (hbnorm _).le hb.ge
    obtain rfl : ρ = 1 := (hg_eq (x, ρ)).1 (hx ▸ hb)
    exact ⟨x, hx⟩
  · rw [Ne, hf, not_le] at hx
    have hd : sqDist (coll (x, 1)) = 1 / 144 := gauge_eq_one_iff.1 ((hg_eq _).2 rfl)
    rw [sqDist, max_eq_right (by linarith)] at hd
    set z := coll (x, 1) with hzdef
    have hy : (z.im - 1 / 12) * (z.im + 1 / 12) = 0 := by linear_combination hd
    have hh : ∀ l : I, (l = 0 ∨ l = 1) → hw l = 1 / 4 := fun l hl => by
      rcases hl with rfl | rfl <;> norm_num [hw]
    let w : I := ⟨2 * z.re + 1 / 2, by linarith [(abs_lt.1 hx).1], by linarith [(abs_lt.1 hx).2]⟩
    rcases mul_eq_zero.1 hy with h | h
    · refine ⟨1, w, .inr rfl, Complex.ext ?_ ?_⟩
      · rw [hre, hh 1 (.inr rfl)]; simp only [w]; ring
      · rw [him]; norm_num; linarith
    · refine ⟨0, w, .inl rfl, Complex.ext ?_ ?_⟩
      · rw [hre, hh 0 (.inl rfl)]; simp only [w]; ring
      · rw [him]; norm_num; linarith
  · have hd := one_le_gauge_iff.1 (hg_le (x, ρ))
    rw [onLeg_iff, or_iff_left not_plus_leg]
    constructor
    · intro h
      have h1 : (1 : ℝ) / 4 ≤ |(coll (x, ρ)).re| := by
        by_contra hc
        push Not at hc
        rw [sqDist, max_eq_right (by linarith)] at hd
        nlinarith
      have h2 : sqDist (coll (x, ρ)) = 1 / 144 := by
        rw [sqDist, max_eq_left (by linarith)]; exact h
      obtain rfl : ρ = 1 := (hg_eq (x, ρ)).1 (gauge_eq_one_iff.2 h2)
      exact ⟨rfl, (hf x).2 h1⟩
    · rintro ⟨rfl, h⟩
      have h2 : sqDist (coll (x, 1)) = 1 / 144 := gauge_eq_one_iff.1 ((hg_eq _).2 rfl)
      rwa [sqDist, max_eq_left (by linarith [(hf x).1 h])] at h2
  · rw [onLeg_iff, or_iff_left not_plus_leg, him]
    constructor
    · intro h
      have h1 : (|(band (l, w)).re| - 1 / 4) ^ 2 = (1 / 4 - hw l) ^ 2 := by linarith [hwsq l]
      have h2 : 1 / 4 - |(band (l, w)).re| = 1 / 4 - hw l :=
        (pow_left_inj₀ (by linarith [habs (l, w), (hwpos l).2]) (by linarith [(hwpos l).2])
          two_ne_zero).1 (by linear_combination h1)
      have h3 : |2 * (w : ℝ) - 1| * hw l = 1 * hw l := by
        rw [one_mul, ← abs_of_pos (hwpos l).1, ← abs_mul, abs_of_pos (hwpos l).1]
        linarith [hre (l, w) ▸ h2]
      rcases abs_eq zero_le_one |>.1 (mul_right_cancel₀ (hwpos l).1.ne' h3) with h4 | h4
      · exact .inr (Subtype.ext (by show (w : ℝ) = 1; linarith))
      · exact .inl (Subtype.ext (by show (w : ℝ) = 0; linarith))
    · intro h
      have e : |(band (l, w)).re| = hw l := by
        rw [hre]
        rcases h with rfl | rfl <;> norm_num [abs_of_pos (hwpos l).1]
      rw [e, ← hwsq l]; ring
  · refine Complex.ext ?_ (by rw [him]; simp)
    rw [hre]
    rcases hl with rfl | rfl <;> norm_num [hw] <;> ring
  · refine Complex.ext ?_ (by rw [him, hl]; simp)
    have h : hw l = 1 / 6 := by
      simp only [hw, hl]
      rw [show (1 : ℝ) / 144 - ((2 * (1 / 2) - 1) / 12) ^ 2 = (1 / 12) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      norm_num
    rw [hre, h]
    simp; ring

end BordismPresentation.Generation
