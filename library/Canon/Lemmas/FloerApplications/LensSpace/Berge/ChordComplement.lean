/-
The open solid torus without one chord of a meridian disc.
-/
import Canon.GroupTheory.PrimitiveElement
import Canon.Lemmas.FloerApplications.LensSpace.Berge.Straighten
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.Knot.DoublyPrimitiveTorusKnot
import Canon.Lemmas.Surface.PointPush.PantsGroup
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The solid torus without a chord

Out of the product of the open disc and the circle the chord `re (z e^{-iπ/3}) = 1/2` of the disc
over the point `1` is removed.  The map `(z, u) ↦ (1 + x) / (3 (1 - x)) u`, for the coordinate
`x = re (z e^{-iπ/3})` across the chord, is a homotopy equivalence with the plane without `0`
and `1`, with the chord over the point `1`.

## Main definitions

* `FarFloer.LensBerge.chordRadius`: the radius function of the chord as an arc over `[0, 2π/3]`.
* `FarFloer.LensBerge.ChordSpace`: the complement of the chord.

## Main results

* `FarFloer.LensBerge.chordCoord_eq_half_iff`: the chord is that arc.
* `FarFloer.LensBerge.chordHomotopyEquiv`: the homotopy equivalence.
* `FarFloer.LensBerge.isPrimitiveElement_of_meridian`: a loop which winds once round the chord is
  primitive.
-/

open Set Complex Metric Surface.PointPush
open scoped Real unitInterval

noncomputable section

namespace FarFloer.LensBerge

/-! ### The chord -/

/-- The radius of the chord over the angles from `0` to `2π/3`. -/
def chordRadius (s : ℝ) : ℝ := 1 / (2 * Real.cos (2 * π / 3 * (s - 1 / 2)))

/-- The cosine along the chord is at least one half. -/
theorem half_le_cos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    1 / 2 ≤ Real.cos (2 * π / 3 * (s - 1 / 2)) := by
  have hπ := Real.pi_pos
  refine Real.cos_pi_div_three.symm.trans_le ?_
  rw [← Real.cos_abs (2 * π / 3 * (s - 1 / 2))]
  refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
  rw [abs_le]
  obtain ⟨h0, h1⟩ := hs
  constructor <;> nlinarith

/-- The chord radius is a radius function. -/
theorem isArcRadius_chordRadius : IsArcRadius chordRadius := by
  have hπ := Real.pi_pos
  refine ⟨?_, ?_, ?_, fun s hs => ?_⟩
  · exact continuousOn_const.div (by fun_prop) fun s hs =>
      (mul_pos two_pos (lt_of_lt_of_le (by norm_num) (half_le_cos hs))).ne'
  · rw [chordRadius, show 2 * π / 3 * (0 - 1 / 2) = -(π / 3) by ring, Real.cos_neg,
      Real.cos_pi_div_three]
    norm_num
  · rw [chordRadius, show 2 * π / 3 * (1 - 1 / 2) = π / 3 by ring, Real.cos_pi_div_three]
    norm_num
  · have h : 1 / 2 < Real.cos (2 * π / 3 * (s - 1 / 2)) := by
      refine Real.cos_pi_div_three.symm.trans_lt ?_
      rw [← Real.cos_abs (2 * π / 3 * (s - 1 / 2))]
      refine Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
      rw [abs_lt]
      obtain ⟨h0, h1⟩ := hs
      constructor <;> nlinarith
    refine ⟨by rw [chordRadius]; positivity, ?_⟩
    rw [chordRadius, div_lt_one (by linarith)]
    linarith

/-- The coordinate across the chord. -/
def chordCoord (z : ℂ) : ℝ := (z * exp (-((π / 3 : ℝ) : ℂ) * Complex.I)).re

/-- The coordinate in polar coordinates. -/
theorem chordCoord_mul_exp (r β : ℝ) :
    chordCoord (r * exp (β * Complex.I)) = r * Real.cos (β - π / 3) := by
  rw [chordCoord, mul_assoc, ← exp_add, ← add_mul, ← ofReal_neg, ← ofReal_add, re_ofReal_mul,
    exp_ofReal_mul_I_re, sub_eq_add_neg]

/-- The coordinate is linear. -/
theorem chordCoord_combination (a b : ℝ) (z w : ℂ) :
    chordCoord (a * z + b * w) = a * chordCoord z + b * chordCoord w := by
  simp only [chordCoord, add_mul, Complex.add_re, mul_assoc, re_ofReal_mul]

/-- The coordinate is less than one in absolute value on the disc. -/
theorem abs_chordCoord_lt {z : ℂ} (hz : ‖z‖ < 1) : |chordCoord z| < 1 := by
  refine (abs_re_le_norm _).trans_lt ?_
  rwa [norm_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, mul_one]

/-- The chord is the arc of the chord radius over `[0, 2π/3]`. -/
theorem chordCoord_eq_half_iff {z : ℂ} (hz : ‖z‖ < 1) :
    chordCoord z = 1 / 2 ↔
      ∃ s ∈ Ioo (0 : ℝ) 1, z = chordRadius s * exp ((2 * π / 3 * s : ℝ) * Complex.I) := by
  have hπ := Real.pi_pos
  constructor
  · intro h
    obtain ⟨β, hβ, hzβ⟩ := exists_polar z
    rw [hzβ, chordCoord_mul_exp] at h
    have hc : 1 / 2 < Real.cos (β - π / 3) := by
      rcases (norm_nonneg z).eq_or_lt with h0 | h0
      · rw [← h0] at h; norm_num at h
      · nlinarith
    have hlt : |β - π / 3| < π / 3 := by
      by_contra hge
      rw [not_lt] at hge
      rcases le_or_gt |β - π / 3| π with hle | hgt
      · have := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hle hge
        rw [Real.cos_abs, Real.cos_pi_div_three] at this
        linarith
      · have habs : |β - π / 3| = β - π / 3 := by
          refine abs_of_nonneg ?_
          by_contra hneg
          rw [abs_of_neg (not_le.1 hneg)] at hgt
          linarith [hβ.1]
        have := Real.cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ π / 3 by positivity)
          (show 2 * π - (β - π / 3) ≤ π by linarith [habs ▸ hgt])
          (by linarith [hβ.2])
        rw [Real.cos_two_pi_sub, Real.cos_pi_div_three] at this
        linarith
    rw [abs_lt] at hlt
    refine ⟨β / (2 * π / 3), ⟨div_pos (by linarith) (by positivity),
      (div_lt_one (by positivity)).2 (by linarith)⟩, ?_⟩
    rw [show 2 * π / 3 * (β / (2 * π / 3)) = β by field_simp, chordRadius,
      show 2 * π / 3 * (β / (2 * π / 3) - 1 / 2) = β - π / 3 by field_simp]
    conv_lhs => rw [hzβ]
    congr 2
    rw [eq_div_iff (by linarith)]
    linarith
  · rintro ⟨s, hs, rfl⟩
    have := half_le_cos (Ioo_subset_Icc_self hs)
    rw [chordCoord_mul_exp, show 2 * π / 3 * s - π / 3 = 2 * π / 3 * (s - 1 / 2) by ring,
      chordRadius, div_mul_eq_mul_div, one_mul,
      mul_comm 2 (Real.cos _), ← div_div, div_self (by linarith)]

/-! ### The complement and the plane without two points -/

/-- The open disc times the circle without the chord over `1`. -/
abbrev ChordSpace : Type :=
  {p : ℂ × Circle // ‖p.1‖ < 1 ∧ ¬(chordCoord p.1 = 1 / 2 ∧ p.2 = 1)}

/-- The positive number over a value of the coordinate: `1` over the chord. -/
def coordFactor (x : ℝ) : ℝ := (1 + x) / (3 * (1 - x))

/-- The factor is positive. -/
theorem coordFactor_pos {x : ℝ} (hx : |x| < 1) : 0 < coordFactor x := by
  obtain ⟨h0, h1⟩ := abs_lt.1 hx
  exact div_pos (by linarith) (by linarith)

/-- The factor is less than `1` exactly short of the chord. -/
theorem coordFactor_lt_one_iff {x : ℝ} (hx : |x| < 1) : coordFactor x < 1 ↔ x < 1 / 2 := by
  obtain ⟨h0, h1⟩ := abs_lt.1 hx
  rw [coordFactor, div_lt_one (by linarith)]
  constructor <;> intro h <;> linarith

/-- The factor is greater than `1` exactly beyond the chord. -/
theorem one_lt_coordFactor_iff {x : ℝ} (hx : |x| < 1) : 1 < coordFactor x ↔ 1 / 2 < x := by
  obtain ⟨h0, h1⟩ := abs_lt.1 hx
  rw [coordFactor, one_lt_div (by linarith)]
  constructor <;> intro h <;> linarith

/-- The factor is `1` exactly on the chord. -/
theorem coordFactor_eq_one_iff {x : ℝ} (hx : |x| < 1) : coordFactor x = 1 ↔ x = 1 / 2 := by
  obtain ⟨h0, h1⟩ := abs_lt.1 hx
  rw [coordFactor, div_eq_one_iff_eq (by linarith)]
  constructor <;> intro h <;> linarith

/-- The map to the plane without `0` and `1`. -/
def chordToPants : C(ChordSpace, ↥twicePuncturedPlane) where
  toFun p := ⟨(coordFactor (chordCoord p.1.1) : ℂ) * (p.1.2 : ℂ), by
    have hx := abs_chordCoord_lt p.2.1
    refine mem_twicePuncturedPlane.2 ⟨mul_ne_zero (ofReal_ne_zero.2 (coordFactor_pos hx).ne')
      (Circle.coe_ne_zero _), fun h => p.2.2 ?_⟩
    have hn := congrArg norm h
    rw [norm_mul, norm_one, Circle.norm_coe, mul_one, norm_real,
      Real.norm_of_nonneg (coordFactor_pos hx).le] at hn
    refine ⟨(coordFactor_eq_one_iff hx).1 hn, Circle.ext ?_⟩
    rwa [hn, ofReal_one, one_mul] at h⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((continuous_ofReal.comp ?_).mul (by fun_prop)) _
    have hc : Continuous fun p : ChordSpace => chordCoord p.1.1 := by
      unfold chordCoord
      fun_prop
    exact (continuous_const.add hc).div (continuous_const.mul (continuous_const.sub hc)) fun p =>
      mul_ne_zero three_ne_zero (sub_ne_zero.2 (abs_lt.1 (abs_chordCoord_lt p.2.1)).2.ne')

/-- The middle point of the disc over a positive number. -/
def sectionCoord (ρ : ℝ) : ℝ := (3 * ρ - 1) / (3 * ρ + 1)

/-- The coordinate of a point on the middle line. -/
theorem chordCoord_middle (x : ℝ) :
    chordCoord (x * exp ((π / 3 : ℝ) * Complex.I)) = x := by
  rw [chordCoord_mul_exp, sub_self, Real.cos_zero, mul_one]

/-- A middle point lies in the disc. -/
theorem abs_sectionCoord_lt {ρ : ℝ} (hρ : 0 < ρ) : |sectionCoord ρ| < 1 := by
  rw [sectionCoord, abs_div, abs_of_pos (show 0 < 3 * ρ + 1 by linarith),
    div_lt_one (by linarith), abs_lt]
  constructor <;> linarith

/-- The factor undoes the middle point. -/
theorem coordFactor_sectionCoord {ρ : ℝ} (hρ : 0 < ρ) : coordFactor (sectionCoord ρ) = ρ := by
  rw [coordFactor, sectionCoord]
  field_simp
  ring

/-- The middle point undoes the factor. -/
theorem sectionCoord_coordFactor {x : ℝ} (hx : |x| < 1) : sectionCoord (coordFactor x) = x := by
  obtain ⟨h0, h1⟩ := abs_lt.1 hx
  have : (1 : ℝ) - x ≠ 0 := by linarith
  rw [coordFactor, sectionCoord]
  field_simp
  ring

/-- The section over the plane without `0` and `1`. -/
def pantsToChord : C(↥twicePuncturedPlane, ChordSpace) where
  toFun w := ⟨((sectionCoord ‖(w : ℂ)‖ : ℂ) * exp ((π / 3 : ℝ) * Complex.I),
      ⟨(w : ℂ) / (‖(w : ℂ)‖ : ℂ), mem_sphere_zero_iff_norm.2 <| by
        rw [norm_div, norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (coe_ne_zero w))]⟩), by
    have hρ : 0 < ‖(w : ℂ)‖ := norm_pos_iff.2 (coe_ne_zero w)
    refine ⟨?_, fun h => (mem_twicePuncturedPlane.1 w.2).2 ?_⟩
    · rw [norm_mul, norm_exp_ofReal_mul_I, norm_real, mul_one]
      exact abs_sectionCoord_lt hρ
    · rw [chordCoord_middle, ← coordFactor_eq_one_iff (abs_sectionCoord_lt hρ),
        coordFactor_sectionCoord hρ] at h
      have h2 := congrArg Subtype.val h.2
      simpa [h.1] using h2⟩
  continuous_toFun := by
    have hw : Continuous fun w : ↥twicePuncturedPlane => (w : ℂ) := continuous_subtype_val
    refine Continuous.subtype_mk (Continuous.prodMk
      ((continuous_ofReal.comp (((continuous_const.mul hw.norm).sub continuous_const).div
        ((continuous_const.mul hw.norm).add continuous_const) fun w =>
          ne_of_gt (show (0 : ℝ) < 3 * ‖(w : ℂ)‖ + 1 by positivity))).mul
          continuous_const)
      ((hw.div (continuous_ofReal.comp hw.norm) fun w =>
        ofReal_ne_zero.2 (norm_ne_zero_iff.2 (coe_ne_zero w))).subtype_mk _)) _

/-- The complement of the chord is homotopy equivalent to the plane without `0` and `1`. -/
def chordHomotopyEquiv : ContinuousMap.HomotopyEquiv ChordSpace ↥twicePuncturedPlane where
  toFun := chordToPants
  invFun := pantsToChord
  right_inv := by
    refine Eq.subst (motive := fun f => ContinuousMap.Homotopic f _) ?_
      (ContinuousMap.Homotopic.refl _)
    refine ContinuousMap.ext fun w => Subtype.ext ?_
    show (w : ℂ) = (coordFactor (chordCoord _) : ℂ) * ((w : ℂ) / (‖(w : ℂ)‖ : ℂ))
    rw [show (pantsToChord w).1.1 = (sectionCoord ‖(w : ℂ)‖ : ℂ) * exp ((π / 3 : ℝ) * Complex.I)
      from rfl, chordCoord_middle, coordFactor_sectionCoord (norm_pos_iff.2 (coe_ne_zero w)),
      mul_div_cancel₀ _ (ofReal_ne_zero.2 (norm_ne_zero_iff.2 (coe_ne_zero w)))]
  left_inv := by
    let m : ℂ → ℂ := fun z => (chordCoord z : ℂ) * exp ((π / 3 : ℝ) * Complex.I)
    have key : ∀ p : ChordSpace, pantsToChord (chordToPants p) =
        ⟨(m p.1.1, p.1.2), by
          refine ⟨?_, ?_⟩
          · rw [norm_mul, norm_exp_ofReal_mul_I, norm_real, mul_one]
            exact abs_chordCoord_lt p.2.1
          · rw [chordCoord_middle]
            exact p.2.2⟩ := fun p => by
      have hx := abs_chordCoord_lt p.2.1
      have hn : ‖(chordToPants p : ℂ)‖ = coordFactor (chordCoord p.1.1) := by
        show ‖(coordFactor _ : ℂ) * (p.1.2 : ℂ)‖ = _
        rw [norm_mul, Circle.norm_coe, mul_one, norm_real,
          Real.norm_of_nonneg (coordFactor_pos hx).le]
      refine Subtype.ext (Prod.ext ?_ (Circle.ext ?_))
      · show ((sectionCoord ‖(chordToPants p : ℂ)‖ : ℝ) : ℂ) * _ = _
        rw [hn, sectionCoord_coordFactor hx]
      · show (chordToPants p : ℂ) / (‖(chordToPants p : ℂ)‖ : ℂ) = _
        rw [hn]
        show (coordFactor _ : ℂ) * (p.1.2 : ℂ) / _ = _
        rw [mul_div_cancel_left₀ _ (ofReal_ne_zero.2 (coordFactor_pos hx).ne')]
    have hmem : ∀ (t : I) (p : ChordSpace),
        ‖(1 - (t : ℝ) : ℝ) * m p.1.1 + (t : ℝ) * p.1.1‖ < 1 ∧
          ¬(chordCoord ((1 - (t : ℝ) : ℝ) * m p.1.1 + (t : ℝ) * p.1.1) = 1 / 2 ∧ p.1.2 = 1) := by
      intro t p
      have ht0 := t.2.1
      have ht1 := t.2.2
      refine ⟨?_, fun h => p.2.2 ⟨?_, h.2⟩⟩
      · have hm : ‖m p.1.1‖ < 1 := by
          rw [norm_mul, norm_exp_ofReal_mul_I, norm_real, mul_one]
          exact abs_chordCoord_lt p.2.1
        generalize m p.1.1 = w at hm
        refine (norm_add_le _ _).trans_lt ?_
        rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_of_nonneg ht0,
          Real.norm_of_nonneg (by linarith)]
        rcases ht0.eq_or_lt with h | h
        · rw [← h]
          simpa using hm
        · nlinarith [p.2.1, mul_le_mul_of_nonneg_left hm.le (show 0 ≤ 1 - (t : ℝ) by linarith)]
      · refine Eq.trans ?_ h.1
        rw [chordCoord_combination, chordCoord_middle]
        ring
    refine ⟨{ toFun := fun q => ⟨((1 - (q.1 : ℝ) : ℝ) * m q.2.1.1 + (q.1 : ℝ) * q.2.1.1, q.2.1.2),
                hmem q.1 q.2⟩
              continuous_toFun := ?_
              map_zero_left := fun p => ?_
              map_one_left := fun p => ?_ }⟩
    · refine Continuous.subtype_mk ?_ _
      unfold m chordCoord
      fun_prop
    · rw [ContinuousMap.comp_apply, key]
      exact Subtype.ext (Prod.ext (by simp) rfl)
    · exact Subtype.ext (Prod.ext (by simp) rfl)

/-- The plane without `0` and `1` is path connected. -/
theorem pathConnectedSpace_pants : PathConnectedSpace ↥twicePuncturedPlane :=
  isPathConnected_iff_pathConnectedSpace.1
    ((Set.toFinite {(0 : ℂ), 1}).countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num))

/-- The complement of the chord is path connected. -/
theorem pathConnectedSpace_chordSpace : PathConnectedSpace ChordSpace := by
  have := pathConnectedSpace_pants
  refine ⟨⟨pantsToChord pantsBase⟩, fun p q => ?_⟩
  obtain ⟨H⟩ := chordHomotopyEquiv.left_inv
  have e : ∀ p, Joined (pantsToChord (chordToPants p)) p := fun p => ⟨H.evalAt p⟩
  exact ((e p).symm.trans ⟨(PathConnectedSpace.somePath (chordToPants p) (chordToPants q)).map
    pantsToChord.continuous⟩).trans (e q)

/-- The fundamental group of the complement of the chord is free of rank two. -/
theorem nonempty_freeGroup_mulEquiv (p : ChordSpace) :
    Nonempty (FreeGroup (Fin 2) ≃* FundamentalGroup ChordSpace p) := by
  obtain ⟨e, -⟩ := exists_mulEquiv_freeGroup_pantsLoop
  have := pathConnectedSpace_pants
  exact ⟨e.symm.trans ((FundamentalGroup.fundamentalGroupMulEquivOfPathConnected pantsBase _).trans
    (FundamentalGroup.mulEquivOfHomotopyEquiv chordHomotopyEquiv p).symm)⟩

/-- A loop which winds once round the chord is primitive: its second coordinate is
`exp (i Y)` with `|Y| < π`, and the sign of `Y` and, where it is zero, the side of the chord are
those of the point at angle `φ - 2π s` of a circle round the chord. -/
theorem isPrimitiveElement_of_meridian {x : ChordSpace} (γ : Path x x) (φ : ℝ) {Y : I → ℝ}
    (hYπ : ∀ s, |Y s| < π) (hγ : ∀ s, (γ s).1.2 = Circle.exp (Y s))
    (hsign : ∀ s, 0 ≤ Y s * Real.sin (φ - 2 * π * s))
    (hzero : ∀ s, Y s = 0 → Real.sin (φ - 2 * π * s) = 0)
    (hpos : ∀ s : I, Real.sin (φ - 2 * π * s) = 0 → 0 < Real.cos (φ - 2 * π * s) →
      chordCoord (γ s).1.1 < 1 / 2)
    (hneg : ∀ s : I, Real.sin (φ - 2 * π * s) = 0 → Real.cos (φ - 2 * π * s) < 0 →
      1 / 2 < chordCoord (γ s).1.1) :
    IsFreeGroup.IsPrimitiveElement
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) := by
  have hπ := Real.pi_pos
  let F : I × I → ℂ := fun q =>
    1 + (1 / 2 : ℂ) * exp ((π + 2 * π * q.2 - (1 - q.1) * φ : ℝ) * Complex.I)
  have hFmem : ∀ q, F q ∈ twicePuncturedPlane := fun q => by
    have := one_add_half_mul_mem (Circle.exp (π + 2 * π * q.2 - (1 - q.1) * φ))
    rwa [Circle.coe_exp] at this
  let G : I × I → ℂ := fun q =>
    ((1 - (q.1 : ℝ) : ℝ) : ℂ) * chordToPants (γ q.2) + (q.1 : ℝ) * F (0, q.2)
  have hGmem : ∀ q, G q ∈ twicePuncturedPlane := by
    rintro ⟨t, s⟩
    set ψ := φ - 2 * π * (s : ℝ) with hψ
    have hx := abs_chordCoord_lt (γ s).2.1
    have hρ := coordFactor_pos hx
    have eF : F (0, s) = 1 - (1 / 2 : ℂ) * exp ((-ψ : ℝ) * Complex.I) := by
      show 1 + (1 / 2 : ℂ) * exp (((π + 2 * π * s - (1 - (0 : ℝ)) * φ : ℝ) : ℂ) * Complex.I) = _
      rw [show π + 2 * π * (s : ℝ) - (1 - 0) * φ = -ψ + π by ring, ofReal_add, add_mul, exp_add,
        exp_pi_mul_I]
      ring
    have hFim : (F (0, s)).im = Real.sin ψ / 2 := by
      rw [eF, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, sub_im, one_im, im_ofReal_mul,
        exp_ofReal_mul_I_im, Real.sin_neg]
      ring
    have hFre : (F (0, s)).re = 1 - Real.cos ψ / 2 := by
      rw [eF, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, sub_re, one_re, re_ofReal_mul,
        exp_ofReal_mul_I_re, Real.cos_neg]
      ring
    have hval : (chordToPants (γ s) : ℂ) =
        coordFactor (chordCoord (γ s).1.1) * exp (Y s * Complex.I) := by
      show (coordFactor _ : ℂ) * ((γ s).1.2 : ℂ) = _
      rw [hγ, Circle.coe_exp]
    obtain ⟨hY0, hY1⟩ := abs_lt.1 (hYπ s)
    show ((1 - (t : ℝ) : ℝ) : ℂ) * chordToPants (γ s) + ((t : ℝ) : ℂ) * F (0, s) ∈ _
    rw [ofReal_sub, ofReal_one]
    refine Manifold3.TunnelOne.segment_mem_pants (chordToPants (γ s)).2 (hFmem _) ?_ ?_ t <;>
      rw [hval, im_ofReal_mul, exp_ofReal_mul_I_im, hFim]
    · rcases lt_trichotomy (Y s) 0 with h | h | h
      · have h1 := Real.sin_neg_of_neg_of_neg_pi_lt h hY0
        have h2 : Real.sin ψ ≤ 0 := by nlinarith [hsign s]
        nlinarith [mul_neg_of_pos_of_neg hρ h1]
      · simp [h]
      · have h1 := Real.sin_pos_of_pos_of_lt_pi h hY1
        have h2 : 0 ≤ Real.sin ψ := by nlinarith [hsign s]
        positivity
    · intro h1 h2
      rw [re_ofReal_mul, exp_ofReal_mul_I_re, hFre]
      have hY00 : Y s = 0 := by
        have := (mul_eq_zero.1 h1).resolve_left hρ.ne'
        rcases lt_trichotomy (Y s) 0 with h | h | h
        · exact absurd this (Real.sin_neg_of_neg_of_neg_pi_lt h hY0).ne
        · exact h
        · exact absurd this (Real.sin_pos_of_pos_of_lt_pi h hY1).ne'
      have hs0 := hzero s hY00
      rw [hY00, Real.cos_zero, mul_one]
      rcases Real.sin_eq_zero_iff_cos_eq.1 hs0 with hc | hc <;> rw [hc]
      · have := (coordFactor_lt_one_iff hx).2 (hpos s hs0 (by rw [hc]; norm_num))
        exact ⟨by nlinarith, by nlinarith⟩
      · have := (one_lt_coordFactor_iff hx).2 (hneg s hs0 (by rw [hc]; norm_num))
        exact ⟨by nlinarith, by nlinarith⟩
  let g := FundamentalGroup.map chordToPants x
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
  obtain ⟨ℓ₀, hℓ₀⟩ := FundamentalGroup.exists_circleMap (γ.map chordToPants.continuous)
  obtain ⟨ℓ₂, hℓ₂⟩ := FundamentalGroup.exists_circleMap pantsLoopOne
  have hFend : ∀ t, F (t, 0) = F (t, 1) := fun t => by
    show 1 + (1 / 2 : ℂ) * exp (((π + 2 * π * (0 : ℝ) - (1 - t) * φ : ℝ) : ℂ) * Complex.I) =
      1 + (1 / 2 : ℂ) * exp (((π + 2 * π * (1 : ℝ) - (1 - t) * φ : ℝ) : ℂ) * Complex.I)
    rw [show π + 2 * π * 1 - (1 - (t : ℝ)) * φ = (π + 2 * π * 0 - (1 - (t : ℝ)) * φ) + 2 * π by
      ring, ofReal_add (_ - _), add_mul, exp_add, ofReal_mul, ofReal_ofNat, exp_two_pi_mul_I,
      mul_one]
  obtain ⟨K, hK⟩ := FundamentalGroup.exists_cylinder_of_square
    (⟨fun q => ⟨F q, hFmem q⟩, by fun_prop⟩ : C(I × I, ↥twicePuncturedPlane))
    (fun t => Subtype.ext (hFend t))
  let ℓ₁ : C(Circle, ↥twicePuncturedPlane) :=
    K.comp (ContinuousMap.prodMk (ContinuousMap.const _ 0) (ContinuousMap.id _))
  have hℓ₁ : ∀ s : I, ℓ₁ (Circle.exp (2 * π * s)) = ⟨F (0, s), hFmem _⟩ := fun s => hK 0 s
  have h01 : ℓ₀.Homotopic ℓ₁ := by
    refine FundamentalGroup.homotopic_of_square
      ⟨fun q => ⟨G q, hGmem q⟩, ?_⟩ (fun t => Subtype.ext ?_) (fun s => ?_) (fun s => ?_)
    · refine Continuous.subtype_mk ?_ _
      have : Continuous fun q : I × I => (chordToPants (γ q.2) : ℂ) :=
        continuous_subtype_val.comp
          (chordToPants.continuous.comp (γ.continuous.comp continuous_snd))
      fun_prop
    · show G (t, 0) = G (t, 1)
      simp only [G, γ.source, γ.target, hFend 0]
    · rw [hℓ₀]
      exact Subtype.ext (by simp [G])
    · rw [hℓ₁]
      exact Subtype.ext (by simp [G])
  have h12 : ℓ₁.Homotopic ℓ₂ := by
    refine FundamentalGroup.homotopic_of_square
      ⟨fun q => ⟨F q, hFmem q⟩, by fun_prop⟩ (fun t => Subtype.ext (hFend t)) hℓ₁ fun s => ?_
    rw [hℓ₂]
    refine Subtype.ext ?_
    show 1 + (1 / 2 : ℂ) * (Circle.loop π 1 s : ℂ) =
      1 + (1 / 2 : ℂ) * exp (((π + 2 * π * s - (1 - (1 : ℝ)) * φ : ℝ) : ℂ) * Complex.I)
    simp [Circle.loop, Circle.coe_exp]
    ring_nf
    rw [exp_add, exp_pi_mul_I]
    ring
  have := pathConnectedSpace_pants
  let q := PathConnectedSpace.somePath pantsBase (chordToPants x)
  have hg : FundamentalGroup.RepresentsLoop g ℓ₂ :=
    (FundamentalGroup.representsLoop_fromPath (γ.map chordToPants.continuous) ℓ₀
      hℓ₀).of_homotopic (h01.trans h12)
  obtain ⟨c, hc⟩ := isConj_iff.1 (((FundamentalGroup.representsLoop_mulEquivOfPath_iff q).2
    (FundamentalGroup.representsLoop_fromPath pantsLoopOne ℓ₂ hℓ₂)).isConj hg)
  obtain ⟨e, -, he⟩ := exists_mulEquiv_freeGroup_pantsLoop
  let Φ := FundamentalGroup.mulEquivOfHomotopyEquiv chordHomotopyEquiv x
  refine ⟨Fin 2, (FreeGroupBasis.ofRepr e).map
    (((FundamentalGroup.fundamentalGroupMulEquivOfPath q).trans (MulAut.conj c)).trans Φ.symm),
    1, ?_⟩
  rw [FreeGroupBasis.map_apply]
  show Φ.symm (c * FundamentalGroup.fundamentalGroupMulEquivOfPath q _ * c⁻¹) = _
  rw [show (FreeGroupBasis.ofRepr e) 1 = FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk pantsLoopOne) from e.symm_apply_eq.2 he.symm, hc]
  exact (MulEquiv.symm_apply_eq _).2 rfl

end FarFloer.LensBerge
