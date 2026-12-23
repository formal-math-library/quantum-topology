/-
The smoothings of a crossing and the saddle between them.
-/
import Canon.Lemmas.BarNatan.ArcDrawing.Placing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# The smoothings of a crossing

The two smoothings of a crossing are hyperbolas in the disc, and the saddle is swept out by a family
of hyperbolas.

## Main results

* `RefinedNotions.isSmoothing_crossingCurve`: the hyperbolas are smoothings.
* `RefinedNotions.isCobordism_crossingSurface`, `RefinedNotions.isVertical_crossingSurface`: the saddle is
  a cobordism.
-/

open Set Metric BarNatan BarNatan.EmbeddedCob3 CylinderCobordism
open scoped ContDiff

noncomputable section

namespace RefinedNotions

/-- The marked points of a crossing lie on the two diagonals. -/
theorem range_markedPoint_four : range (markedPoint 4) = diagonalPoints := by
  have hsq : ∀ θ : ℝ, (Complex.exp (θ * Complex.I) ^ 2).re = Real.cos (2 * θ) := fun θ => by
    rw [← Complex.exp_nat_mul, ← Complex.exp_ofReal_mul_I_re]
    congr 2
    push_cast
    ring
  ext z
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨norm_markedPoint j, ?_⟩
    rw [markedPoint, hsq, Real.cos_eq_zero_iff]
    refine ⟨(j : ℤ) - 2, ?_⟩
    push_cast
    ring
  · rintro ⟨hz, h⟩
    have hz' : z = Complex.exp (z.arg * Complex.I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z, hz, Complex.ofReal_one, one_mul]
    rw [hz', hsq, Real.cos_eq_zero_iff] at h
    obtain ⟨m, hm⟩ := h
    have h1 := Complex.neg_pi_lt_arg z
    have h2 := Complex.arg_le_pi z
    have hπ := Real.pi_pos
    have hm1 : -2 ≤ m := by
      by_contra hlt
      have : (m : ℝ) ≤ -3 := by exact_mod_cast (by omega : m ≤ -3)
      nlinarith
    have hm2 : m ≤ 1 := by
      by_contra hlt
      have : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
      nlinarith
    refine ⟨⟨(m + 2).toNat, by omega⟩, ?_⟩
    have h3 : ((m + 2).toNat : ℝ) = m + 2 := by
      have : ((m + 2).toNat : ℤ) = m + 2 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [hz', markedPoint]
    congr 3
    rw [h3]
    push_cast
    linarith

/-- The parameter of a smoothing of a crossing. -/
theorem crossingParameter_eq_or (oddOver b : Bool) :
    crossingParameter oddOver b = 1 / 2 ∨ crossingParameter oddOver b = -1 / 2 := by
  rw [crossingParameter]
  split_ifs <;> simp

/-- **The curve of a smoothing of a crossing** is a smoothing. -/
theorem isSmoothing_crossingCurve (oddOver b : Bool) :
    IsSmoothing (range (markedPoint 4)) (crossingCurve oddOver b) := by
  rw [range_markedPoint_four]
  refine isSmoothing_hyperbola ?_ ?_ <;>
    rcases crossingParameter_eq_or oddOver b with h | h <;> rw [h] <;> norm_num [abs_lt]

/-! ### The surface between two smoothings -/

/-- The parameters of the levels of the surface between two smoothings of a crossing. -/
def crossingLevel (oddOver b b' : Bool) (t : ℝ) : ℝ :=
  AffineMap.lineMap (crossingParameter oddOver b') (crossingParameter oddOver b)
    (Real.smoothTransition (2 * t - 1 / 2))

/-- The parameters in terms of the smooth step. -/
theorem crossingLevel_eq (oddOver b b' : Bool) (t : ℝ) :
    crossingLevel oddOver b b' t = Real.smoothTransition (2 * t - 1 / 2) *
      (crossingParameter oddOver b - crossingParameter oddOver b') +
        crossingParameter oddOver b' := by
  rw [crossingLevel, AffineMap.lineMap_apply_ring']

/-- The parameters are smooth. -/
theorem contDiff_crossingLevel (oddOver b b' : Bool) :
    ContDiff ℝ ∞ (crossingLevel oddOver b b') := by
  have : crossingLevel oddOver b b' = _ := funext (crossingLevel_eq oddOver b b')
  rw [this]
  exact ((Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub
    contDiff_const)).mul contDiff_const).add contDiff_const

/-- The lower quarter of the surface is a curtain. -/
theorem crossingLevel_of_le (oddOver b b' : Bool) {t : ℝ} (ht : t ≤ 1 / 4) :
    crossingLevel oddOver b b' t = crossingParameter oddOver b' := by
  rw [crossingLevel_eq, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- The upper quarter of the surface is a curtain. -/
theorem crossingLevel_of_ge (oddOver b b' : Bool) {t : ℝ} (ht : 3 / 4 ≤ t) :
    crossingLevel oddOver b b' t = crossingParameter oddOver b := by
  rw [crossingLevel_eq, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- All levels are hyperbolas. -/
theorem abs_crossingLevel_lt (oddOver b b' : Bool) (t : ℝ) :
    |crossingLevel oddOver b b' t| < 1 := by
  have h0 := Real.smoothTransition.nonneg (2 * t - 1 / 2)
  have h1 := Real.smoothTransition.le_one (2 * t - 1 / 2)
  rw [crossingLevel_eq, abs_lt]
  rcases crossingParameter_eq_or oddOver b with h | h <;>
    rcases crossingParameter_eq_or oddOver b' with h' | h' <;> rw [h, h'] <;> constructor <;>
      linarith

/-- The surface has one singular level at most. -/
theorem deriv_crossingLevel_ne_zero (oddOver b b' : Bool) {t : ℝ}
    (ht : crossingLevel oddOver b b' t = 0) :
    t ∈ Ioo (0 : ℝ) 1 ∧ deriv (crossingLevel oddOver b b') t ≠ 0 := by
  have hs : ∀ b, crossingParameter oddOver b ≠ 0 := fun b => by
    rcases crossingParameter_eq_or oddOver b with h | h <;> rw [h] <;> norm_num
  have h0 : 1 / 4 < t := lt_of_not_ge fun h => hs b' (crossingLevel_of_le oddOver b b' h ▸ ht)
  have h1 : t < 3 / 4 := lt_of_not_ge fun h => hs b (crossingLevel_of_ge oddOver b b' h ▸ ht)
  have hd := FloerTheory.BorderedUniqueness.Lower.deriv_smoothTransition_pos
    (t := 2 * t - 1 / 2) (by linarith) (by linarith)
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  have h2 : HasDerivAt (fun t : ℝ => 2 * t - 1 / 2) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul 2).sub_const (1 / 2)
  have h3 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (2 * t - 1 / 2))
      (2 * t - 1 / 2) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
  have h4 := ((h3.comp t h2).mul_const
    (crossingParameter oddOver b - crossingParameter oddOver b')).add_const
      (crossingParameter oddOver b')
  have h5 : deriv (crossingLevel oddOver b b') t = _ :=
    (h4.congr_of_eventuallyEq (Filter.Eventually.of_forall (crossingLevel_eq oddOver b b'))).deriv
  rw [h5]
  have hne : crossingParameter oddOver b - crossingParameter oddOver b' ≠ 0 := fun h => by
    rw [crossingLevel_eq, h, mul_zero, zero_add] at ht
    exact hs b' ht
  exact mul_ne_zero (mul_ne_zero hd.ne' two_ne_zero) hne

/-- The levels of the surface near its ends. -/
theorem mem_crossingSurface_iff (oddOver b b' : Bool) {z : ℂ} {t : ℝ} {e : Bool}
    (h : crossingLevel oddOver b b' t = crossingParameter oddOver e) (ht : t ∈ Icc (0 : ℝ) 1) :
    (z, t) ∈ crossingSurface oddOver b b' ↔ z ∈ crossingCurve oddOver e := by
  rw [crossingCurve, ← h]
  exact and_iff_left ht

/-- **The surface between two smoothings of a crossing** is a cobordism. -/
theorem isCobordism_crossingSurface (oddOver b b' : Bool) :
    IsCobordism (range (markedPoint 4)) (crossingCurve oddOver b') (crossingCurve oddOver b)
      (crossingSurface oddOver b b') := by
  have h := isCobordism_saddleSurface (contDiff_crossingLevel oddOver b b')
    (abs_crossingLevel_lt oddOver b b') fun t _ => deriv_crossingLevel_ne_zero oddOver b b'
  rwa [crossingLevel_of_le _ _ _ (by norm_num), crossingLevel_of_ge _ _ _ (by norm_num),
    ← range_markedPoint_four] at h

/-- The surface is vertical near the two discs. -/
theorem isVertical_crossingSurface (oddOver b b' : Bool) :
    IsVertical (crossingSurface oddOver b b') :=
  isVertical_saddleSurface (c := crossingLevel oddOver b b') (ε := 1 / 4) (by norm_num)
    (fun t ht => by rw [crossingLevel_of_le _ _ _ ht.2.le, crossingLevel_of_le _ _ _ (by norm_num)])
    fun t ht => by
      rw [crossingLevel_of_ge _ _ _ (by linarith [ht.1]), crossingLevel_of_ge _ _ _ (by norm_num)]

/-- Between equal smoothings the surface is a curtain. -/
theorem crossingSurface_self (oddOver b : Bool) :
    crossingSurface oddOver b b = curtain (crossingCurve oddOver b) := by
  have h : ∀ t, crossingLevel oddOver b b t = crossingParameter oddOver b := fun t => by
    rw [crossingLevel_eq]
    ring
  ext ⟨z, t⟩
  constructor
  · intro hq
    exact ⟨(mem_crossingSurface_iff _ _ _ (h t) hq.2).1 hq, hq.2⟩
  · rintro ⟨hz, ht⟩
    exact (mem_crossingSurface_iff _ _ _ (h t) ht).2 hz

end RefinedNotions
