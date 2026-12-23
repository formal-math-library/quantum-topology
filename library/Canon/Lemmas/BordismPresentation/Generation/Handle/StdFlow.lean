/-
The normalised gradient flow of a difference of two squares.
-/
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The standard flow of a handle

On a product `U × V` of real normed spaces, meant to be euclidean, the quadratic form
`‖y‖² - ‖x‖²` has the normalised gradient `(-x, y) / (2 (‖x‖² + ‖y‖²))`, along which it increases
at unit speed and `‖x‖ ‖y‖` is constant.  Its integral curves are written down explicitly.

## Main definitions

* `BordismPresentation.Handle.quad`, `BordismPresentation.Handle.sqNorm`: `‖y‖² - ‖x‖²` and
  `‖x‖² + ‖y‖²`.
* `BordismPresentation.Handle.stdField`: the normalised gradient.
* `BordismPresentation.Handle.stdCurve`: its integral curves.
* `BordismPresentation.Handle.IsLive`: the times at which an integral curve has not reached the
  origin.

## Main results

* `BordismPresentation.Handle.hasDerivAt_stdCurve`: the differential equation.
* `BordismPresentation.Handle.quad_stdCurve`, `BordismPresentation.Handle.norm_mul_norm_stdCurve`:
  the two quantities along a curve.
-/

open Set

noncomputable section

namespace BordismPresentation.Handle

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The quadratic form `‖y‖² - ‖x‖²` of a handle. -/
def quad (z : U × V) : ℝ :=
  ‖z.2‖ ^ 2 - ‖z.1‖ ^ 2

/-- The square `‖x‖² + ‖y‖²` of the euclidean length of a point of a product. -/
def sqNorm (z : U × V) : ℝ :=
  ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2

/-- The gradient of `‖y‖² - ‖x‖²` divided by the square of its length. -/
def stdField (z : U × V) : U × V :=
  (2 * sqNorm z)⁻¹ • (-z.1, z.2)

/-- The root `√(t² + 4 ‖x‖² ‖y‖²)`, the value of `‖x‖² + ‖y‖²` where the form takes the value
`t` on the curve through `z = (x, y)`. -/
def stdRoot (z : U × V) (t : ℝ) : ℝ :=
  √(t ^ 2 + 4 * (‖z.1‖ ^ 2 * ‖z.2‖ ^ 2))

/-- The integral curve of the standard field through `z` at time `0`. -/
def stdCurve (z : U × V) (s : ℝ) : U × V :=
  (√((stdRoot z (quad z + s) - (quad z + s)) / (2 * ‖z.1‖ ^ 2)) • z.1,
    √((stdRoot z (quad z + s) + (quad z + s)) / (2 * ‖z.2‖ ^ 2)) • z.2)

/-- The curve through `z` has not met the origin at time `s`: a point of the axis `x = 0` lives
while the form is positive, a point of the axis `y = 0` while it is negative. -/
def IsLive (z : U × V) (s : ℝ) : Prop :=
  (z.1 = 0 → 0 < quad z + s) ∧ (z.2 = 0 → quad z + s < 0)

variable (z : U × V)

omit [NormedSpace ℝ U] [NormedSpace ℝ V] in
/-- The square of the length is not negative. -/
theorem sqNorm_nonneg : 0 ≤ sqNorm z := by
  unfold sqNorm; positivity

omit [NormedSpace ℝ U] [NormedSpace ℝ V] in
/-- The square of the length vanishes at the origin alone. -/
theorem sqNorm_eq_zero_iff : sqNorm z = 0 ↔ z = 0 := by
  unfold sqNorm
  rw [add_eq_zero_iff_of_nonneg (by positivity) (by positivity), Prod.ext_iff]
  simp

omit [NormedSpace ℝ U] [NormedSpace ℝ V] in
/-- The square of the length is at most the absolute value of the form plus twice the product of
the lengths of the coordinates. -/
theorem sqNorm_le : sqNorm z ≤ |quad z| + 2 * (‖z.1‖ * ‖z.2‖) := by
  unfold sqNorm quad
  rcases le_total ‖z.1‖ ‖z.2‖ with h | h
  · have h2 : ‖z.1‖ ^ 2 ≤ ‖z.1‖ * ‖z.2‖ := by nlinarith [norm_nonneg z.1]
    linarith [le_abs_self (‖z.2‖ ^ 2 - ‖z.1‖ ^ 2)]
  · have h2 : ‖z.2‖ ^ 2 ≤ ‖z.1‖ * ‖z.2‖ := by nlinarith [norm_nonneg z.2]
    linarith [neg_le_abs (‖z.2‖ ^ 2 - ‖z.1‖ ^ 2)]

omit [NormedSpace ℝ U] [NormedSpace ℝ V] in
/-- The root at the value of the form at `z` is the square of the length of `z`. -/
theorem stdRoot_quad : stdRoot z (quad z) = sqNorm z := by
  rw [stdRoot, ← Real.sqrt_sq (sqNorm_nonneg z)]
  congr 1
  unfold quad sqNorm
  ring

/-- The curve starts at its point. -/
@[simp]
theorem stdCurve_zero : stdCurve z 0 = z := by
  rw [stdCurve, add_zero, stdRoot_quad]
  have e1 : sqNorm z - quad z = 2 * ‖z.1‖ ^ 2 := by unfold sqNorm quad; ring
  have e2 : sqNorm z + quad z = 2 * ‖z.2‖ ^ 2 := by unfold sqNorm quad; ring
  rw [e1, e2]
  refine Prod.ext ?_ ?_
  · by_cases h : z.1 = 0
    · simp [h]
    · simp [div_self (show (2 : ℝ) * ‖z.1‖ ^ 2 ≠ 0 by positivity)]
  · by_cases h : z.2 = 0
    · simp [h]
    · simp [div_self (show (2 : ℝ) * ‖z.2‖ ^ 2 ≠ 0 by positivity)]

/-- The curves are continuous in time. -/
theorem continuous_stdCurve : Continuous (stdCurve z) := by
  unfold stdCurve stdRoot
  fun_prop

variable {z}

omit [NormedSpace ℝ U] [NormedSpace ℝ V] in
/-- A point other than the origin is live at time zero. -/
theorem isLive_zero (hz : z ≠ 0) : IsLive z 0 := by
  constructor <;> intro h <;> rw [add_zero]
  · have : z.2 ≠ 0 := fun h' => hz (Prod.ext h h')
    have h' : (0 : ℝ) < ‖z.2‖ := norm_pos_iff.2 this
    simp only [quad, h, norm_zero]
    nlinarith
  · have : z.1 ≠ 0 := fun h' => hz (Prod.ext h' h)
    have h' : (0 : ℝ) < ‖z.1‖ := norm_pos_iff.2 this
    simp only [quad, h, norm_zero]
    nlinarith

omit [NormedSpace ℝ U] [NormedSpace ℝ V] in
/-- The live times form an interval. -/
theorem IsLive.mem_Icc {r s t : ℝ} (hr : IsLive z r) (ht : IsLive z t) (hs : s ∈ Icc r t) :
    IsLive z s :=
  ⟨fun h => (hr.1 h).trans_le (by linarith [hs.1]),
    fun h => lt_of_le_of_lt (by linarith [hs.2]) (ht.2 h)⟩

variable {s : ℝ}

omit [NormedSpace ℝ U] [NormedSpace ℝ V] in
/-- The root is positive at live times. -/
theorem IsLive.stdRoot_pos (h : IsLive z s) : 0 < stdRoot z (quad z + s) := by
  refine Real.sqrt_pos.2 ?_
  by_cases h1 : z.1 = 0
  · have := h.1 h1
    positivity
  by_cases h2 : z.2 = 0
  · have := h.2 h2
    have h3 : 0 < (quad z + s) ^ 2 := by nlinarith
    positivity
  have : (0 : ℝ) < ‖z.1‖ ^ 2 * ‖z.2‖ ^ 2 := by positivity
  nlinarith [sq_nonneg (quad z + s)]

omit [NormedSpace ℝ U] [NormedSpace ℝ V] in
/-- The first square along a live curve is positive off the axis `x = 0`. -/
theorem IsLive.stdRoot_sub_pos (h : IsLive z s) (h1 : z.1 ≠ 0) :
    0 < stdRoot z (quad z + s) - (quad z + s) := by
  by_cases h2 : z.2 = 0
  · linarith [h.2 h2, h.stdRoot_pos]
  have hlt : (quad z + s) ^ 2 < (quad z + s) ^ 2 + 4 * (‖z.1‖ ^ 2 * ‖z.2‖ ^ 2) := by
    have : (0 : ℝ) < ‖z.1‖ ^ 2 * ‖z.2‖ ^ 2 := by positivity
    linarith
  have := Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  rw [Real.sqrt_sq_eq_abs] at this
  rw [stdRoot]
  linarith [le_abs_self (quad z + s)]

omit [NormedSpace ℝ U] [NormedSpace ℝ V] in
/-- The second square along a live curve is positive off the axis `y = 0`. -/
theorem IsLive.stdRoot_add_pos (h : IsLive z s) (h2 : z.2 ≠ 0) :
    0 < stdRoot z (quad z + s) + (quad z + s) := by
  by_cases h1 : z.1 = 0
  · linarith [h.1 h1, h.stdRoot_pos]
  have hlt : (quad z + s) ^ 2 < (quad z + s) ^ 2 + 4 * (‖z.1‖ ^ 2 * ‖z.2‖ ^ 2) := by
    have : (0 : ℝ) < ‖z.1‖ ^ 2 * ‖z.2‖ ^ 2 := by positivity
    linarith
  have := Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  rw [Real.sqrt_sq_eq_abs] at this
  rw [stdRoot]
  linarith [neg_le_abs (quad z + s)]

/-- The squares of the lengths of the two coordinates along a live curve. -/
theorem norm_sq_stdCurve (h : IsLive z s) :
    ‖(stdCurve z s).1‖ ^ 2 = (stdRoot z (quad z + s) - (quad z + s)) / 2 ∧
      ‖(stdCurve z s).2‖ ^ 2 = (stdRoot z (quad z + s) + (quad z + s)) / 2 := by
  constructor
  · simp only [stdCurve, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    by_cases h1 : z.1 = 0
    · have : stdRoot z (quad z + s) = quad z + s := by
        simp [stdRoot, h1, Real.sqrt_sq (h.1 h1).le]
      simp [h1, this]
    · have hp : (0 : ℝ) < ‖z.1‖ := norm_pos_iff.2 h1
      rw [Real.sq_sqrt (by have := h.stdRoot_sub_pos h1; positivity)]
      field_simp
  · simp only [stdCurve, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    by_cases h2 : z.2 = 0
    · have : stdRoot z (quad z + s) = -(quad z + s) := by
        simp [stdRoot, h2, Real.sqrt_sq_eq_abs, abs_of_neg (h.2 h2)]
      simp [h2, this]
    · have hp : (0 : ℝ) < ‖z.2‖ := norm_pos_iff.2 h2
      rw [Real.sq_sqrt (by have := h.stdRoot_add_pos h2; positivity)]
      field_simp

/-- The form increases at unit speed along a live curve. -/
theorem quad_stdCurve (h : IsLive z s) : quad (stdCurve z s) = quad z + s := by
  obtain ⟨e1, e2⟩ := norm_sq_stdCurve h
  rw [quad, e1, e2]
  ring

/-- The square of the length along a live curve. -/
theorem sqNorm_stdCurve (h : IsLive z s) : sqNorm (stdCurve z s) = stdRoot z (quad z + s) := by
  obtain ⟨e1, e2⟩ := norm_sq_stdCurve h
  rw [sqNorm, e1, e2]
  ring

/-- A live curve does not meet the origin. -/
theorem stdCurve_ne_zero (h : IsLive z s) : stdCurve z s ≠ 0 := fun e => by
  have := sqNorm_stdCurve h
  rw [e, (sqNorm_eq_zero_iff 0).2 rfl] at this
  exact h.stdRoot_pos.ne this

/-- The product of the lengths of the coordinates is constant along a live curve. -/
theorem norm_mul_norm_stdCurve (h : IsLive z s) :
    ‖(stdCurve z s).1‖ * ‖(stdCurve z s).2‖ = ‖z.1‖ * ‖z.2‖ := by
  obtain ⟨e1, e2⟩ := norm_sq_stdCurve h
  have hroot : stdRoot z (quad z + s) ^ 2 =
      (quad z + s) ^ 2 + 4 * (‖z.1‖ ^ 2 * ‖z.2‖ ^ 2) := Real.sq_sqrt (by positivity)
  refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
  rw [mul_pow, e1, e2, mul_pow]
  linarith

/-- The curves solve the differential equation of the standard field at live times. -/
theorem hasDerivAt_stdCurve (h : IsLive z s) :
    HasDerivAt (stdCurve z) (stdField (stdCurve z s)) s := by
  have hR : 0 < stdRoot z (quad z + s) := h.stdRoot_pos
  have hroot : stdRoot z (quad z + s) ^ 2 =
      (quad z + s) ^ 2 + 4 * (‖z.1‖ ^ 2 * ‖z.2‖ ^ 2) := Real.sq_sqrt (by positivity)
  have hD : HasDerivAt (fun u => stdRoot z (quad z + u))
      ((quad z + s) / stdRoot z (quad z + s)) s := by
    have h0 : HasDerivAt (fun u => quad z + u) 1 s := (hasDerivAt_id s).const_add _
    have h1 := (h0.pow 2).add_const (4 * (‖z.1‖ ^ 2 * ‖z.2‖ ^ 2))
    have h2 := HasDerivAt.sqrt h1 (by simp only [Pi.pow_apply]; nlinarith)
    refine h2.congr_deriv ?_
    simp only [Pi.pow_apply, stdRoot]
    field_simp
    ring
  have hu : HasDerivAt (fun u => quad z + u) 1 s := (hasDerivAt_id s).const_add _
  refine HasDerivAt.congr_deriv
    (f' := ((-(√((stdRoot z (quad z + s) - (quad z + s)) / (2 * ‖z.1‖ ^ 2))) /
        (2 * stdRoot z (quad z + s))) • z.1,
      (√((stdRoot z (quad z + s) + (quad z + s)) / (2 * ‖z.2‖ ^ 2)) /
        (2 * stdRoot z (quad z + s))) • z.2)) ?_ ?_
  · refine HasDerivAt.prodMk ?_ ?_
    · by_cases h1 : z.1 = 0
      · simp only [h1, smul_zero]
        exact hasDerivAt_const s 0
      refine HasDerivAt.smul_const ?_ z.1
      have hA : 0 < (stdRoot z (quad z + s) - (quad z + s)) / (2 * ‖z.1‖ ^ 2) := by
        have := h.stdRoot_sub_pos h1
        positivity
      have := HasDerivAt.sqrt (HasDerivAt.div_const (HasDerivAt.sub hD hu) (2 * ‖z.1‖ ^ 2)) hA.ne'
      refine this.congr_deriv ?_
      simp only [Pi.sub_apply]
      generalize ha : stdRoot z (quad z + s) - (quad z + s) = A at hA ⊢
      have hA' := Real.sq_sqrt hA.le
      have hn : (0 : ℝ) < ‖z.1‖ := norm_pos_iff.2 h1
      field_simp at hA' ⊢
      rw [← ha] at hA' ⊢
      linarith
    · by_cases h2 : z.2 = 0
      · simp only [h2, smul_zero]
        exact hasDerivAt_const s 0
      refine HasDerivAt.smul_const ?_ z.2
      have hB : 0 < (stdRoot z (quad z + s) + (quad z + s)) / (2 * ‖z.2‖ ^ 2) := by
        have := h.stdRoot_add_pos h2
        positivity
      have := HasDerivAt.sqrt (HasDerivAt.div_const (HasDerivAt.add hD hu) (2 * ‖z.2‖ ^ 2)) hB.ne'
      refine this.congr_deriv ?_
      simp only [Pi.add_apply]
      generalize hb : stdRoot z (quad z + s) + (quad z + s) = B at hB ⊢
      have hB' := Real.sq_sqrt hB.le
      have hn : (0 : ℝ) < ‖z.2‖ := norm_pos_iff.2 h2
      field_simp at hB' ⊢
      rw [← hb] at hB' ⊢
      linarith
  · rw [stdField, sqNorm_stdCurve h]
    simp only [stdCurve, Prod.smul_mk, smul_smul, ← neg_smul]
    refine Prod.ext ?_ ?_ <;> congr 1 <;> field_simp

end BordismPresentation.Handle
