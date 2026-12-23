/-
The room for a ring around the squeezed annulus.
-/
import Canon.Lemmas.BareCurves.Tube.Squeeze
import Canon.Lemmas.Homfly.Satellite.TubeExistence

/-!
# Room for a ring

The squeeze `BareCurves.squeeze l` fixes the middle circle of the thickened annulus, and leaves room
for a ring.

## Main definitions

* `BareCurves.ringRoom l`: the points which the squeezed annulus does not meet.

## Main results

* `BareCurves.squeeze_core`, `BareCurves.fderiv_squeeze_core`: the squeeze along the middle circle.
* `BareCurves.isOpen_ringRoom`, `BareCurves.squeeze_notMem_ringRoom`: the room for the ring.
-/

noncomputable section

namespace BareCurves

open Homfly hiding thickening
open Homfly.Annulus Set SkeinCount
open Braid.ClosedBraid (cyl)
open scoped ContDiff

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The map `x ↦ x / √(1 + x ^ 2)`. -/
def unitSlope (x : ℝ) : ℝ :=
  x / √(1 + x ^ 2)

/-- Its derivative is positive. -/
theorem hasDerivAt_unitSlope (x : ℝ) :
    HasDerivAt unitSlope ((1 + x ^ 2)⁻¹ * (√(1 + x ^ 2))⁻¹) x :=
  (hasDerivAt_div_sqrt x).congr_deriv (mul_inv _ _)

/-- The map is smooth. -/
theorem contDiff_unitSlope : ContDiff ℝ ∞ unitSlope :=
  contDiff_div_sqrt

/-- Its square. -/
theorem unitSlope_sq (x : ℝ) : unitSlope x ^ 2 = x ^ 2 / (1 + x ^ 2) := by
  rw [unitSlope, div_pow, Real.sq_sqrt (by positivity)]

/-- The distance of the squeezed point from the axis. -/
def squeezeDist (l r : ℝ) : ℝ :=
  (3 + unitSlope (l * (2 * r - 3))) / 2

/-- The distance of the squeezed point lies between `1` and `2`. -/
theorem squeezeDist_mem (l r : ℝ) : squeezeDist l r ∈ Ioo (1 : ℝ) 2 := by
  have h := unitSlope_sq (l * (2 * r - 3))
  have h1 : (l * (2 * r - 3)) ^ 2 / (1 + (l * (2 * r - 3)) ^ 2) < 1 :=
    (div_lt_one (by positivity)).2 (by linarith)
  have h2 := abs_lt.1 (sq_lt_one_iff_abs_lt_one _ |>.1 (h ▸ h1))
  constructor <;> unfold squeezeDist <;> linarith [h2.1, h2.2]

/-- The squeeze keeps the angle about the axis. -/
theorem squeeze_apply (l : ℝ) (p : R3) :
    squeeze l p = !₂[squeezeDist l (axisDist p) / axisDist p * p 0,
      squeezeDist l (axisDist p) / axisDist p * p 1, l * unitSlope (p 2)] := by
  have hn : ‖shadow p‖ = axisDist p := by rw [norm_shadow, axisDist, sq, sq]
  simp only [squeeze, squeezeDist, unitSlope, hn, div_div, mul_div_assoc]
  rfl

/-- The distance of the squeezed point from the axis. -/
theorem axisDist_squeeze (l : ℝ) {p : R3} (hp : 0 < axisDist p) :
    axisDist (squeeze l p) = squeezeDist l (axisDist p) := by
  rw [axisDist, show squeeze l p 0 * squeeze l p 0 + squeeze l p 1 * squeeze l p 1 =
    squeezeDist l (axisDist p) * squeezeDist l (axisDist p) by
      simp [squeeze_apply]
      field_simp
      linear_combination -squeezeDist l (axisDist p) ^ 2 * axisDist_mul_self p,
    Real.sqrt_mul_self (zero_lt_one.trans (squeezeDist_mem l _).1).le]

/-- The squeeze in cylindrical coordinates. -/
theorem squeeze_cyl (l : ℝ) {r : ℝ} (hr : 0 < r) (h θ : ℝ) :
    squeeze l (cyl (r, h) θ) = cyl (squeezeDist l r, l * unitSlope h) θ := by
  rw [squeeze_apply, axisDist_cyl hr.le]
  ext i
  fin_cases i <;> simp [cyl] <;> field_simp

/-- The squeeze fixes the middle circle. -/
theorem squeeze_core (l θ : ℝ) : squeeze l (cyl (3 / 2, 0) θ) = cyl (3 / 2, 0) θ := by
  rw [squeeze_cyl l (by norm_num), squeezeDist]
  norm_num [unitSlope]

/-- Along the middle circle the vertical vector keeps its direction. -/
theorem fderiv_squeeze_core {l : ℝ} (hl : 0 < l) (θ : ℝ) :
    fderiv ℝ (squeeze l) (cyl (3 / 2, 0) θ) vertical = l • vertical := by
  have hG := ((isEmbeddingFamily_squeeze hl).differentiableAt 0 (mem_thickening_core θ)).hasFDerivAt
  have hc : HasDerivAt (fun s => cyl (3 / 2, s) θ) vertical 0 := by
    refine hasDerivAt_of_coord fun i => ?_
    fin_cases i <;> simp [cyl, vertical]
    exacts [hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_id' _]
  have hQ : HasDerivAt (fun s => cyl (squeezeDist l (3 / 2), l * unitSlope s) θ)
      (l • vertical) 0 := by
    refine hasDerivAt_of_coord fun i => ?_
    fin_cases i <;> simp [cyl, vertical]
    exacts [hasDerivAt_const _ _, hasDerivAt_const _ _,
      by simpa using (hasDerivAt_unitSlope 0).const_mul l]
  have h1 := hG.comp_hasDerivAt (0 : ℝ) hc
  exact h1.unique (hQ.congr_of_eventuallyEq
    (.of_forall fun s => squeeze_cyl l (show (0 : ℝ) < 3 / 2 by norm_num) s θ))

/-- The part of the thickened annulus outside the image of the squeeze, where a ring finds
room. -/
def ringRoom (l : ℝ) : Set R3 :=
  {p | p ∈ Homfly.thickening region ∧ 2 * l ^ 2 * (1 - (2 * axisDist p - 3) ^ 2) <
    (2 * axisDist p - 3) ^ 2 + p 2 ^ 2 * (1 - (2 * axisDist p - 3) ^ 2)}

/-- The room for the ring is open. -/
theorem isOpen_ringRoom (l : ℝ) : IsOpen (ringRoom l) := by
  have hd : Continuous axisDist := show Continuous fun p : R3 =>
    Real.sqrt (p 0 * p 0 + p 1 * p 1) by fun_prop
  have h1 : Continuous fun p : R3 => 2 * l ^ 2 * (1 - (2 * axisDist p - 3) ^ 2) := by fun_prop
  have h2 : Continuous fun p : R3 =>
    (2 * axisDist p - 3) ^ 2 + p 2 ^ 2 * (1 - (2 * axisDist p - 3) ^ 2) := by fun_prop
  exact (isOpen_thickening region).inter (isOpen_lt h1 h2)

/-- The squeezed points leave the room for the ring. -/
theorem squeeze_notMem_ringRoom {l : ℝ} {p : R3} (hp : p ∈ Homfly.thickening region) :
    squeeze l p ∉ ringRoom l := by
  rintro ⟨-, h⟩
  obtain ⟨h1, h2⟩ := mem_thickening_region_axisDist.1 hp
  rw [axisDist_squeeze l (by linarith), show squeeze l p 2 = l * unitSlope (p 2) by
      rw [squeeze_apply]; rfl, mul_pow, unitSlope_sq, squeezeDist,
    show 2 * ((3 + unitSlope (l * (2 * axisDist p - 3))) / 2) - 3 =
      unitSlope (l * (2 * axisDist p - 3)) by ring, unitSlope_sq] at h
  have h3 : (2 * axisDist p - 3) ^ 2 ≤ 1 := by nlinarith
  have h4 : (l * (2 * axisDist p - 3)) ^ 2 ≤ l ^ 2 := by
    rw [mul_pow]
    nlinarith [sq_nonneg l]
  have h5 : l ^ 2 * (p 2 ^ 2 / (1 + p 2 ^ 2)) ≤ l ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg l) ((div_le_one (by positivity)).2 (by linarith))
  have h6 : 0 < 1 + (l * (2 * axisDist p - 3)) ^ 2 := by positivity
  generalize (l * (2 * axisDist p - 3)) ^ 2 = x at *
  generalize l ^ 2 * (p 2 ^ 2 / (1 + p 2 ^ 2)) = y at *
  rw [show 1 - x / (1 + x) = 1 / (1 + x) by field_simp; ring, mul_one_div, mul_one_div, ← add_div,
    div_lt_div_iff_of_pos_right h6] at h
  linarith

end BareCurves
