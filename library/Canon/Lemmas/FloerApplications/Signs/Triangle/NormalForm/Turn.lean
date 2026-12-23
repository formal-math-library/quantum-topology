/-
Turns of the first coordinate on the triangle that are exact near the three corners.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Corner
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Setting
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Turns on the triangle

A real function on the triangle that is an integer on the three edges turns the first coordinate
without changing the boundary condition.  Two of them are used: one turns at the two ends and not
at the middle corner, the other at the middle corner and at the right end.  Near each corner both
are exactly zero or the first coordinate of that corner up to an integer, so that turning carries
static potentials to static ones and commutes with gluing.

## Main definitions

* `FarFloer.Signs.phaseField`, `FarFloer.Signs.phasePotential`: the turn by a function and the
  potential of a turned normal form.
* `FarFloer.Signs.sidePhase`, `FarFloer.Signs.middlePhase`: the two functions.

## Main results

* `FarFloer.Signs.sidePhase_tail`, `FarFloer.Signs.middlePhase_tail`: their values at the ends.
* `FarFloer.Signs.phases_cornerPoint`: their values at the middle corner.
-/

open scoped Topology
open Set Filter HeegaardFloer FloerAnalysis.Orientation
open FarFloer.ContactIndependence (cornerPoint cornerCoordinate exists_forall_norm_cornerPoint_lt
  cornerCoordinate_cornerPoint)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- Multiplication of the first coordinate by `exp (2 π i k φ)`. -/
def phaseField (φ : ℝ × ℝ → ℝ) (k : ℤ) (p : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  FloerAnalysis.TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) (φ p)

/-- The potential of the normal form read after `phaseField φ k`. -/
def phasePotential (φ : ℝ × ℝ → ℝ) (k : ℤ) (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (p : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (phaseField φ (-k) p).comp
    ((S p).comp (phaseField φ k p) + fderivWithin ℝ (phaseField φ k) strip p (1, 0) +
      (FloerAnalysis.Gauge.mulI d).comp (fderivWithin ℝ (phaseField φ k) strip p (0, 1)))

/-- A function that is one near the middle corner and zero away from it. -/
def cornerBump (p : ℝ × ℝ) : ℝ :=
  Real.smoothTransition (2 - 16 * (p.1 ^ 2 + p.2 ^ 2))

/-- The turn at the two ends: the first coordinate there and zero at the middle corner. -/
def sidePhase (p : ℝ × ℝ) : ℝ :=
  (1 - cornerBump p) * p.1

/-- The turn at the middle corner and at the right end: the first coordinates there less one, and
zero at the left end. -/
def middlePhase (p : ℝ × ℝ) : ℝ :=
  cornerBump p * ((cornerCoordinate p).1 - 1) +
    (1 - cornerBump p) * (Real.smoothTransition (4 * p.2) * (p.1 - 1))

/-- The bump vanishes off a square round the origin. -/
theorem cornerBump_eq_zero {p : ℝ × ℝ} (hp : (3 / 8 : ℝ) ≤ |p.1| ∨ (3 / 8 : ℝ) ≤ |p.2|) :
    cornerBump p = 0 :=
  Real.smoothTransition.zero_of_nonpos (by
    rcases hp with hp | hp <;>
      nlinarith [sq_abs p.1, sq_abs p.2, sq_nonneg p.1, sq_nonneg p.2])

/-- At the two ends the turn at the sides is the first coordinate. -/
theorem sidePhase_tail (s : ℝ) {t : ℝ} (ht : 1 ≤ |t|) : sidePhase (s, t) = s := by
  simp [sidePhase, cornerBump_eq_zero (p := (s, t)) (Or.inr (show (3 / 8 : ℝ) ≤ |t| by linarith))]

/-- At the left end the turn at the middle is zero, at the right end the first coordinate less
one. -/
theorem middlePhase_tail (s : ℝ) {t : ℝ} :
    (t ≤ -1 → middlePhase (s, t) = 0) ∧ (1 ≤ t → middlePhase (s, t) = s - 1) := by
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · simp [middlePhase, Real.smoothTransition.zero_of_nonpos (show 4 * t ≤ 0 by linarith),
      cornerBump_eq_zero (p := (s, t)) (Or.inr (show (3 / 8 : ℝ) ≤ |t| by linarith [neg_le_abs t]))]
  · simp [middlePhase, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 4 * t by linarith),
      cornerBump_eq_zero (p := (s, t)) (Or.inr (show (3 / 8 : ℝ) ≤ |t| by
        linarith [le_abs_self t]))]

/-- Early at the middle corner the turns are zero and the first coordinate there less one. -/
theorem phases_cornerPoint : ∃ R, 1 ≤ R ∧ ∀ q : ℝ × ℝ, q.1 ∈ Icc (0 : ℝ) 1 → q.2 ≤ -R →
    sidePhase (cornerPoint q) = 0 ∧ middlePhase (cornerPoint q) = q.1 - 1 := by
  obtain ⟨R₀, hR₀⟩ := exists_forall_norm_cornerPoint_lt (show (0 : ℝ) < 1 / 8 by norm_num)
  refine ⟨max R₀ 1, le_max_right _ _, fun q hs hq => ?_⟩
  have hn := hR₀ q (by linarith [le_max_left R₀ 1])
  have h1 : |(cornerPoint q).1| < 1 / 8 := (norm_fst_le _).trans_lt hn
  have h2 : |(cornerPoint q).2| < 1 / 8 := (norm_snd_le _).trans_lt hn
  have hb : cornerBump (cornerPoint q) = 1 := Real.smoothTransition.one_of_one_le (by
    nlinarith [sq_abs (cornerPoint q).1, sq_abs (cornerPoint q).2,
      abs_nonneg (cornerPoint q).1, abs_nonneg (cornerPoint q).2])
  exact ⟨by simp [sidePhase, hb], by
    simp [middlePhase, hb, cornerCoordinate_cornerPoint (show q.2 < 0 by
      linarith [le_max_right R₀ 1]) hs]⟩

end FarFloer.Signs
