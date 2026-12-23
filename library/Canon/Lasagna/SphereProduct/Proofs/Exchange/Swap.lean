/-
Motions of a solid torus that exchange its parallels at the places `1/2` and `2/3`.
-/
import Canon.Lasagna.SphereProduct.Proofs.Exchange.Slides

/-!
# Exchanging two parallels

The half turn about `7/12` exchanges the places `1/2` and `2/3` of the disc.  With half turns of
small discs about these places before it, it is a translation near each of them.

## Main definitions and results

* `Knot.spins`: the half turns of the small discs.
* `Knot.slide_spins_of_near`: followed by the half turn of the disc, they are a translation near
  each place.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- The half turns of two small discs about the places. -/
def spins (s : ℝ) (x : ℝ × ℂ) : ℝ × ℂ := spin (1 / 2) s (spin (2 / 3) s x)

/-- The half turns run back. -/
def unspins (s : ℝ) (x : ℝ × ℂ) : ℝ × ℂ := spin (2 / 3) (-s) (spin (1 / 2) (-s) x)

/-- They are inverse to the half turns. -/
theorem unspins_spins (s : ℝ) (x : ℝ × ℂ) : unspins s (spins s x) = x := by
  rw [unspins, spins, spin_neg_spin, spin_neg_spin]

/-- The inverse from the other side. -/
theorem spins_unspins (s : ℝ) (x : ℝ × ℂ) : spins s (unspins s x) = x := by
  have h := fun p x => spin_neg_spin p (-s) x
  simp only [neg_neg] at h
  rw [unspins, spins, h, h]

/-- The half turns begin at the identity. -/
theorem spins_zero (x : ℝ × ℂ) : spins 0 x = x := by
  rw [spins, spin_zero, spin_zero]

/-- The places are the two points `z` with `(z - 7/12)² = 1/144`. -/
theorem sub_sq_eq_iff {z : ℂ} : (z - 7 / 12) ^ 2 = 1 / 144 ↔ z = 1 / 2 ∨ z = 2 / 3 := by
  rw [show (1 / 144 : ℂ) = (1 / 12) ^ 2 by norm_num, sq_eq_sq_iff_eq_or_eq_neg, or_comm]
  refine or_congr ⟨fun h => ?_, fun h => ?_⟩ ⟨fun h => ?_, fun h => ?_⟩
  · linear_combination h
  · linear_combination h
  · linear_combination h
  · linear_combination h

/-- The points close to one place are not close to the other. -/
theorem far_of_near {p q z : ℂ} (hp : p = 1 / 2 ∧ q = 2 / 3 ∨ p = 2 / 3 ∧ q = 1 / 2)
    (h : Complex.normSq (z - p) ≤ 1 / 300) : 1 / 150 ≤ Complex.normSq (z - q) := by
  have hpq : ‖p - q‖ = 1 / 6 := by
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  rw [Complex.normSq_eq_norm_sq] at h ⊢
  have h1 : ‖z - p‖ ≤ 3 / 50 := by
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 (h.trans (by norm_num))
  have h2 : 1 / 6 ≤ ‖z - q‖ + ‖z - p‖ := by
    rw [← hpq, show p - q = (z - q) - (z - p) by ring]
    exact norm_sub_le _ _
  nlinarith [norm_nonneg (z - q)]

/-- The places stand still. -/
theorem spins_self {p : ℂ} (hp : p = 1 / 2 ∨ p = 2 / 3) (s t : ℝ) : spins s (t, p) = (t, p) := by
  rcases hp with rfl | rfl
  · rw [spins, spin_of_le (far_of_near (.inl ⟨rfl, rfl⟩) (by simp)), spin_self]
  · rw [spins, spin_self, spin_of_le (far_of_near (.inr ⟨rfl, rfl⟩) (by simp))]

/-- No other points come to the places. -/
theorem spins_snd_eq_iff (s : ℝ) (x : ℝ × ℂ) :
    ((spins s x).2 - 7 / 12) ^ 2 = 1 / 144 ↔ (x.2 - 7 / 12) ^ 2 = 1 / 144 := by
  rw [sub_sq_eq_iff, sub_sq_eq_iff]
  constructor
  · intro h
    suffices e' : spins s x = x by rwa [e'] at h
    have e : unspins s (spins s (spins s x)) = unspins s (spins s x) :=
      congrArg (unspins s) (spins_self h s (spins s x).1)
    rwa [unspins_spins, unspins_spins] at e
  · intro h
    rwa [show x = (x.1, x.2) from rfl, spins_self h]

/-- The half turns of the small discs give families of maps of the solid torus. -/
theorem isSolidFamily_spins {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) :
    IsSolidFamily 2 fun s => spins (u s) :=
  (isSolidFamily_spin (by norm_num) hu).comp (isSolidFamily_spin (by norm_num) hu)

/-- So do their inverses. -/
theorem isSolidFamily_unspins {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) :
    IsSolidFamily 2 fun s => unspins (u s) :=
  (isSolidFamily_spin (by norm_num) hu.neg).comp (isSolidFamily_spin (by norm_num) hu.neg)

/-- The exponent that grows at fixed speed, by `w` half turns along the circle. -/
def turning (w : ℤ) (t : ℝ) : ℂ := t * (w / 2 * Complex.I)

/-- Its growth. -/
theorem turning_add (w : ℤ) (t a : ℝ) :
    turning w (t + a * (2 * Real.pi)) = turning w t + (a * (w * Real.pi) : ℝ) * Complex.I := by
  simp only [turning]
  push_cast
  ring

/-- The growth along the circle. -/
theorem turning_add_two_pi (w : ℤ) (t : ℝ) :
    turning w (t + 2 * Real.pi) = turning w t + w * Real.pi * Complex.I := by
  have h := turning_add w t 1
  rw [one_mul, one_mul] at h
  rw [h]
  push_cast
  ring

/-- The distance in its scale is the distance. -/
theorem braidDist_turning (m : ℂ) (w : ℤ) (x : ℝ × ℂ) :
    braidDist m (turning w) x = Complex.normSq (x.2 - m) := by
  rw [braidDist, Complex.normSq_mul, Complex.normSq_eq_norm_sq (Complex.exp _), turning,
    show -((x.1 : ℂ) * (w / 2 * Complex.I)) = ((-(x.1 * (w / 2)) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_pow, one_mul]

variable {w : ℤ} {B : ℝ}

/-- The parallels at a fixed distance from the axis turn at fixed speed. -/
theorem slide_turning (u : ℝ) {m : ℂ} {x : ℝ × ℂ} (hx : Complex.normSq (x.2 - m) ≤ B) :
    slide m B (turning w) u x = (x.1 + u * (2 * Real.pi),
      m + Complex.exp ((u * (w * Real.pi) : ℝ) * Complex.I) * (x.2 - m)) := by
  rw [slide, braidDist_turning, nearAxis_of_le hx, mul_one, turning_add, add_sub_cancel_left]

/-- **The exchange is a translation near each place.** -/
theorem slide_spins_of_near (hw : Odd w) (hB : 1 / 36 ≤ B) {p z : ℂ} (hp : p = 1 / 2 ∨ p = 2 / 3)
    (hz : Complex.normSq (z - p) ≤ 1 / 300) (t : ℝ) :
    slide (7 / 12) B (turning w) 1 (spins 1 (t, z)) = (t + 2 * Real.pi, z + (7 / 6 - p - p)) := by
  have e : spins 1 (t, z) = (t, 2 * p - z) := by
    rcases hp with rfl | rfl
    · rw [spins, spin_of_le (far_of_near (.inl ⟨rfl, rfl⟩) hz), spin_one hz]
    · rw [spins, spin_one hz, spin_of_le]
      refine far_of_near (.inr ⟨rfl, rfl⟩) ?_
      rwa [show 2 * (2 / 3 : ℂ) - z - 2 / 3 = -(z - 2 / 3) by ring, Complex.normSq_neg]
  rw [e, slide_one (turning_add_two_pi w) hw]
  · exact Prod.ext rfl (by ring)
  · have h1 : ‖z - p‖ ≤ 3 / 50 := by
      rw [Complex.normSq_eq_norm_sq] at hz
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 (hz.trans (by norm_num))
    have h2 : ‖p - 7 / 12‖ = 1 / 12 := by rcases hp with rfl | rfl <;> norm_num
    have h3 : ‖2 * p - z - 7 / 12‖ ≤ 1 / 6 := by
      rw [show 2 * p - z - 7 / 12 = (p - 7 / 12) - (z - p) by ring]
      exact (norm_sub_le _ _).trans (by linarith)
    rw [braidDist_turning, Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (2 * p - z - 7 / 12)]

end Knot

end
