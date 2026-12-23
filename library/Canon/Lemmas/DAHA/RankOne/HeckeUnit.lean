/-
The quadratic relation of a Demazure–Lusztig operator in an abstract algebra.
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

/-!
# The quadratic relation of a Demazure–Lusztig operator

An operator `T = t g - c (1 - g)`, built from an involution `g` and an element `c` whose
conjugate `g c g` is `-(t - u) - c`, where `t u = 1`, satisfies `(T - t) (T + u) = 0`.
-/

namespace DAHA.RankOne

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The operator times itself less `t - u` is the unit. -/
theorem demazureLusztig_mul (t : Rˣ) {g c : A} (hg : g * g = 1)
    (hc : g * c * g + c = -algebraMap R A (t - ↑t⁻¹)) :
    ((t : R) • g - c * (1 - g)) * ((t : R) • g - c * (1 - g) - algebraMap R A (t - ↑t⁻¹)) = 1 ∧
    ((t : R) • g - c * (1 - g) - algebraMap R A (t - ↑t⁻¹)) * ((t : R) • g - c * (1 - g)) = 1 := by
  have htu : algebraMap R A t * algebraMap R A ↑t⁻¹ = 1 := by
    rw [← map_mul, t.mul_inv, map_one]
  rw [Algebra.smul_def, map_sub] at *
  set a := algebraMap R A t with ha
  set b := algebraMap R A ↑t⁻¹ with hb
  have ca : ∀ x : A, a * x = x * a := fun x => Algebra.commutes _ _
  have cb : ∀ x : A, b * x = x * b := fun x => Algebra.commutes _ _
  have hgc : g * c = (b - a - c) * g := by
    have h1 : g * c * g = b - a - c := by
      rw [eq_sub_iff_add_eq, hc, neg_sub]
    calc g * c = g * c * (g * g) := by rw [hg, mul_one]
      _ = g * c * g * g := by noncomm_ring
      _ = _ := by rw [h1]
  have main : (a * g - c * (1 - g)) * (a * g - c * (1 - g)) =
      (a - b) * (a * g - c * (1 - g)) + 1 := by
    have h2 : g * (a * g) = a := by rw [← mul_assoc, ← ca g, mul_assoc, hg, mul_one]
    have h3 : g * (c * g) = b - a - c := by rw [← mul_assoc, hgc, mul_assoc, hg, mul_one]
    have expand : (a * g - c * (1 - g)) * (a * g - c * (1 - g)) =
        a * (g * (a * g)) - a * (g * c) + a * (g * (c * g)) - c * (a * g) + c * c -
          c * (c * g) + c * (g * (a * g)) - c * (g * c) + c * (g * (c * g)) := by noncomm_ring
    rw [expand, h2, h3, hgc]
    have e1 : c * (a * g) = a * (c * g) := by rw [← mul_assoc, ← ca, mul_assoc]
    have e2 : c * a = a * c := (ca c).symm
    have e3 : c * b = b * c := (cb c).symm
    calc a * a - a * ((b - a - c) * g) + a * (b - a - c) - c * (a * g) + c * c - c * (c * g) +
          c * a - c * ((b - a - c) * g) + c * (b - a - c)
        = (a * b) - a * c + (c * b) + (a * (a * g) - a * b * g + a * (c * g)) -
            c * (a * g) + (c * a * g) - c * b * g := by noncomm_ring
      _ = _ := by rw [e1, e2, e3, htu]; noncomm_ring; rw [show b * (a * g) = g by rw [← mul_assoc, ← ca b, htu, one_mul]]; abel
  have hcomm : (a - b) * (a * g - c * (1 - g)) = (a * g - c * (1 - g)) * (a - b) := by
    rw [sub_mul, ca, cb, ← mul_sub]
  exact ⟨by rw [mul_sub, main, hcomm]; abel, by rw [sub_mul, main]; abel⟩

end DAHA.RankOne
