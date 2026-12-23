/-
Zariski closures of sets of the plane that are stable under inversion of both coordinates.
-/
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.RingTheory.Nullstellensatz

/-!
# Reciprocal plane sets

The eigenvalue set of a group with two commuting marked elements is stable under
`(l, m) ↦ (l⁻¹, m⁻¹)`, and inverting the second element inverts the second coordinate.  Here is
the passage to the Zariski closures, the deformation varieties.

* `PlaneLocus.reverse f`: the reversed polynomial `X 0 ^ a * X 1 ^ b * f (1 / X 0, 1 / X 1)` of a
  polynomial `f` in two variables, where `a` and `b` are the degrees of `f` in the two variables.
* `PlaneLocus.eval_reverse`: its values at the points with non-zero coordinates.
* `PlaneLocus.inv_mem_zeroLocus_vanishingIdeal`: if a set of points with non-zero coordinates is
  stable under inverting both coordinates, its Zariski closure is stable under inverting both
  coordinates of the points off the axes.
* `PlaneLocus.reverseSnd f`, `PlaneLocus.eval_reverseSnd`,
  `PlaneLocus.inv_snd_mem_zeroLocus_vanishingIdeal`: the same for the inversion of the second
  coordinate alone, between two sets: this is the passage to the mirror image of a knot, which
  inverts the eigenvalue of the meridian.
-/

open MvPolynomial

namespace PlaneLocus

variable {K : Type*} [Field K]

/-- The reversed polynomial of a polynomial `f` in two variables:
`X 0 ^ a * X 1 ^ b * f (1 / X 0, 1 / X 1)`, where `a` and `b` are the degrees of `f` in `X 0` and
in `X 1`. -/
noncomputable def reverse (f : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  ∑ e ∈ f.support, C (f.coeff e) * X 0 ^ (f.degreeOf 0 - e 0) * X 1 ^ (f.degreeOf 1 - e 1)

/-- The value of the reversed polynomial at a point with non-zero coordinates. -/
theorem eval_reverse (f : MvPolynomial (Fin 2) K) {y : Fin 2 → K} (h0 : y 0 ≠ 0) (h1 : y 1 ≠ 0) :
    eval y (reverse f) =
      y 0 ^ f.degreeOf 0 * y 1 ^ f.degreeOf 1 * eval (fun i => (y i)⁻¹) f := by
  rw [reverse, map_sum, eval_eq' (fun i => (y i)⁻¹) f, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have e0 : e 0 ≤ f.degreeOf 0 := monomial_le_degreeOf 0 he
  have e1 : e 1 ≤ f.degreeOf 1 := monomial_le_degreeOf 1 he
  simp only [map_mul, map_pow, eval_C, eval_X, Fin.prod_univ_two, inv_pow]
  rw [pow_sub₀ _ h0 e0, pow_sub₀ _ h1 e1]
  ring

/-- If a set of points of the plane with non-zero coordinates is stable under inverting both
coordinates, then its Zariski closure is stable under inverting both coordinates of its points
off the axes. -/
theorem inv_mem_zeroLocus_vanishingIdeal {E : Set (Fin 2 → K)}
    (hE : ∀ y ∈ E, y 0 ≠ 0 ∧ y 1 ≠ 0 ∧ (fun i => (y i)⁻¹) ∈ E) {x : Fin 2 → K}
    (hx : x ∈ zeroLocus K (vanishingIdeal K E)) (h0 : x 0 ≠ 0) (h1 : x 1 ≠ 0) :
    (fun i => (x i)⁻¹) ∈ zeroLocus K (vanishingIdeal K E) := by
  intro f hf
  have hg : reverse f ∈ vanishingIdeal K E := by
    intro y hy
    obtain ⟨y0, y1, hy'⟩ := hE y hy
    have hfy := hf _ hy'
    rw [aeval_eq_eval] at hfy ⊢
    change eval y (reverse f) = 0
    rw [eval_reverse f y0 y1]
    change eval (fun i => (y i)⁻¹) f = 0 at hfy
    rw [hfy, mul_zero]
  have h := hx _ hg
  rw [aeval_eq_eval] at h ⊢
  change eval x (reverse f) = 0 at h
  rw [eval_reverse f h0 h1] at h
  change eval (fun i => (x i)⁻¹) f = 0
  exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))

/-- The polynomial `X 1 ^ b * f (X 0, 1 / X 1)` of a polynomial `f` in two variables, where `b` is
the degree of `f` in `X 1`. -/
noncomputable def reverseSnd (f : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  ∑ e ∈ f.support, C (f.coeff e) * X 0 ^ e 0 * X 1 ^ (f.degreeOf 1 - e 1)

/-- The value of `reverseSnd f` at a point with non-zero second coordinate. -/
theorem eval_reverseSnd (f : MvPolynomial (Fin 2) K) {y : Fin 2 → K} (h1 : y 1 ≠ 0) :
    eval y (reverseSnd f) = y 1 ^ f.degreeOf 1 * eval ![y 0, (y 1)⁻¹] f := by
  rw [reverseSnd, map_sum, eval_eq' ![y 0, (y 1)⁻¹] f, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have e1 : e 1 ≤ f.degreeOf 1 := monomial_le_degreeOf 1 he
  simp only [map_mul, map_pow, eval_C, eval_X, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, inv_pow]
  rw [pow_sub₀ _ h1 e1]
  ring

/-- If the inversion of the second coordinate carries a set `E'` of points of the plane with
non-zero second coordinate into a set `E`, then it carries the points with non-zero second
coordinate of the Zariski closure of `E'` into the Zariski closure of `E`. -/
theorem inv_snd_mem_zeroLocus_vanishingIdeal {E E' : Set (Fin 2 → K)}
    (hE : ∀ y ∈ E', y 1 ≠ 0 ∧ ![y 0, (y 1)⁻¹] ∈ E) {x : Fin 2 → K}
    (hx : x ∈ zeroLocus K (vanishingIdeal K E')) (h1 : x 1 ≠ 0) :
    ![x 0, (x 1)⁻¹] ∈ zeroLocus K (vanishingIdeal K E) := by
  intro f hf
  have hg : reverseSnd f ∈ vanishingIdeal K E' := by
    intro y hy
    obtain ⟨y1, hy'⟩ := hE y hy
    have hfy := hf _ hy'
    rw [aeval_eq_eval] at hfy ⊢
    change eval y (reverseSnd f) = 0
    rw [eval_reverseSnd f y1]
    change eval ![y 0, (y 1)⁻¹] f = 0 at hfy
    rw [hfy, mul_zero]
  have h := hx _ hg
  rw [aeval_eq_eval] at h ⊢
  change eval x (reverseSnd f) = 0 at h
  rw [eval_reverseSnd f h1] at h
  change eval ![x 0, (x 1)⁻¹] f = 0
  exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ h1)

end PlaneLocus
