/-
Tests for the framing number of a torus knot framed by its torus.
-/
import Canon.Knot.TorusFraming
import Canon.Lemmas.QuantumInvariant.TorusKnot.FramingNumber
import Canon.Lemmas.Knot.TrefoilKnotted

/-!
# Tests for `Canon.Knot.TorusFraming`

* For coprime `m ≥ 1` and `n` the pair exists and is unique, its first curve is the closure of
  the torus braid and it links `m n` times; so `T(2, 3)` has `6` and the unknot as `T(1, -1)`
  has `-1`, and `T(1, 0)` is not the trefoil.
* The curves lie on the torus of revolution with the radii `2` and `1`, the knot starts at the top and the
  parallel half a step further; without going around the axis, or for `m`, `n` not coprime, there
  is no pair.
-/

namespace Knot.TorusFramingSanity

open scoped Manifold
open Real

/-- The pair is unique. -/
theorem isTorusParallelPair_unique {m : ℕ} {n : ℤ}
    {P P' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2} (h : IsTorusParallelPair m n P)
    (h' : IsTorusParallelPair m n P') : P = P' :=
  Link.ext fun i t => (h i t).trans (h' i t).symm

/-- For coprime `m ≥ 1` and `n` the first curve is every closure of the torus braid up to isotopy,
and the two curves link `m n` times: the framing number of the torus. -/
theorem linkingNumber_of_isTorusParallelPair {m : ℕ} {n : ℤ} (hm : 0 < m)
    (hmn : Int.gcd m n = 1) {P : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2}
    (hP : IsTorusParallelPair m n P) {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : Braid.IsClosure (Braid.torusBraid m n) L) :
    (P.component 0).IsotopicB L ∧ P.linkingNumber 0 1 = m * n := by
  obtain ⟨P', hP', hiso, hlk⟩ := Braid.exists_parallel_torus_pair hm hmn hL
  rw [isTorusParallelPair_unique hP hP']
  exact ⟨hiso, hlk⟩

/-- For coprime `m ≥ 1` and `n` there is a closure of the torus braid, and a pair. -/
theorem exists_closure_pair (m : ℕ) (n : ℤ) (hm : 0 < m) (hmn : Int.gcd m n = 1) :
    ∃ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      Braid.IsClosure (Braid.torusBraid m n) L ∧ ∃ P, IsTorusParallelPair m n P := by
  open Braid.ClosedBraid in
  let L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
    Link.ofContDiff (fun _ => revolutionCurve sineSection m n 0)
      (fun _ => contDiff_revolutionCurve contDiff_sineSection m n 0)
      (fun _ => revolutionCurve_periodic periodic_sineSection m n 0)
      (fun _ t => deriv_revolutionCurve_ne_zero contDiff_sineSection sineSection_pos hm n 0 t)
      (fun i j s t h => ⟨Subsingleton.elim i j,
        (revolutionCurve_inj (i := 0) (j := 0) (c := 0) hm hmn sineSection_pos sineSection_inj
          (by simpa using h)).2⟩)
  have hL := Braid.isClosure_torusBraid_of_revolution hm hmn (K := L) fun _ => rfl
  obtain ⟨P, hP, -⟩ := Braid.exists_parallel_torus_pair hm hmn hL
  exact ⟨L, hL, P, hP⟩

/-- The torus knot `T(2, 3)` links its parallel `6` times, and the unknot, as `T(1, -1)`, `-1`
times. -/
theorem linkingNumber_values :
    (∃ P, IsTorusParallelPair 2 3 P ∧ P.linkingNumber 0 1 = 6) ∧
      ∃ P, IsTorusParallelPair 1 (-1) P ∧ P.linkingNumber 0 1 = -1 := by
  obtain ⟨L, hL, P, hP⟩ := exists_closure_pair 2 3 two_pos (by decide)
  obtain ⟨L', hL', P', hP'⟩ := exists_closure_pair 1 (-1) one_pos (by decide)
  exact ⟨⟨P, hP, by simpa using (linkingNumber_of_isTorusParallelPair two_pos (by decide) hP hL).2⟩,
    P', hP', by simpa using (linkingNumber_of_isTorusParallelPair one_pos (by decide) hP' hL').2⟩

/-- As `T(1, 0)` the knot is not the left trefoil. -/
theorem not_isotopicB_leftTrefoil {P : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2}
    (hP : IsTorusParallelPair 1 0 P) : ¬ (P.component 0).IsotopicB leftTrefoil := fun h => by
  have hu : Braid.IsClosure (Braid.torusBraid 1 0) unknot := by
    simpa [Braid.torusBraid] using Braid.ClosedBraid.isClosure_one_unknot
  exact not_isotopic_leftTrefoil_unknot
    (h.symm.trans (linkingNumber_of_isTorusParallelPair one_pos (by decide) hP hu).1)

/-- A curve that does not go around the axis has no parallel. -/
theorem not_isTorusParallelPair_zero (n : ℤ) (P : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2) :
    ¬ IsTorusParallelPair 0 n P := fun hP =>
  P.apply_ne_of_ne (by decide : (0 : Fin 2) ≠ 1) 0 0 (by simp [hP 0 0, hP 1 0])

/-- The parallel curves lie on the torus with core radius `2` and tube radius `1`. -/
theorem mem_torus_of_isTorusParallelPair {m : ℕ} {n : ℤ}
    {P : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2} (hP : IsTorusParallelPair m n P) (i : Fin 2)
    (t : ℝ) : (√(P i t 0 ^ 2 + P i t 1 ^ 2) - 2) ^ 2 + P i t 2 ^ 2 = 1 := by
  rw [hP i t]
  simp only [Matrix.cons_val]
  have h : 0 ≤ 2 + sin (n * t + (i : ℕ) * π / m) := by
    linarith [neg_one_le_sin (n * t + (i : ℕ) * π / m)]
  rw [show ∀ a φ : ℝ, (a * cos φ) ^ 2 + (a * sin φ) ^ 2 = a ^ 2 from fun a φ => by
    linear_combination (a ^ 2) * cos_sq_add_sin_sq φ, Real.sqrt_sq h]
  linear_combination sin_sq_add_cos_sq (n * t + (i : ℕ) * π / m)

/-- For coprime `m ≥ 1` and `n` there is a pair. -/
theorem exists_isTorusParallelPair (m : ℕ) (n : ℤ) (hm : 0 < m) (hmn : Int.gcd m n = 1) :
    ∃ P, IsTorusParallelPair m n P := by
  obtain ⟨L, -, P, hP⟩ := exists_closure_pair m n hm hmn
  exact ⟨P, hP⟩

/-- The knot starts above the core, its parallel half a step further, and after a quarter turn
around the axis the tube angle has grown by `n / m` quarter turns. -/
theorem isTorusParallelPair_values {m : ℕ} {n : ℤ} (hm : 0 < m)
    {P : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2} (hP : IsTorusParallelPair m n P) :
    P 0 0 = !₂[2, 0, 1] ∧ P 1 0 = !₂[2 + sin (π / m), 0, cos (π / m)] ∧
      P 0 (π / (2 * m)) = !₂[0, 2 + sin (n * π / (2 * m)), cos (n * π / (2 * m))] := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  refine ⟨by simp [hP 0 0], by simp [hP 1 0], ?_⟩
  have e : (m : ℝ) * (π / (2 * m)) = π / 2 := by field_simp
  simp [hP 0 (π / (2 * m)), e, mul_div_assoc]

/-- For `m` and `n` not coprime there is no pair: the curve is run through more than once. -/
theorem not_isTorusParallelPair_two_two (P : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2) :
    ¬ IsTorusParallelPair 2 2 P := fun hP => by
  have e : P 0 π = P 0 0 := by simp [hP 0 π, hP 0 0]
  obtain ⟨-, k, hk⟩ := P.injective' 0 0 π 0 e
  have : (2 * k : ℤ) = 1 := by
    have : ((2 * k : ℤ) : ℝ) * π = ((1 : ℤ) : ℝ) * π := by push_cast; linarith
    exact_mod_cast mul_right_cancel₀ pi_ne_zero this
  omega

/-- The unknot as `T(1, 0)` has a pair, and both curves lie on the torus of revolution with core
radius `2` and tube radius `1` about the vertical axis. -/
theorem exists_pair_on_torus :
    ∃ P, IsTorusParallelPair 1 0 P ∧
      ∀ (i : Fin 2) (t : ℝ), (√(P i t 0 ^ 2 + P i t 1 ^ 2) - 2) ^ 2 + P i t 2 ^ 2 = 1 := by
  obtain ⟨P, hP⟩ := exists_isTorusParallelPair 1 0 one_pos (by decide)
  exact ⟨P, hP, mem_torus_of_isTorusParallelPair hP⟩

end Knot.TorusFramingSanity
