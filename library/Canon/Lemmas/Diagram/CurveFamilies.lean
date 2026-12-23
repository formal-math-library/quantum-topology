/-
Explicit families of closed curves in the plane: circles in a row, the figure eight, an astroid,
touching circles, three circles through a point, two circles that cross.
-/
import Canon.Lemmas.Knot.StandardCurves
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Explicit families of closed plane curves

Families `Fin n → ℝ → ℝ²` of closed curves of period `2π` given by formulas, with everything that is
needed to decide whether such a family is a generic immersion: smoothness, velocities, double
points and the determinants of the velocities at the double points.  Nothing here depends on a
model of plane diagrams, so the statements can be used for any such model.

The parameter points `(i, s)` and `(j, t)` of a family are the same point of the circles when
`i = j` and `s - t` is an integer multiple of `2π`; this condition is written out in full.
-/

open scoped ContDiff

noncomputable section

namespace Diagram

namespace PlaneCurve

/-! ### Vectors of the plane -/

/-- Two vectors of the plane with the same coordinates are equal. -/
theorem vec_ext {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Two vectors of the plane are linearly independent exactly when their determinant is not
zero. -/
theorem linearIndependent_pair_iff {u v : EuclideanSpace ℝ (Fin 2)} :
    LinearIndependent ℝ ![u, v] ↔ u 0 * v 1 - u 1 * v 0 ≠ 0 := by
  rw [LinearIndependent.pair_iff]
  constructor
  · intro h hd
    have h1 := h (v 1) (-u 1) (vec_ext (by simp; linarith) (by simp; ring))
    have h2 := h (-v 0) (u 0) (vec_ext (by simp; ring) (by simp; linarith))
    have hu : u = 0 := vec_ext (by simpa using h2.2) (by simpa using h1.2)
    have h3 := h 1 0 (by simp [hu])
    exact one_ne_zero h3.1
  · intro hd a b hab
    have h0 : a * u 0 + b * v 0 = 0 := by
      simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) hab
    have h1 : a * u 1 + b * v 1 = 0 := by
      simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) hab
    have ha : a * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination v 1 * h0 - v 0 * h1
    have hb : b * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination u 0 * h1 - u 1 * h0
    exact ⟨(mul_eq_zero.1 ha).resolve_right hd, (mul_eq_zero.1 hb).resolve_right hd⟩

/-! ### Round circles -/

/-- The unit circle with centre `(a, b)`, run counterclockwise. -/
def circleAt (a b : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[a + Real.cos t, b + Real.sin t]

/-- A round circle is a smooth curve. -/
theorem contDiff_circleAt (a b : ℝ) : ContDiff ℝ ∞ (circleAt a b) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const.add Real.contDiff_cos
  · exact contDiff_const.add Real.contDiff_sin

/-- A round circle has period `2π`. -/
theorem periodic_circleAt (a b : ℝ) : Function.Periodic (circleAt a b) (2 * Real.pi) := by
  intro t
  simp only [circleAt, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The velocity of a round circle. -/
theorem hasDerivAt_circleAt (a b t : ℝ) :
    HasDerivAt (circleAt a b) (!₂[-Real.sin t, Real.cos t] : EuclideanSpace ℝ (Fin 2)) t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact (Real.hasDerivAt_cos t).const_add a
  · exact (Real.hasDerivAt_sin t).const_add b

/-- The velocity of a round circle. -/
theorem deriv_circleAt (a b t : ℝ) :
    deriv (circleAt a b) t = !₂[-Real.sin t, Real.cos t] :=
  (hasDerivAt_circleAt a b t).deriv

/-- The first coordinate of the velocity of a round circle. -/
theorem deriv_circleAt_apply_zero (a b t : ℝ) : deriv (circleAt a b) t 0 = -Real.sin t := by
  rw [deriv_circleAt]
  rfl

/-- The second coordinate of the velocity of a round circle. -/
theorem deriv_circleAt_apply_one (a b t : ℝ) : deriv (circleAt a b) t 1 = Real.cos t := by
  rw [deriv_circleAt]
  rfl

/-- The velocity of a round circle vanishes nowhere. -/
theorem deriv_circleAt_ne_zero (a b t : ℝ) : deriv (circleAt a b) t ≠ 0 := by
  intro h
  have h0 : -Real.sin t = 0 := by rw [← deriv_circleAt_apply_zero a b t, h]; rfl
  have h1 : Real.cos t = 0 := by rw [← deriv_circleAt_apply_one a b t, h]; rfl
  have := Real.sin_sq_add_cos_sq t
  nlinarith

/-- Two points of round circles coincide exactly when their coordinates do. -/
theorem circleAt_eq_iff {a b c d s t : ℝ} :
    circleAt a b s = circleAt c d t ↔
      a + Real.cos s = c + Real.cos t ∧ b + Real.sin s = d + Real.sin t :=
  ⟨fun h => ⟨congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h,
    congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h⟩, fun h => vec_ext h.1 h.2⟩

/-- A round circle is injective modulo its period. -/
theorem circleAt_injective {a b s t : ℝ} (h : circleAt a b s = circleAt a b t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  obtain ⟨h0, h1⟩ := circleAt_eq_iff.1 h
  exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (by linarith) (by linarith)

/-! ### Families without double points -/

/-- In a family of curves without double points the condition on the tangent vectors at the
double points holds for want of double points. -/
theorem transversal_of_injective {n : ℕ} {F : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hF : ∀ i j s t, F i s = F j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    ∀ i j s t, F i s = F j t → ¬ (i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) →
      LinearIndependent ℝ ![deriv (F i) s, deriv (F j) t] :=
  fun i j s t h hne => absurd (hF i j s t h) hne

/-- A family of curves without double points has no triple points. -/
theorem no_triple_of_injective {n : ℕ} {F : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hF : ∀ i j s t, F i s = F j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    ∀ i j k s t u, F i s = F j t → F j t = F k u →
      (i = j ∧ ∃ m : ℤ, s - t = m * (2 * Real.pi)) ∨ (j = k ∧ ∃ m : ℤ, t - u = m * (2 * Real.pi)) ∨
        (i = k ∧ ∃ m : ℤ, s - u = m * (2 * Real.pi)) :=
  fun i j _ s t _ h _ => Or.inl (hF i j s t h)

/-- `n` unit circles in a row, pairwise disjoint: the `i`-th has centre `(3 i, 0)`. -/
def circles (n : ℕ) (i : Fin n) : ℝ → EuclideanSpace ℝ (Fin 2) := circleAt (3 * (i : ℕ)) 0

/-- Each of the circles in a row is a smooth curve. -/
theorem contDiff_circles (n : ℕ) (i : Fin n) : ContDiff ℝ ∞ (circles n i) :=
  contDiff_circleAt _ _

/-- Each of the circles in a row has period `2π`. -/
theorem periodic_circles (n : ℕ) (i : Fin n) : Function.Periodic (circles n i) (2 * Real.pi) :=
  periodic_circleAt _ _

/-- The velocity of each of the circles in a row vanishes nowhere. -/
theorem deriv_circles_ne_zero (n : ℕ) (i : Fin n) (t : ℝ) : deriv (circles n i) t ≠ 0 :=
  deriv_circleAt_ne_zero _ _ t

/-- The circles in a row are pairwise disjoint, and each is injective modulo its period. -/
theorem circles_injective (n : ℕ) (i j : Fin n) (s t : ℝ) (h : circles n i s = circles n j t) :
    i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  obtain ⟨h0, h1⟩ := circleAt_eq_iff.1 h
  have h3 : |(((i : ℕ) : ℤ) : ℝ) - (((j : ℕ) : ℤ) : ℝ)| < 1 := by
    rw [abs_lt]
    push_cast
    constructor <;>
      nlinarith [Real.neg_one_le_cos s, Real.cos_le_one s, Real.neg_one_le_cos t, Real.cos_le_one t]
  have h5 : ((i : ℕ) : ℤ) = ((j : ℕ) : ℤ) := by
    rw [← Int.cast_sub, ← Int.cast_abs] at h3
    have h6 : |((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)| < 1 := by exact_mod_cast h3
    have h7 := abs_lt.mp h6
    omega
  have hij : i = j := Fin.ext (by exact_mod_cast h5)
  subst hij
  exact ⟨rfl, circleAt_injective h⟩

/-! ### The figure eight -/

/-- The figure eight `t ↦ (cos t, sin 2t)`: a closed curve that crosses itself once, at the
origin, which it passes at the parameters `π / 2` and `3π / 2`. -/
def eight (t : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos t, Real.sin (2 * t)]

/-- The second coordinate of a point of the figure eight. -/
theorem eight_apply_one (t : ℝ) : eight t 1 = Real.sin (2 * t) := rfl

/-- The figure eight is a smooth curve. -/
theorem contDiff_eight : ContDiff ℝ ∞ eight := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

/-- The figure eight has period `2π`. -/
theorem periodic_eight : Function.Periodic eight (2 * Real.pi) := by
  intro t
  have h : 2 * (t + 2 * Real.pi) = 2 * t + (2 : ℕ) * (2 * Real.pi) := by push_cast; ring
  simp only [eight, Real.cos_add_two_pi, h, Real.sin_add_nat_mul_two_pi]

/-- The velocity of the figure eight. -/
theorem hasDerivAt_eight (t : ℝ) :
    HasDerivAt eight (!₂[-Real.sin t, 2 * Real.cos (2 * t)] : EuclideanSpace ℝ (Fin 2)) t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact Real.hasDerivAt_cos t
  · exact Knot.hasDerivAt_sin_mul 2 t

/-- The first coordinate of the velocity of the figure eight. -/
theorem deriv_eight_apply_zero (t : ℝ) : deriv eight t 0 = -Real.sin t := by
  rw [(hasDerivAt_eight t).deriv]
  rfl

/-- The second coordinate of the velocity of the figure eight. -/
theorem deriv_eight_apply_one (t : ℝ) : deriv eight t 1 = 2 * Real.cos (2 * t) := by
  rw [(hasDerivAt_eight t).deriv]
  rfl

/-- The velocity of the figure eight vanishes nowhere. -/
theorem deriv_eight_ne_zero (t : ℝ) : deriv eight t ≠ 0 := by
  intro h
  have h0 : -Real.sin t = 0 := by rw [← deriv_eight_apply_zero t, h]; rfl
  have h1 : 2 * Real.cos (2 * t) = 0 := by rw [← deriv_eight_apply_one t, h]; rfl
  have h2 := Real.cos_two_mul t
  have h3 := Real.sin_sq_add_cos_sq t
  nlinarith

/-- The figure eight passes through the origin exactly at the zeros of the cosine. -/
theorem eight_eq_zero_iff {s : ℝ} : eight s = 0 ↔ Real.cos s = 0 := by
  constructor
  · intro h
    have h0 : eight s 0 = 0 := by rw [h]; rfl
    exact h0
  · intro h
    refine vec_ext h ?_
    rw [eight_apply_one, Real.sin_two_mul, h]
    simp

/-- Two parameters of the figure eight have the same image exactly when they agree modulo `2π`
or are zeros of the cosine with opposite sines. -/
theorem eight_eq_iff {s t : ℝ} :
    eight s = eight t ↔ (∃ k : ℤ, s - t = k * (2 * Real.pi)) ∨
      (Real.cos s = 0 ∧ Real.cos t = 0 ∧ Real.sin t = -Real.sin s) := by
  constructor
  · intro h
    have h0 : Real.cos s = Real.cos t := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h
    have h1 : Real.sin (2 * s) = Real.sin (2 * t) :=
      congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h
    rw [Real.sin_two_mul, Real.sin_two_mul, h0] at h1
    have h2 : Real.cos t * (Real.sin s - Real.sin t) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · have hs := Real.sin_sq_add_cos_sq s
      have ht := Real.sin_sq_add_cos_sq t
      rw [h0, h3] at hs
      rw [h3] at ht
      have h4 : (Real.sin s - Real.sin t) * (Real.sin s + Real.sin t) = 0 := by nlinarith
      rcases mul_eq_zero.1 h4 with h5 | h5
      · exact Or.inl (Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq h0 (by linarith))
      · exact Or.inr ⟨by rw [h0, h3], h3, by linarith⟩
    · exact Or.inl (Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq h0 (by linarith))
  · rintro (⟨k, hk⟩ | ⟨hs, ht, -⟩)
    · have hs : s = t + k * (2 * Real.pi) := by linarith
      rw [hs]
      exact (periodic_eight.int_mul k) t
    · rw [eight_eq_zero_iff.2 hs, eight_eq_zero_iff.2 ht]

/-- The determinant of the velocities of the two branches of the figure eight at its double
point. -/
theorem det_deriv_eight {s t : ℝ} (hs : Real.cos s = 0) (ht : Real.cos t = 0)
    (hst : Real.sin t = -Real.sin s) :
    deriv eight s 0 * deriv eight t 1 - deriv eight s 1 * deriv eight t 0 = 4 * Real.sin s := by
  rw [deriv_eight_apply_zero, deriv_eight_apply_one, deriv_eight_apply_zero,
    deriv_eight_apply_one, Real.cos_two_mul, Real.cos_two_mul, hs, ht, hst]
  ring

/-- The sine is `1` or `-1` at a zero of the cosine. -/
theorem sin_eq_one_or_neg_one {s : ℝ} (h : Real.cos s = 0) :
    Real.sin s = 1 ∨ Real.sin s = -1 := by
  have h1 := Real.sin_sq_add_cos_sq s
  rw [h] at h1
  have h2 : (Real.sin s - 1) * (Real.sin s + 1) = 0 := by nlinarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- The cosine vanishes where the sine is `1` or `-1`. -/
theorem cos_eq_zero_of_sin {σ s : ℝ} (hσ : σ = 1 ∨ σ = -1) (h : Real.sin s = σ) :
    Real.cos s = 0 := by
  have h1 := Real.sin_sq_add_cos_sq s
  rw [h] at h1
  rcases hσ with rfl | rfl <;> nlinarith

/-- The figure eight as a family of curves with one member. -/
def eightFamily (_ : Fin 1) : ℝ → EuclideanSpace ℝ (Fin 2) := eight

/-- The member of the family is a smooth curve. -/
theorem contDiff_eightFamily (i : Fin 1) : ContDiff ℝ ∞ (eightFamily i) := contDiff_eight

/-- The member of the family has period `2π`. -/
theorem periodic_eightFamily (i : Fin 1) : Function.Periodic (eightFamily i) (2 * Real.pi) :=
  periodic_eight

/-- The velocity of the member of the family vanishes nowhere. -/
theorem deriv_eightFamily_ne_zero (i : Fin 1) (t : ℝ) : deriv (eightFamily i) t ≠ 0 :=
  deriv_eight_ne_zero t

/-- At a double point of the figure eight both parameters are zeros of the cosine, with opposite
sines. -/
theorem eightFamily_double {i j : Fin 1} {s t : ℝ} (h : eightFamily i s = eightFamily j t)
    (hne : ¬ (i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))) :
    Real.cos s = 0 ∧ Real.cos t = 0 ∧ Real.sin t = -Real.sin s :=
  (eight_eq_iff.1 h).resolve_left fun hk => hne ⟨Subsingleton.elim i j, hk⟩

/-- The two branches of the figure eight at its double point are transversal. -/
theorem transversal_eightFamily (i j : Fin 1) (s t : ℝ) (h : eightFamily i s = eightFamily j t)
    (hne : ¬ (i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))) :
    LinearIndependent ℝ ![deriv (eightFamily i) s, deriv (eightFamily j) t] := by
  obtain ⟨hs, ht, hst⟩ := eightFamily_double h hne
  rw [linearIndependent_pair_iff]
  show deriv eight s 0 * deriv eight t 1 - deriv eight s 1 * deriv eight t 0 ≠ 0
  rw [det_deriv_eight hs ht hst]
  rcases sin_eq_one_or_neg_one hs with h1 | h1 <;> rw [h1] <;> norm_num

/-- The figure eight has no triple point. -/
theorem no_triple_eightFamily (i j k : Fin 1) (s t u : ℝ) (h : eightFamily i s = eightFamily j t)
    (h' : eightFamily j t = eightFamily k u) :
    (i = j ∧ ∃ m : ℤ, s - t = m * (2 * Real.pi)) ∨ (j = k ∧ ∃ m : ℤ, t - u = m * (2 * Real.pi)) ∨
      (i = k ∧ ∃ m : ℤ, s - u = m * (2 * Real.pi)) := by
  by_contra hcon
  obtain ⟨hs, -, hst⟩ := eightFamily_double h fun hx => hcon (Or.inl hx)
  obtain ⟨-, -, htu⟩ := eightFamily_double h' fun hx => hcon (Or.inr (Or.inl hx))
  obtain ⟨-, -, hsu⟩ := eightFamily_double (h.trans h') fun hx => hcon (Or.inr (Or.inr hx))
  rcases sin_eq_one_or_neg_one hs with h4 | h4 <;> rw [h4] at hst hsu <;> linarith

/-- The branch of the figure eight through a parameter with sine `σ`, where `σ` is `1` or `-1`,
passes through the double point. -/
theorem eightFamily_over_crossing {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (i : Fin 1) (s : ℝ)
    (h : Real.sin s = σ) :
    ∃ j t, eightFamily i s = eightFamily j t ∧ ¬ (i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) := by
  have hs := cos_eq_zero_of_sin hσ h
  refine ⟨i, s + Real.pi, eight_eq_iff.2 (Or.inr ⟨hs, by rw [Real.cos_add_pi, hs, neg_zero],
    Real.sin_add_pi s⟩), ?_⟩
  rintro ⟨-, k, hk⟩
  have h1 : (2 * k + 1 : ℝ) * Real.pi = 0 := by linarith
  have h2 : ((2 * k + 1 : ℤ) : ℝ) = 0 := by
    push_cast
    exact (mul_eq_zero.1 h1).resolve_right Real.pi_ne_zero
  have h3 : (2 * k + 1 : ℤ) = 0 := by exact_mod_cast h2
  omega

/-- Of the two branches of the figure eight at its double point exactly one passes a parameter
with sine `σ`, where `σ` is `1` or `-1`. -/
theorem eightFamily_over_xor {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (i j : Fin 1) (s t : ℝ)
    (h : eightFamily i s = eightFamily j t)
    (hne : ¬ (i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))) :
    Real.sin s = σ ↔ ¬ Real.sin t = σ := by
  obtain ⟨hs, -, hst⟩ := eightFamily_double h hne
  rw [hst]
  rcases sin_eq_one_or_neg_one hs with h1 | h1 <;> rcases hσ with rfl | rfl <;> rw [h1] <;>
    norm_num

/-- The only double point of the figure eight is the origin. -/
theorem eightFamily_double_iff (p : EuclideanSpace ℝ (Fin 2)) :
    (∃ i j s t, eightFamily i s = p ∧ eightFamily j t = p ∧
      ¬ (i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))) ↔ p = 0 := by
  constructor
  · rintro ⟨i, j, s, t, h1, h2, hne⟩
    obtain ⟨hs, -, -⟩ := eightFamily_double (h1.trans h2.symm) hne
    rw [← h1]
    exact eight_eq_zero_iff.2 hs
  · rintro rfl
    have hc : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
    obtain ⟨j, t, h1, h2⟩ := eightFamily_over_crossing (Or.inl rfl) 0 (Real.pi / 2)
      Real.sin_pi_div_two
    exact ⟨0, j, Real.pi / 2, t, eight_eq_zero_iff.2 hc, h1 ▸ eight_eq_zero_iff.2 hc, h2⟩

/-- When the branch of the figure eight through the parameters with sine `σ` is taken for the
upper one, the pair of velocities (upper branch, lower branch) at a point `p` has a positive
determinant exactly when `p` is the origin and `σ = 1`. -/
theorem eightFamily_pos_iff {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : EuclideanSpace ℝ (Fin 2)) :
    (∃ i j s t, eightFamily i s = p ∧ eightFamily j t = p ∧ Real.sin s = σ ∧ ¬ Real.sin t = σ ∧
      0 < deriv (eightFamily i) s 0 * deriv (eightFamily j) t 1 -
        deriv (eightFamily i) s 1 * deriv (eightFamily j) t 0) ↔ p = 0 ∧ σ = 1 := by
  constructor
  · rintro ⟨i, j, s, t, h1, h2, ho, hu, hd⟩
    have hs := cos_eq_zero_of_sin hσ ho
    have hp : p = 0 := by rw [← h1]; exact eight_eq_zero_iff.2 hs
    have ht : Real.cos t = 0 := eight_eq_zero_iff.1 (by rw [← hp]; exact h2)
    have hst : Real.sin t = -Real.sin s := by
      rcases sin_eq_one_or_neg_one ht with h3 | h3 <;> rcases hσ with rfl | rfl <;>
        simp_all
    have hd' : 0 < deriv eight s 0 * deriv eight t 1 - deriv eight s 1 * deriv eight t 0 := hd
    rw [det_deriv_eight hs ht hst, ho] at hd'
    refine ⟨hp, ?_⟩
    rcases hσ with rfl | rfl
    · rfl
    · norm_num at hd'
  · rintro ⟨rfl, rfl⟩
    have hs : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
    have ht : Real.cos (Real.pi / 2 + Real.pi) = 0 := by rw [Real.cos_add_pi, hs, neg_zero]
    have hst : Real.sin (Real.pi / 2 + Real.pi) = -Real.sin (Real.pi / 2) := Real.sin_add_pi _
    refine ⟨0, 0, Real.pi / 2, Real.pi / 2 + Real.pi, eight_eq_zero_iff.2 hs,
      eight_eq_zero_iff.2 ht, Real.sin_pi_div_two, ?_, ?_⟩
    · rw [hst, Real.sin_pi_div_two]
      norm_num
    · show 0 < deriv eight (Real.pi / 2) 0 * deriv eight (Real.pi / 2 + Real.pi) 1 -
        deriv eight (Real.pi / 2) 1 * deriv eight (Real.pi / 2 + Real.pi) 0
      rw [det_deriv_eight hs ht hst, Real.sin_pi_div_two]
      norm_num

/-- When the branch of the figure eight through the parameters with sine `σ` is taken for the
upper one, the pair of velocities (upper branch, lower branch) at a point `p` has a negative
determinant exactly when `p` is the origin and `σ = -1`. -/
theorem eightFamily_neg_iff {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : EuclideanSpace ℝ (Fin 2)) :
    (∃ i j s t, eightFamily i s = p ∧ eightFamily j t = p ∧ Real.sin s = σ ∧ ¬ Real.sin t = σ ∧
      deriv (eightFamily i) s 0 * deriv (eightFamily j) t 1 -
        deriv (eightFamily i) s 1 * deriv (eightFamily j) t 0 < 0) ↔ p = 0 ∧ σ = -1 := by
  constructor
  · rintro ⟨i, j, s, t, h1, h2, ho, hu, hd⟩
    have hs := cos_eq_zero_of_sin hσ ho
    have hp : p = 0 := by rw [← h1]; exact eight_eq_zero_iff.2 hs
    have ht : Real.cos t = 0 := eight_eq_zero_iff.1 (by rw [← hp]; exact h2)
    have hst : Real.sin t = -Real.sin s := by
      rcases sin_eq_one_or_neg_one ht with h3 | h3 <;> rcases hσ with rfl | rfl <;>
        simp_all
    have hd' : deriv eight s 0 * deriv eight t 1 - deriv eight s 1 * deriv eight t 0 < 0 := hd
    rw [det_deriv_eight hs ht hst, ho] at hd'
    refine ⟨hp, ?_⟩
    rcases hσ with rfl | rfl
    · norm_num at hd'
    · rfl
  · rintro ⟨rfl, rfl⟩
    have hs : Real.cos (-(Real.pi / 2)) = 0 := by rw [Real.cos_neg, Real.cos_pi_div_two]
    have hs1 : Real.sin (-(Real.pi / 2)) = -1 := by rw [Real.sin_neg, Real.sin_pi_div_two]
    have ht : Real.cos (-(Real.pi / 2) + Real.pi) = 0 := by rw [Real.cos_add_pi, hs, neg_zero]
    have hst : Real.sin (-(Real.pi / 2) + Real.pi) = -Real.sin (-(Real.pi / 2)) :=
      Real.sin_add_pi _
    refine ⟨0, 0, -(Real.pi / 2), -(Real.pi / 2) + Real.pi, eight_eq_zero_iff.2 hs,
      eight_eq_zero_iff.2 ht, hs1, ?_, ?_⟩
    · rw [hst, hs1]
      norm_num
    · show deriv eight (-(Real.pi / 2)) 0 * deriv eight (-(Real.pi / 2) + Real.pi) 1 -
        deriv eight (-(Real.pi / 2)) 1 * deriv eight (-(Real.pi / 2) + Real.pi) 0 < 0
      rw [det_deriv_eight hs ht hst, hs1]
      norm_num

/-! ### Curves that are not generic immersions -/

/-- A single vector that is not zero is a linearly independent family. -/
theorem linearIndependent_single {u : EuclideanSpace ℝ (Fin 2)} (h : u ≠ 0) :
    LinearIndependent ℝ ![u] :=
  linearIndependent_unique_iff.2 h

/-- The astroid `t ↦ (cos³ t, sin³ t)`: a smooth closed curve that is injective modulo its period
but has four cusps, where its velocity vanishes. -/
def astroid (t : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos t ^ 3, Real.sin t ^ 3]

/-- The astroid is a smooth curve. -/
theorem contDiff_astroid : ContDiff ℝ ∞ astroid := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_cos.pow 3
  · exact Real.contDiff_sin.pow 3

/-- The astroid has period `2π`. -/
theorem periodic_astroid : Function.Periodic astroid (2 * Real.pi) := by
  intro t
  simp only [astroid, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The astroid is injective modulo its period. -/
theorem astroid_injective {s t : ℝ} (h : astroid s = astroid t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 : Real.cos s ^ 3 = Real.cos t ^ 3 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h
  have h1 : Real.sin s ^ 3 = Real.sin t ^ 3 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h
  have hodd : Odd 3 := by decide
  exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq ((Odd.pow_inj hodd).1 h0)
    ((Odd.pow_inj hodd).1 h1)

/-- The velocity of the astroid. -/
theorem hasDerivAt_astroid (t : ℝ) :
    HasDerivAt astroid (!₂[3 * Real.cos t ^ 2 * -Real.sin t, 3 * Real.sin t ^ 2 * Real.cos t] :
      EuclideanSpace ℝ (Fin 2)) t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact (Real.hasDerivAt_cos t).pow 3
  · exact (Real.hasDerivAt_sin t).pow 3

/-- The velocity of the astroid vanishes at the parameter `0`: the astroid has a cusp there. -/
theorem deriv_astroid_zero : deriv astroid 0 = 0 := by
  rw [(hasDerivAt_astroid 0).deriv]
  refine vec_ext ?_ ?_
  · show 3 * Real.cos 0 ^ 2 * -Real.sin 0 = 0
    rw [Real.sin_zero]
    ring
  · show 3 * Real.sin 0 ^ 2 * Real.cos 0 = 0
    rw [Real.sin_zero]
    ring

/-- The velocity of the astroid does not vanish at the parameter `π / 4`. -/
theorem deriv_astroid_pi_div_four_ne_zero : deriv astroid (Real.pi / 4) ≠ 0 := by
  rw [(hasDerivAt_astroid (Real.pi / 4)).deriv]
  intro h
  have h1 : 3 * Real.sin (Real.pi / 4) ^ 2 * Real.cos (Real.pi / 4) = 0 :=
    congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h
  have h2 : 0 < Real.sin (Real.pi / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have h3 : 0 < Real.cos (Real.pi / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h4 : 0 < 3 * Real.sin (Real.pi / 4) ^ 2 * Real.cos (Real.pi / 4) := by positivity
  linarith

/-- The astroid as a family of curves with one member. -/
def astroidFamily (_ : Fin 1) : ℝ → EuclideanSpace ℝ (Fin 2) := astroid

/-- The member of the family is a smooth curve. -/
theorem contDiff_astroidFamily (i : Fin 1) : ContDiff ℝ ∞ (astroidFamily i) := contDiff_astroid

/-- The member of the family has period `2π`. -/
theorem periodic_astroidFamily (i : Fin 1) : Function.Periodic (astroidFamily i) (2 * Real.pi) :=
  periodic_astroid

/-- The astroid has no double point. -/
theorem astroidFamily_injective (i j : Fin 1) (s t : ℝ)
    (h : astroidFamily i s = astroidFamily j t) : i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
  ⟨Subsingleton.elim i j, astroid_injective h⟩

/-- The velocity of the astroid is not identically zero. -/
theorem exists_deriv_astroidFamily_ne_zero (i : Fin 1) : ∃ t, deriv (astroidFamily i) t ≠ 0 :=
  ⟨Real.pi / 4, deriv_astroid_pi_div_four_ne_zero⟩

/-- Two unit circles that touch each other from outside, at the point `(1, 0)`: the centres are
`(0, 0)` and `(2, 0)`. -/
def tangentCircles (i : Fin 2) : ℝ → EuclideanSpace ℝ (Fin 2) := circleAt (2 * (i : ℕ)) 0

/-- Each of the two touching circles is a smooth curve. -/
theorem contDiff_tangentCircles (i : Fin 2) : ContDiff ℝ ∞ (tangentCircles i) :=
  contDiff_circleAt _ _

/-- Each of the two touching circles has period `2π`. -/
theorem periodic_tangentCircles (i : Fin 2) :
    Function.Periodic (tangentCircles i) (2 * Real.pi) :=
  periodic_circleAt _ _

/-- The velocity of each of the two touching circles vanishes nowhere. -/
theorem deriv_tangentCircles_ne_zero (i : Fin 2) (t : ℝ) : deriv (tangentCircles i) t ≠ 0 :=
  deriv_circleAt_ne_zero _ _ t

/-- Each of the two touching circles is injective modulo its period. -/
theorem tangentCircles_injective (i : Fin 2) {s t : ℝ}
    (h : tangentCircles i s = tangentCircles i t) : ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
  circleAt_injective h

/-- The two touching circles meet exactly where the first one has cosine `1` and the second one
cosine `-1`. -/
theorem tangentCircles_zero_eq_one_iff {s t : ℝ} :
    tangentCircles 0 s = tangentCircles 1 t ↔ Real.cos s = 1 ∧ Real.cos t = -1 := by
  have e0 : tangentCircles 0 = circleAt 0 0 := by
    unfold tangentCircles; simp
  have e1 : tangentCircles 1 = circleAt 2 0 := by
    unfold tangentCircles; simp
  rw [e0, e1, circleAt_eq_iff]
  constructor
  · rintro ⟨h0, -⟩
    constructor <;>
      linarith [Real.neg_one_le_cos s, Real.cos_le_one s, Real.neg_one_le_cos t, Real.cos_le_one t]
  · rintro ⟨hs, ht⟩
    have h1 := Real.sin_sq_add_cos_sq s
    have h2 := Real.sin_sq_add_cos_sq t
    rw [hs] at h1
    rw [ht] at h2
    have hs0 : Real.sin s = 0 := by nlinarith
    have ht0 : Real.sin t = 0 := by nlinarith
    rw [hs, ht, hs0, ht0]
    norm_num

/-- The two touching circles have the same tangent line at their common point, which the first
passes at the parameter `0` and the second at the parameter `π`. -/
theorem tangentCircles_tangent :
    tangentCircles 0 0 = tangentCircles 1 Real.pi ∧
      ¬ LinearIndependent ℝ ![deriv (tangentCircles 0) 0, deriv (tangentCircles 1) Real.pi] := by
  refine ⟨tangentCircles_zero_eq_one_iff.2 ⟨Real.cos_zero, Real.cos_pi⟩, ?_⟩
  rw [linearIndependent_pair_iff, not_not]
  show deriv (circleAt _ 0) 0 0 * deriv (circleAt _ 0) Real.pi 1 -
    deriv (circleAt _ 0) 0 1 * deriv (circleAt _ 0) Real.pi 0 = 0
  rw [deriv_circleAt_apply_zero, deriv_circleAt_apply_one, deriv_circleAt_apply_zero,
    deriv_circleAt_apply_one, Real.sin_zero, Real.sin_pi]
  ring

/-- A family of two curves, each injective modulo its period, has no triple point. -/
theorem no_triple_of_two {F : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hF : ∀ i s t, F i s = F i t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    ∀ i j k s t u, F i s = F j t → F j t = F k u →
      (i = j ∧ ∃ m : ℤ, s - t = m * (2 * Real.pi)) ∨ (j = k ∧ ∃ m : ℤ, t - u = m * (2 * Real.pi)) ∨
        (i = k ∧ ∃ m : ℤ, s - u = m * (2 * Real.pi)) := by
  intro i j k s t u h h'
  by_cases hij : i = j
  · subst hij
    exact Or.inl ⟨rfl, hF i s t h⟩
  · by_cases hjk : j = k
    · subst hjk
      exact Or.inr (Or.inl ⟨rfl, hF j t u h'⟩)
    · have hik : i = k := by omega
      subst hik
      exact Or.inr (Or.inr ⟨rfl, hF i s u (h.trans h')⟩)

/-- The branch of the first of the two touching circles through their common point is singled
out: the parameters of the first circle with cosine `1`. -/
def tangentOver (i : Fin 2) (s : ℝ) : Prop := i = 0 ∧ Real.cos s = 1

/-- The singled out parameters of the two touching circles are a set of points of the circles. -/
theorem tangentOver_periodic (i : Fin 2) (t : ℝ) :
    tangentOver i (t + 2 * Real.pi) ↔ tangentOver i t := by
  unfold tangentOver
  rw [Real.cos_add_two_pi]

/-- A singled out parameter of the two touching circles lies over their common point. -/
theorem tangentOver_crossing (i : Fin 2) (s : ℝ) (h : tangentOver i s) :
    ∃ j t, tangentCircles i s = tangentCircles j t ∧
      ¬ (i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) := by
  obtain ⟨rfl, hs⟩ := h
  exact ⟨1, Real.pi, tangentCircles_zero_eq_one_iff.2 ⟨hs, Real.cos_pi⟩, fun hx => by simp at hx⟩

/-- Of the two parameters over the common point of the two touching circles exactly one is singled
out. -/
theorem tangentOver_xor (i j : Fin 2) (s t : ℝ) (h : tangentCircles i s = tangentCircles j t)
    (hne : ¬ (i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))) :
    tangentOver i s ↔ ¬ tangentOver j t := by
  by_cases hij : i = j
  · subst hij
    exact absurd ⟨rfl, tangentCircles_injective i h⟩ hne
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · have h1 := (tangentCircles_zero_eq_one_iff.1 h).1
      simp [tangentOver, h1]
    · have h1 := (tangentCircles_zero_eq_one_iff.1 h.symm).1
      simp [tangentOver, h1]
    · exact absurd rfl hij

/-- Three unit circles through the origin: the centres are `(1, 0)`, `(-1, 0)` and `(0, 1)`. -/
def tripleCircles : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2) :=
  ![circleAt 1 0, circleAt (-1) 0, circleAt 0 1]

/-- The three circles pass through the origin, at the parameters `π`, `0` and `-π / 2`. -/
theorem tripleCircles_eq_zero :
    tripleCircles 0 Real.pi = 0 ∧ tripleCircles 1 0 = 0 ∧ tripleCircles 2 (-(Real.pi / 2)) = 0 := by
  refine ⟨vec_ext ?_ ?_, vec_ext ?_ ?_, vec_ext ?_ ?_⟩
  · show 1 + Real.cos Real.pi = 0
    rw [Real.cos_pi]; ring
  · show 0 + Real.sin Real.pi = 0
    rw [Real.sin_pi]; ring
  · show -1 + Real.cos 0 = 0
    rw [Real.cos_zero]; ring
  · show 0 + Real.sin 0 = 0
    rw [Real.sin_zero]; ring
  · show 0 + Real.cos (-(Real.pi / 2)) = 0
    rw [Real.cos_neg, Real.cos_pi_div_two]; ring
  · show 1 + Real.sin (-(Real.pi / 2)) = 0
    rw [Real.sin_neg, Real.sin_pi_div_two]; ring

/-! ### Two circles that cross -/

/-- Two unit circles that cross each other at the two points `(1/2, ±√3/2)`: the centres are
`(0, 0)` and `(1, 0)`. -/
def crossedCircles (i : Fin 2) : ℝ → EuclideanSpace ℝ (Fin 2) := circleAt (i : ℕ) 0

/-- Each of the two crossing circles is a smooth curve. -/
theorem contDiff_crossedCircles (i : Fin 2) : ContDiff ℝ ∞ (crossedCircles i) :=
  contDiff_circleAt _ _

/-- Each of the two crossing circles has period `2π`. -/
theorem periodic_crossedCircles (i : Fin 2) :
    Function.Periodic (crossedCircles i) (2 * Real.pi) :=
  periodic_circleAt _ _

/-- The velocity of each of the two crossing circles vanishes nowhere. -/
theorem deriv_crossedCircles_ne_zero (i : Fin 2) (t : ℝ) : deriv (crossedCircles i) t ≠ 0 :=
  deriv_circleAt_ne_zero _ _ t

/-- Each of the two crossing circles is injective modulo its period. -/
theorem crossedCircles_injective (i : Fin 2) {s t : ℝ}
    (h : crossedCircles i s = crossedCircles i t) : ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
  circleAt_injective h

/-- The number `2 i - 1` is `-1` for the first and `1` for the second of two indices. -/
theorem two_mul_sub_one_sq (i : Fin 2) : (2 * ((i : ℕ) : ℝ) - 1) ^ 2 = 1 := by
  fin_cases i <;> norm_num

/-- For different indices `i`, `j` of two, the numbers `2 i - 1` and `2 j - 1` are opposite. -/
theorem two_mul_sub_one_of_ne {i j : Fin 2} (h : i ≠ j) :
    2 * ((j : ℕ) : ℝ) - 1 = -(2 * ((i : ℕ) : ℝ) - 1) := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | norm_num

/-- A double point of the two crossing circles lies on both circles, at parameters with the same
sine and opposite cosines; the abscissa of the point is `1/2` and the square of its ordinate is
`3/4`. -/
theorem crossedCircles_double {i j : Fin 2} {s t : ℝ}
    (h : crossedCircles i s = crossedCircles j t)
    (hne : ¬ (i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))) :
    i ≠ j ∧ Real.sin t = Real.sin s ∧ Real.cos t = -Real.cos s ∧
      ((i : ℕ) : ℝ) + Real.cos s = 1 / 2 ∧ Real.sin s ^ 2 = 3 / 4 := by
  have hij : i ≠ j := by
    rintro rfl
    exact hne ⟨rfl, crossedCircles_injective i h⟩
  obtain ⟨h0, h1⟩ := circleAt_eq_iff.1 h
  have hs := Real.sin_sq_add_cos_sq s
  have ht := Real.sin_sq_add_cos_sq t
  have h1' : Real.sin t = Real.sin s := by linarith
  rw [h1'] at ht
  have hi := two_mul_sub_one_sq i
  have hj := two_mul_sub_one_of_ne hij
  have hc : Real.cos s = -(2 * ((i : ℕ) : ℝ) - 1) / 2 := by
    have e1 : Real.cos t = Real.cos s + (2 * ((i : ℕ) : ℝ) - 1) := by linarith
    have e2 : Real.cos t ^ 2 = Real.cos s ^ 2 := by linarith
    rw [e1] at e2
    have e3 : (2 * ((i : ℕ) : ℝ) - 1) * (2 * Real.cos s + (2 * ((i : ℕ) : ℝ) - 1)) = 0 := by
      linarith
    have e4 : (2 * ((i : ℕ) : ℝ) - 1) ≠ 0 := by
      intro e
      rw [e] at hi
      norm_num at hi
    have e5 := (mul_eq_zero.1 e3).resolve_left e4
    linarith
  refine ⟨hij, h1', by linarith, by linarith, ?_⟩
  have : Real.cos s ^ 2 = 1 / 4 := by
    rw [hc]
    linarith
  linarith

/-- The determinant of the velocities of the two branches at a double point of the two crossing
circles. -/
theorem det_deriv_crossedCircles {i j : Fin 2} {s t : ℝ}
    (h : crossedCircles i s = crossedCircles j t)
    (hne : ¬ (i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))) :
    deriv (crossedCircles i) s 0 * deriv (crossedCircles j) t 1 -
        deriv (crossedCircles i) s 1 * deriv (crossedCircles j) t 0 =
      -(Real.sin s * (2 * ((i : ℕ) : ℝ) - 1)) := by
  obtain ⟨-, h1, h2, h3, -⟩ := crossedCircles_double h hne
  show deriv (circleAt _ 0) s 0 * deriv (circleAt _ 0) t 1 -
    deriv (circleAt _ 0) s 1 * deriv (circleAt _ 0) t 0 = _
  rw [deriv_circleAt_apply_zero, deriv_circleAt_apply_one, deriv_circleAt_apply_zero,
    deriv_circleAt_apply_one, h1, h2]
  have hc : Real.cos s = 1 / 2 - ((i : ℕ) : ℝ) := by linarith
  rw [hc]
  ring

/-- The sine does not vanish at a parameter of a double point of the two crossing circles. -/
theorem sin_ne_zero_of_crossedCircles {i j : Fin 2} {s t : ℝ}
    (h : crossedCircles i s = crossedCircles j t)
    (hne : ¬ (i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))) :
    Real.sin s * (2 * ((i : ℕ) : ℝ) - 1) ≠ 0 := by
  obtain ⟨-, -, -, -, h4⟩ := crossedCircles_double h hne
  have hi := two_mul_sub_one_sq i
  intro h0
  have : (Real.sin s * (2 * ((i : ℕ) : ℝ) - 1)) ^ 2 = 3 / 4 := by
    rw [mul_pow, h4, hi, mul_one]
  rw [h0] at this
  norm_num at this

/-- The two crossing circles cross transversally. -/
theorem transversal_crossedCircles (i j : Fin 2) (s t : ℝ)
    (h : crossedCircles i s = crossedCircles j t)
    (hne : ¬ (i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))) :
    LinearIndependent ℝ ![deriv (crossedCircles i) s, deriv (crossedCircles j) t] := by
  rw [linearIndependent_pair_iff, det_deriv_crossedCircles h hne]
  exact neg_ne_zero.2 (sin_ne_zero_of_crossedCircles h hne)

/-- The two crossing circles have no triple point. -/
theorem no_triple_crossedCircles (i j k : Fin 2) (s t u : ℝ)
    (h : crossedCircles i s = crossedCircles j t) (h' : crossedCircles j t = crossedCircles k u) :
    (i = j ∧ ∃ m : ℤ, s - t = m * (2 * Real.pi)) ∨ (j = k ∧ ∃ m : ℤ, t - u = m * (2 * Real.pi)) ∨
      (i = k ∧ ∃ m : ℤ, s - u = m * (2 * Real.pi)) :=
  no_triple_of_two (fun i _ _ h => crossedCircles_injective i h) i j k s t u h h'

/-- A choice of one branch at each of the two double points of the two crossing circles, made by
the sign of a number `σ`: for `σ > 0` the second circle is chosen at the double point
`(1/2, √3/2)` and the first circle at the double point `(1/2, -√3/2)`; for `σ < 0` it is the other
way round. -/
def crossedOver (σ : ℝ) (i : Fin 2) (s : ℝ) : Prop :=
  ((i : ℕ) : ℝ) + Real.cos s = 1 / 2 ∧ 0 < σ * (Real.sin s * (2 * ((i : ℕ) : ℝ) - 1))

/-- The chosen parameters of the two crossing circles are a set of points of the circles. -/
theorem crossedOver_periodic (σ : ℝ) (i : Fin 2) (t : ℝ) :
    crossedOver σ i (t + 2 * Real.pi) ↔ crossedOver σ i t := by
  unfold crossedOver
  rw [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- A point of one of the two crossing circles with abscissa `1/2` is a double point. -/
theorem crossedCircles_double_of_cos {i : Fin 2} {s : ℝ}
    (h : ((i : ℕ) : ℝ) + Real.cos s = 1 / 2) :
    ∃ j t, crossedCircles i s = crossedCircles j t ∧
      ¬ (i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) := by
  fin_cases i
  · refine ⟨1, Real.pi - s, circleAt_eq_iff.2 ⟨?_, ?_⟩, fun hx => absurd hx.1 (by decide)⟩
    · rw [Real.cos_pi_sub]
      simp only [Fin.isValue, Nat.cast_zero, Fin.val_one, Nat.cast_one] at h ⊢
      linarith
    · rw [Real.sin_pi_sub]
  · refine ⟨0, Real.pi - s, circleAt_eq_iff.2 ⟨?_, ?_⟩, fun hx => absurd hx.1 (by decide)⟩
    · rw [Real.cos_pi_sub]
      simp only [Fin.isValue, Fin.val_zero, Nat.cast_zero, Nat.cast_one] at h ⊢
      linarith
    · rw [Real.sin_pi_sub]

/-- A chosen parameter of the two crossing circles lies over a double point. -/
theorem crossedOver_crossing (σ : ℝ) (i : Fin 2) (s : ℝ) (h : crossedOver σ i s) :
    ∃ j t, crossedCircles i s = crossedCircles j t ∧
      ¬ (i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) :=
  crossedCircles_double_of_cos h.1

/-- Of the two parameters over a double point of the two crossing circles exactly one is
chosen. -/
theorem crossedOver_xor {σ : ℝ} (hσ : σ ≠ 0) (i j : Fin 2) (s t : ℝ)
    (h : crossedCircles i s = crossedCircles j t)
    (hne : ¬ (i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))) :
    crossedOver σ i s ↔ ¬ crossedOver σ j t := by
  obtain ⟨hij, h1, h2, h3, -⟩ := crossedCircles_double h hne
  have h3' : ((j : ℕ) : ℝ) + Real.cos t = 1 / 2 := by
    have := (circleAt_eq_iff.1 h).1
    linarith
  have hx : σ * (Real.sin s * (2 * ((i : ℕ) : ℝ) - 1)) ≠ 0 :=
    mul_ne_zero hσ (sin_ne_zero_of_crossedCircles h hne)
  have hy : σ * (Real.sin t * (2 * ((j : ℕ) : ℝ) - 1)) =
      -(σ * (Real.sin s * (2 * ((i : ℕ) : ℝ) - 1))) := by
    rw [h1, two_mul_sub_one_of_ne hij]
    ring
  unfold crossedOver
  rw [hy]
  constructor
  · rintro ⟨-, hpos⟩ ⟨-, hneg⟩
    linarith
  · intro hn
    refine ⟨h3, ?_⟩
    by_contra hle
    have hlt := lt_of_le_of_ne (not_lt.1 hle) hx
    exact hn ⟨h3', by linarith⟩

/-- The first of the two crossing circles passes through `(1/2, √3/2)` at the parameter `π / 3` and
the second at the parameter `π - π / 3`. -/
theorem crossedCircles_upper :
    crossedCircles 0 (Real.pi / 3) = !₂[1 / 2, Real.sqrt 3 / 2] ∧
      crossedCircles 1 (Real.pi - Real.pi / 3) = !₂[1 / 2, Real.sqrt 3 / 2] := by
  refine ⟨vec_ext ?_ ?_, vec_ext ?_ ?_⟩
  · show ((0 : Fin 2) : ℕ) + Real.cos (Real.pi / 3) = 1 / 2
    rw [Real.cos_pi_div_three]
    norm_num
  · show 0 + Real.sin (Real.pi / 3) = Real.sqrt 3 / 2
    rw [Real.sin_pi_div_three]
    ring
  · show ((1 : Fin 2) : ℕ) + Real.cos (Real.pi - Real.pi / 3) = 1 / 2
    rw [Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  · show 0 + Real.sin (Real.pi - Real.pi / 3) = Real.sqrt 3 / 2
    rw [Real.sin_pi_sub, Real.sin_pi_div_three]
    ring

/-- The first of the two crossing circles passes through `(1/2, -√3/2)` at the parameter `-(π / 3)`
and the second at the parameter `-(π - π / 3)`. -/
theorem crossedCircles_lower :
    crossedCircles 0 (-(Real.pi / 3)) = !₂[1 / 2, -(Real.sqrt 3 / 2)] ∧
      crossedCircles 1 (-(Real.pi - Real.pi / 3)) = !₂[1 / 2, -(Real.sqrt 3 / 2)] := by
  refine ⟨vec_ext ?_ ?_, vec_ext ?_ ?_⟩
  · show ((0 : Fin 2) : ℕ) + Real.cos (-(Real.pi / 3)) = 1 / 2
    rw [Real.cos_neg, Real.cos_pi_div_three]
    norm_num
  · show 0 + Real.sin (-(Real.pi / 3)) = -(Real.sqrt 3 / 2)
    rw [Real.sin_neg, Real.sin_pi_div_three]
    ring
  · show ((1 : Fin 2) : ℕ) + Real.cos (-(Real.pi - Real.pi / 3)) = 1 / 2
    rw [Real.cos_neg, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  · show 0 + Real.sin (-(Real.pi - Real.pi / 3)) = -(Real.sqrt 3 / 2)
    rw [Real.sin_neg, Real.sin_pi_sub, Real.sin_pi_div_three]
    ring

/-- The double points of the two crossing circles are `(1/2, √3/2)` and `(1/2, -√3/2)`. -/
theorem crossedCircles_double_iff (p : EuclideanSpace ℝ (Fin 2)) :
    (∃ i j s t, crossedCircles i s = p ∧ crossedCircles j t = p ∧
      ¬ (i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))) ↔
      p = !₂[1 / 2, Real.sqrt 3 / 2] ∨ p = !₂[1 / 2, -(Real.sqrt 3 / 2)] := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · rintro ⟨i, j, s, t, h1, h2, hne⟩
    obtain ⟨-, -, -, hx, hs2⟩ := crossedCircles_double (h1.trans h2.symm) hne
    have hfac : (Real.sin s - Real.sqrt 3 / 2) * (Real.sin s + Real.sqrt 3 / 2) = 0 := by
      nlinarith
    rw [← h1]
    rcases mul_eq_zero.1 hfac with h | h
    · left
      refine vec_ext hx ?_
      show 0 + Real.sin s = Real.sqrt 3 / 2
      linarith
    · right
      refine vec_ext hx ?_
      show 0 + Real.sin s = -(Real.sqrt 3 / 2)
      linarith
  · have hne : ∀ s t : ℝ, ¬ ((0 : Fin 2) = 1 ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) :=
      fun s t h => absurd h.1 (by decide)
    rintro (rfl | rfl)
    · exact ⟨0, 1, _, _, crossedCircles_upper.1, crossedCircles_upper.2, hne _ _⟩
    · exact ⟨0, 1, _, _, crossedCircles_lower.1, crossedCircles_lower.2, hne _ _⟩

end PlaneCurve

end Diagram
