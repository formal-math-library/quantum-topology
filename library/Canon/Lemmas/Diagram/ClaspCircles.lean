/-
Round circles centred on a line cross a thin box about the line as graphs.
-/
import Canon.Lemmas.Diagram.ClaspStrands

/-!
# Circles through a box

Circles of the plane with centres `(a i, y₀)` on a horizontal line and radii `R i` meet a thin
box `[x₁, x₂] × [y₀ - η, y₀ + η]` about a segment of the line in short arcs near the ends
`(a i ± R i, y₀)` of their diameters that lie in the segment; these arcs are graphs
`x = a i ± √(R i ^ 2 - (y - y₀) ^ 2)` of functions with increments bounded by the increments of
`y`.  So the circles are in strand position in the box
(`Diagram.ClaspPosition.isStrandPosition_circles`), provided that every end of a diameter is
either well inside or well outside the segment and that no circle has both ends inside.
-/

open Set Real

noncomputable section

namespace Diagram

namespace ClaspPosition

/-- For `|t| ≤ η ≤ R / 2` the half-chord `√(R² - t²)` lies between `R - η / 2` and `R`. -/
theorem sqrt_sq_sub_sq_mem {R η t : ℝ} (hη : 0 < η) (hR : 2 * η ≤ R) (ht : |t| ≤ η) :
    R - η / 2 ≤ √(R ^ 2 - t ^ 2) ∧ √(R ^ 2 - t ^ 2) ≤ R := by
  have ht2 : t ^ 2 ≤ η ^ 2 := by
    rw [← sq_abs t]
    exact pow_le_pow_left₀ (abs_nonneg t) ht 2
  constructor
  · have h := Real.sqrt_le_sqrt (by nlinarith : (R - η / 2) ^ 2 ≤ R ^ 2 - t ^ 2)
    rwa [Real.sqrt_sq (by linarith)] at h
  · rw [Real.sqrt_le_left (by linarith)]
    nlinarith [sq_nonneg t]

/-- A point `(R c, R s)` of the circle of radius `R` about the origin whose ordinate is at most
`η ≤ R / 2` in absolute value lies on one of the two halves `x = σ √(R² - y²)`, `σ = ± 1`. -/
theorem exists_sign_of_abs_mul_le {R η c s : ℝ} (hη : 0 < η) (hR : 2 * η ≤ R)
    (hcs : c ^ 2 + s ^ 2 = 1) (hs : |R * s| ≤ η) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * c ∧ R * c = σ * √(R ^ 2 - (R * s) ^ 2) := by
  have hR0 : 0 < R := by linarith
  have hroot := sqrt_sq_sub_sq_mem hη hR hs
  have hsq : (R * c) ^ 2 = R ^ 2 - (R * s) ^ 2 := by linear_combination R ^ 2 * hcs
  have hpos : 0 < √(R ^ 2 - (R * s) ^ 2) := lt_of_lt_of_le (by linarith) hroot.1
  have habs : |R * c| = √(R ^ 2 - (R * s) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs, hsq]
  rcases lt_trichotomy c 0 with hc | hc | hc
  · refine ⟨-1, Or.inr rfl, by linarith, ?_⟩
    rw [← habs, abs_of_neg (mul_neg_of_pos_of_neg hR0 hc)]
    ring
  · rw [hc, mul_zero, abs_zero] at habs
    linarith
  · refine ⟨1, Or.inl rfl, by linarith, ?_⟩
    rw [← habs, abs_of_pos (mul_pos hR0 hc), one_mul]

/-- **Circles through a box.**  Let circles of the plane have their centres `(a i, y₀)` on a
horizontal line and radii `R i ≥ 2 η`, and let `k` ends `(a (st j) + σ j * R (st j), y₀)` of
their horizontal diameters, on different circles and listed from left to right with gaps of
more than `η`, lie in the segment `[x₁ + η, x₂ - η]` of the line, while all other ends are not
within `η` of the segment `[x₁, x₂]`.  Then the circles are in strand position in the box
`[x₁, x₂] × [y₀ - η, y₀ + η]`, with the strands `x = a (st j) + σ j √(R (st j)² - (y - y₀)²)`,
which have increments bounded by those of `y`. -/
theorem isStrandPosition_circles {n k : ℕ} {a R : Fin n → ℝ} {x₁ x₂ y₀ η : ℝ}
    {st : Fin k → Fin n} {σ : Fin k → ℝ} (hη : 0 < η) (hR : ∀ i, 2 * η ≤ R i)
    (hst : Function.Injective st) (hσ : ∀ j, σ j = 1 ∨ σ j = -1)
    (hin : ∀ j, x₁ + η ≤ a (st j) + σ j * R (st j) ∧ a (st j) + σ j * R (st j) + η ≤ x₂)
    (hout : ∀ i s, s = 1 ∨ s = -1 → x₁ - η < a i + s * R i → a i + s * R i < x₂ + η →
      ∃ j, st j = i ∧ σ j = s)
    (hord : ∀ j j', j < j' → a (st j) + σ j * R (st j) + η < a (st j') + σ j' * R (st j')) :
    IsStrandPosition (fun i s => a i + R i * cos (2 * π * s))
      (fun i s => y₀ + R i * sin (2 * π * s)) x₁ x₂ y₀ η k st
      (fun j y => a (st j) + σ j * √(R (st j) ^ 2 - (y - y₀) ^ 2)) 1 σ := by
  have hR0 : ∀ i, 0 < R i := fun i => by linarith [hR i]
  have habs : ∀ y ∈ Icc (y₀ - η) (y₀ + η), |y - y₀| ≤ η := fun y hy => by
    rw [abs_le]
    constructor <;> linarith [hy.1, hy.2]
  -- a point of a circle in the box lies on a listed half of the circle
  have key : ∀ i θ, a i + R i * cos (2 * π * θ) ∈ Icc x₁ x₂ →
      y₀ + R i * sin (2 * π * θ) ∈ Icc (y₀ - η) (y₀ + η) →
      ∃ j, st j = i ∧ 0 < σ j * cos (2 * π * θ) ∧
        R i * cos (2 * π * θ) = σ j * √(R i ^ 2 - (R i * sin (2 * π * θ)) ^ 2) := by
    intro i θ hx hy
    have hs : |R i * sin (2 * π * θ)| ≤ η := by
      rw [abs_le]
      constructor <;> linarith [hy.1, hy.2]
    obtain ⟨s, hs1, hs2, hs3⟩ := exists_sign_of_abs_mul_le hη (hR i) (cos_sq_add_sin_sq _) hs
    have hroot := sqrt_sq_sub_sq_mem hη (hR i) hs
    have hclose : a i + R i * cos (2 * π * θ) - η / 2 ≤ a i + s * R i ∧
        a i + s * R i ≤ a i + R i * cos (2 * π * θ) + η / 2 := by
      rw [hs3]
      rcases hs1 with rfl | rfl
      · constructor <;> linarith [hroot.1, hroot.2]
      · constructor <;> linarith [hroot.1, hroot.2]
    obtain ⟨j, hj, hσj⟩ := hout i s hs1 (by linarith [hx.1, hclose.1])
      (by linarith [hx.2, hclose.2])
    exact ⟨j, hj, by rw [hσj]; exact hs2, by rw [hσj]; exact hs3⟩
  -- the strands stay close to the ends of the diameters
  have hclose : ∀ j, ∀ y ∈ Icc (y₀ - η) (y₀ + η),
      a (st j) + σ j * R (st j) - η / 2 ≤ a (st j) + σ j * √(R (st j) ^ 2 - (y - y₀) ^ 2) ∧
      a (st j) + σ j * √(R (st j) ^ 2 - (y - y₀) ^ 2) ≤ a (st j) + σ j * R (st j) + η / 2 := by
    intro j y hy
    have hroot := sqrt_sq_sub_sq_mem hη (hR (st j)) (habs y hy)
    rcases hσ j with h | h <;> rw [h] <;> constructor <;> linarith [hroot.1, hroot.2]
  have hnn : ∀ j, ∀ y ∈ Icc (y₀ - η) (y₀ + η), 0 ≤ R (st j) ^ 2 - (y - y₀) ^ 2 := by
    intro j y hy
    have h1 := habs y hy
    have h2 : (y - y₀) ^ 2 ≤ η ^ 2 := by
      rw [← sq_abs (y - y₀)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith [hR (st j)]
  refine ⟨hst, fun i θ hx hy => ?_, fun j y hy => ?_, fun j y hy y' hy' => ?_,
    fun j y hy => ?_, fun y hy j j' hjj' => ?_, hσ, fun j θ hx hy => ?_⟩
  · obtain ⟨j, hj, -, h3⟩ := key i θ hx hy
    refine ⟨j, hj.symm, ?_⟩
    show a i + R i * cos (2 * π * θ) =
      a (st j) + σ j * √(R (st j) ^ 2 - (y₀ + R i * sin (2 * π * θ) - y₀) ^ 2)
    rw [hj, add_sub_cancel_left, h3]
  · have hRj := hR0 (st j)
    have hσ2 : σ j ^ 2 = 1 := by
      rcases hσ j with h | h <;> rw [h] <;> norm_num
    obtain ⟨t, ht1, ht2⟩ := Knot.exists_cos_eq_sin_eq
      (x := σ j * √(R (st j) ^ 2 - (y - y₀) ^ 2) / R (st j)) (y := (y - y₀) / R (st j)) (by
        rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (hnn j y hy), hσ2]
        field_simp
        ring)
    refine ⟨t / (2 * π), ?_, ?_⟩
    · show a (st j) + R (st j) * cos (2 * π * (t / (2 * π))) = _
      rw [mul_div_cancel₀ _ two_pi_pos.ne', ht1]
      field_simp
    · show y₀ + R (st j) * sin (2 * π * (t / (2 * π))) = y
      rw [mul_div_cancel₀ _ two_pi_pos.ne', ht2]
      field_simp
      ring
  · have hp := sqrt_sq_sub_sq_mem hη (hR (st j)) (habs y hy)
    have hq := sqrt_sq_sub_sq_mem hη (hR (st j)) (habs y' hy')
    have hp2 := Real.sq_sqrt (hnn j y hy)
    have hq2 := Real.sq_sqrt (hnn j y' hy')
    set p := √(R (st j) ^ 2 - (y - y₀) ^ 2) with hpdef
    set q := √(R (st j) ^ 2 - (y' - y₀) ^ 2) with hqdef
    have hpq : 0 < p + q := by linarith [hR (st j)]
    have e : (p - q) * (p + q) = (y' - y) * (y + y' - 2 * y₀) := by
      have : (p - q) * (p + q) = p ^ 2 - q ^ 2 := by ring
      rw [this, hp2, hq2]
      ring
    have hsum : |y + y' - 2 * y₀| ≤ p + q := by
      have h1 := abs_le.1 (habs y hy)
      have h2 := abs_le.1 (habs y' hy')
      rw [abs_le]
      constructor <;> linarith [hR (st j)]
    have hle : |p - q| ≤ |y' - y| := by
      have h1 : |p - q| * (p + q) = |y' - y| * |y + y' - 2 * y₀| := by
        rw [← abs_mul, ← e, abs_mul, abs_of_pos hpq]
      have h2 : |p - q| * (p + q) ≤ |y' - y| * (p + q) := by
        rw [h1]
        exact mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
      exact le_of_mul_le_mul_right h2 hpq
    have hσ1 : |σ j| = 1 := by
      rcases hσ j with h | h <;> rw [h] <;> simp
    have e2 : a (st j) + σ j * p - (a (st j) + σ j * q) = σ j * (p - q) := by ring
    show |a (st j) + σ j * p - (a (st j) + σ j * q)| ≤ 1 * |y - y'|
    rw [e2, abs_mul, hσ1, one_mul, one_mul, abs_sub_comm y y']
    exact hle
  · obtain ⟨h1, h2⟩ := hclose j y hy
    obtain ⟨h3, h4⟩ := hin j
    exact ⟨by linarith, by linarith⟩
  · have h1 := (hclose j y hy).2
    have h2 := (hclose j' y hy).1
    have h3 := hord j j' hjj'
    show a (st j) + σ j * √(R (st j) ^ 2 - (y - y₀) ^ 2) <
      a (st j') + σ j' * √(R (st j') ^ 2 - (y - y₀) ^ 2)
    linarith
  · obtain ⟨j', hj', hpos, -⟩ := key (st j) θ hx hy
    rw [hst hj'] at hpos
    have hd : HasDerivAt (fun s => y₀ + R (st j) * sin (2 * π * s))
        (R (st j) * (cos (2 * π * θ) * (2 * π))) θ := by
      have h1 : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) θ := by
        simpa using (hasDerivAt_id θ).const_mul (2 * π)
      exact (((hasDerivAt_sin _).comp θ h1).const_mul _).const_add _
    show 0 < σ j * deriv (fun s => y₀ + R (st j) * sin (2 * π * s)) θ
    rw [hd.deriv]
    have := mul_pos (mul_pos hpos (hR0 (st j))) two_pi_pos
    linarith [this]

end ClaspPosition

end Diagram
