/-
Polar coordinates of the plane about a point, and two plane diagrams that turn around a point.
-/
import Canon.Lemmas.Diagram.PlaneExamples
import Mathlib.Topology.Instances.Int

/-!
# Curves in polar coordinates

* `Diagram.Example.polar_inj`: distance and angle, modulo `2π`, of a nonzero vector are unique.
* `Diagram.Example.polar_angle_sub_const`: two continuous angles along one curve differ by a
  constant.
* `Diagram.Example.movedRoundPlane c`: the round circle moved by the vector `c`.
* `Diagram.Example.doublePlane`: the curve `t ↦ (2 + cos t) (cos 2t, sin 2t)`, which turns twice
  around the origin and has one crossing.
-/

noncomputable section

namespace Diagram

namespace Example

open Set

open scoped ContDiff

/-- A nonzero vector has one length and, up to `2π`, one angle. -/
theorem polar_inj {r r' a b : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h : r • roundCurve a = r' • roundCurve b) :
    r = r' ∧ ∃ k : ℤ, a - b = k * (2 * Real.pi) := by
  have hc : r * Real.cos a = r' * Real.cos b := congrFun (congrArg WithLp.ofLp h) 0
  have hs : r * Real.sin a = r' * Real.sin b := congrFun (congrArg WithLp.ofLp h) 1
  have hsq : r ^ 2 = r' ^ 2 := by
    linear_combination (r * Real.cos a + r' * Real.cos b) * hc +
      (r * Real.sin a + r' * Real.sin b) * hs - r ^ 2 * Real.sin_sq_add_cos_sq a +
      r' ^ 2 * Real.sin_sq_add_cos_sq b
  obtain rfl : r = r' := (pow_left_inj₀ hr.le hr'.le two_ne_zero).1 hsq
  exact ⟨rfl, Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (mul_left_cancel₀ hr.ne' hc)
    (mul_left_cancel₀ hr.ne' hs)⟩

/-- Two continuous angles along one curve differ by a constant. -/
theorem polar_angle_sub_const {ρ ρ' θ θ' : ℝ → ℝ} (hθ : Continuous θ) (hθ' : Continuous θ')
    (hρ : ∀ t, 0 < ρ t) (hρ' : ∀ t, 0 < ρ' t)
    (h : ∀ t, ρ t • roundCurve (θ t) = ρ' t • roundCurve (θ' t)) (t : ℝ) :
    θ t - θ' t = θ 0 - θ' 0 := by
  choose k hk using fun t => (polar_inj (hρ t) (hρ' t) (h t)).2
  have hcont : Continuous fun t => (k t : ℝ) := by
    have heq : (fun t => (k t : ℝ)) = fun t => (θ t - θ' t) / (2 * Real.pi) := by
      funext t
      rw [hk t, mul_div_cancel_right₀ _ (by positivity)]
    rw [heq]
    exact (hθ.sub hθ').div_const _
  have hk' : Continuous k := Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 hcont
  rw [hk t, hk 0, PreconnectedSpace.constant inferInstance hk' (x := t) (y := 0)]

/-- The round circle moved by the vector `c`, as a diagram without crossings. -/
def movedRoundPlane (c : EuclideanSpace ℝ (Fin 2)) : PlaneDiagram 1 where
  toFun _ t := c + roundCurve t
  contDiff' _ := contDiff_const.add contDiff_roundCurve
  periodic' _ t := by simp only [periodic_roundCurve t]
  deriv_ne_zero' _ t := by
    rw [((hasDerivAt_roundCurve t).const_add c).deriv, ← (hasDerivAt_roundCurve t).deriv]
    exact deriv_roundCurve_ne_zero t
  transversal' i j _ _ h hne :=
    absurd ⟨Subsingleton.elim i j, roundCurve_injective (add_left_cancel h)⟩ hne
  no_triple' i j _ _ _ _ h _ :=
    Or.inl ⟨Subsingleton.elim i j, roundCurve_injective (add_left_cancel h)⟩
  IsOver _ _ := False
  isOver_periodic' _ _ := Iff.rfl
  isOver_crossing' _ _ h := h.elim
  isOver_xor' i j _ _ h hne :=
    absurd ⟨Subsingleton.elim i j, roundCurve_injective (add_left_cancel h)⟩ hne

/-- The component of `movedRoundPlane c` is `t ↦ c + roundCurve t`. -/
theorem movedRoundPlane_apply (c : EuclideanSpace ℝ (Fin 2)) (i : Fin 1) (t : ℝ) :
    movedRoundPlane c i t = c + roundCurve t := rfl

/-- The moved round circle has no crossing. -/
theorem movedRoundPlane_crossings (c : EuclideanSpace ℝ (Fin 2)) :
    (movedRoundPlane c).crossings = ∅ := by
  ext p
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨i, j, s, t, h1, h2, hne⟩
  exact hne ⟨Subsingleton.elim i j,
    roundCurve_injective (add_left_cancel (h1.trans h2.symm))⟩

/-- The curve `t ↦ (2 + cos t) (cos 2t, sin 2t)`, which turns twice around the origin. -/
def doubleCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) := (2 + Real.cos t) • roundCurve (2 * t)

/-- The radius of `doubleCurve` is positive. -/
theorem two_add_cos_pos (t : ℝ) : 0 < 2 + Real.cos t := by linarith [Real.neg_one_le_cos t]

/-- The velocity of `doubleCurve`. -/
theorem hasDerivAt_doubleCurve (t : ℝ) :
    HasDerivAt doubleCurve
      (!₂[-Real.sin t * Real.cos (2 * t) + (2 + Real.cos t) * (-Real.sin (2 * t) * 2),
        -Real.sin t * Real.sin (2 * t) + (2 + Real.cos t) * (Real.cos (2 * t) * 2)] :
        EuclideanSpace ℝ (Fin 2)) t := by
  have hr : HasDerivAt (fun t => 2 + Real.cos t) (-Real.sin t) t :=
    (Real.hasDerivAt_cos t).const_add 2
  have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact hr.mul h2.cos
  · exact hr.mul h2.sin

/-- At a double point of `doubleCurve` the cosine vanishes and the sines are opposite. -/
theorem doubleCurve_double_point {s t : ℝ} (h : doubleCurve s = doubleCurve t)
    (hne : ¬ ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    Real.cos s = 0 ∧ Real.cos t = 0 ∧ Real.sin s = -Real.sin t := by
  obtain ⟨h1, k, hk⟩ := polar_inj (two_add_cos_pos s) (two_add_cos_pos t) h
  have hst : s = t + k * Real.pi := by linarith
  have hodd : Odd k := by
    rcases Int.even_or_odd k with ⟨j, hj⟩ | ho
    · exact absurd ⟨j, by rw [hst, hj]; push_cast; ring⟩ hne
    · exact ho
  have hc : Real.cos s = -Real.cos t := by
    rw [hst, Real.cos_add_int_mul_pi, hodd.neg_one_zpow]; ring
  have hsn : Real.sin s = -Real.sin t := by
    rw [hst, Real.sin_add_int_mul_pi, hodd.neg_one_zpow]; ring
  exact ⟨by linarith, by linarith, hsn⟩

/-- Where the cosine vanishes, the sine is `1` or `-1`. -/
theorem sin_eq_one_or_neg_one {t : ℝ} (h : Real.cos t = 0) : Real.sin t = 1 ∨ Real.sin t = -1 := by
  have h1 := Real.sin_sq_add_cos_sq t
  rw [h] at h1
  exact mul_self_eq_one_iff.1 (by linarith [sq (Real.sin t)])

/-- Parameters half a turn apart are different points of the circle. -/
theorem not_exists_add_pi (t : ℝ) : ¬ ∃ k : ℤ, t - (t + Real.pi) = k * (2 * Real.pi) := by
  rintro ⟨k, hk⟩
  have h1 : ((2 * k : ℤ) : ℝ) = -1 := by
    push_cast
    exact mul_right_cancel₀ Real.pi_pos.ne' (by linarith)
  have h2 : (2 * k : ℤ) = -1 := by exact_mod_cast h1
  omega

/-- The plane diagram of `doubleCurve`: one component and one crossing. -/
def doublePlane : PlaneDiagram 1 where
  toFun _ := doubleCurve
  contDiff' _ := (contDiff_const.add Real.contDiff_cos).smul
    (contDiff_roundCurve.comp (contDiff_const.mul contDiff_id))
  periodic' _ t := by
    simp only [doubleCurve, Real.cos_add_two_pi]
    rw [show 2 * (t + 2 * Real.pi) = 2 * t + ((2 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      periodic_roundCurve.int_mul 2 (2 * t)]
  deriv_ne_zero' _ t := by
    rw [(hasDerivAt_doubleCurve t).deriv]
    intro h0
    have h1 : -Real.sin t * Real.cos (2 * t) + (2 + Real.cos t) * (-Real.sin (2 * t) * 2) = 0 :=
      congrFun (congrArg WithLp.ofLp h0) 0
    have h2 : -Real.sin t * Real.sin (2 * t) + (2 + Real.cos t) * (Real.cos (2 * t) * 2) = 0 :=
      congrFun (congrArg WithLp.ofLp h0) 1
    have h3 : Real.sin t ^ 2 + 4 * (2 + Real.cos t) ^ 2 = 0 := by
      linear_combination (-Real.sin t * Real.cos (2 * t) +
          (2 + Real.cos t) * (-Real.sin (2 * t) * 2)) * h1 +
        (-Real.sin t * Real.sin (2 * t) + (2 + Real.cos t) * (Real.cos (2 * t) * 2)) * h2 -
        (Real.sin t ^ 2 + 4 * (2 + Real.cos t) ^ 2) * Real.sin_sq_add_cos_sq (2 * t)
    nlinarith [two_add_cos_pos t, sq_nonneg (Real.sin t)]
  transversal' i j s t h hne := by
    have hne' : ¬ ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun hk => hne ⟨Subsingleton.elim i j, hk⟩
    obtain ⟨hcs, hct, hsn⟩ := doubleCurve_double_point h hne'
    refine linearIndependent_of_planeDet_ne_zero ?_
    rw [(hasDerivAt_doubleCurve s).deriv, (hasDerivAt_doubleCurve t).deriv]
    simp only [planeDet]
    have h2s : Real.cos (2 * s) = -1 := by rw [Real.cos_two_mul, hcs]; norm_num
    have h2t : Real.cos (2 * t) = -1 := by rw [Real.cos_two_mul, hct]; norm_num
    have e2s : Real.sin (2 * s) = 0 := by rw [Real.sin_two_mul, hcs]; ring
    have e2t : Real.sin (2 * t) = 0 := by rw [Real.sin_two_mul, hct]; ring
    simp [hcs, hct, h2s, h2t, e2s, e2t]
    rcases sin_eq_one_or_neg_one hct with e | e <;> rw [hsn, e] <;> norm_num
  no_triple' i j k s t u h h' := by
    by_contra hcon
    obtain ⟨h1, h2, h3⟩ := not_or.1 hcon |>.imp_right not_or.1
    obtain ⟨hcs, -, hst⟩ := doubleCurve_double_point h
      (fun hk => h1 ⟨Subsingleton.elim i j, hk⟩)
    obtain ⟨-, hcu, htu⟩ := doubleCurve_double_point h'
      (fun hk => h2 ⟨Subsingleton.elim j k, hk⟩)
    exact h3 ⟨Subsingleton.elim i k,
      Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (hcs.trans hcu.symm) (by rw [hst, htu, neg_neg])⟩
  IsOver _ t := Real.cos t = 0 ∧ Real.sin t = 1
  isOver_periodic' _ t := by rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
  isOver_crossing' i s h := by
    refine ⟨i, s + Real.pi, ?_, fun hp => not_exists_add_pi s hp.2⟩
    simp only [doubleCurve, Real.cos_add_pi, h.1, neg_zero]
    rw [mul_add, periodic_roundCurve (2 * s)]
  isOver_xor' i j s t h hne := by
    obtain ⟨hcs, hct, hsn⟩ := doubleCurve_double_point h
      (fun hk => hne ⟨Subsingleton.elim i j, hk⟩)
    rcases sin_eq_one_or_neg_one hct with e | e
    · simp [hcs, hct, hsn, e]; norm_num
    · simp [hcs, hct, hsn, e]; norm_num

/-- The component of `doublePlane` is `doubleCurve`. -/
theorem doublePlane_apply (i : Fin 1) (t : ℝ) : doublePlane i t = doubleCurve t := rfl

/-- The crossing of `doublePlane` is the point `(-2, 0)`. -/
theorem crossings_doublePlane : doublePlane.crossings = {(2 : ℝ) • roundCurve Real.pi} := by
  ext p
  simp only [mem_singleton_iff]
  have hval : ∀ t, Real.cos t = 0 → doubleCurve t = (2 : ℝ) • roundCurve Real.pi := by
    intro t ht
    have h2 : Real.cos (2 * t) = -1 := by rw [Real.cos_two_mul, ht]; norm_num
    have e2 : Real.sin (2 * t) = 0 := by rw [Real.sin_two_mul, ht]; ring
    simp [doubleCurve, roundCurve, ht, h2, e2]
  constructor
  · rintro ⟨i, j, s, t, h1, h2, hne⟩
    obtain ⟨hcs, -, -⟩ := doubleCurve_double_point (h1.trans h2.symm)
      (fun hk => hne ⟨Subsingleton.elim i j, hk⟩)
    rw [← h1]
    exact hval s hcs
  · rintro rfl
    exact ⟨0, 0, Real.pi / 2, Real.pi / 2 + Real.pi, hval _ Real.cos_pi_div_two,
      hval _ (by rw [Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]),
      fun hp => not_exists_add_pi _ hp.2⟩

end Example

end Diagram

end
