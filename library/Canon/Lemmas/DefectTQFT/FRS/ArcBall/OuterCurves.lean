/-
The curves and squares of the closed straight diagram outside the unit ball.
-/
import Canon.Lemmas.DefectTQFT.FRS.ArcBall.ClosingFigure
import Canon.Lemmas.DefectTQFT.FRS.ArcBall.Inversion

/-!
# The part of a closed straight diagram outside the ball

Three curves in the plane of the first and third axes: from the two ends of the diameter outwards
along the left side, parametrised evenly in the depth of the inverted ball, and along the right
side back.

## Main definitions

* `DefectTQFT.ArcBall.outerCurve`, `DefectTQFT.ArcBall.outerSquare`: the curves and the squares.

## Main results

* `DefectTQFT.ArcBall.one_lt_radSq_outerCurve`, `DefectTQFT.ArcBall.outerCurve_eq_iff`: they are
  outside the ball and disjoint.
* `DefectTQFT.ArcBall.outerCurve_square`: they meet the squares only at their ends.
-/

open RibbonGraphB Set Filter
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.ArcBall

/-- The first coordinates along the three curves. -/
def outerParam : Fin 3 → ℝ → ℝ :=
  ![fun s => (1 - 3 / 7 * s)⁻¹, fun s => -(1 - 3 / 7 * s)⁻¹, fun s => 7 / 4 - 7 / 2 * s]

/-- The heights of the three curves. -/
def outerHeight : Fin 3 → ℝ → ℝ :=
  ![leftHeight, leftHeight, rightHeight]

/-- The three curves. -/
def outerCurve (r : Fin 3) (s : ℝ) : ℝ × ℝ × ℝ :=
  planeCurve (outerHeight r) (outerParam r s)

/-- The two squares. -/
def outerSquare : Fin 2 → ℝ × ℝ → ℝ × ℝ × ℝ :=
  ![startSquare, stopSquare]

theorem one_sub_pos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : (0 : ℝ) < 1 - 3 / 7 * s := by
  linarith [hs.2]

theorem inv_one_sub_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (1 - 3 / 7 * s)⁻¹ ∈ Icc (1 : ℝ) (7 / 4) := by
  have h := one_sub_pos hs
  refine ⟨(one_le_inv₀ h).2 (by linarith [hs.1]), ?_⟩
  rw [inv_le_comm₀ h (by norm_num)]
  norm_num
  linarith [hs.2]

theorem leftHeight_mem (u : ℝ) : leftHeight u ∈ Icc (-(1 / 32) : ℝ) 0 := by
  have h := closingBump_mem u
  constructor <;> simp only [leftHeight] <;> linarith [h.1, h.2]

theorem rightHeight_le (u : ℝ) : rightHeight u ≤ -4 := by
  have h := closingBump_mem u
  simp only [rightHeight]
  linarith [h.2]

theorem differentiable_outerHeight (r : Fin 3) : Differentiable ℝ (outerHeight r) := by
  fin_cases r
  · exact contDiff_leftHeight.differentiable (by simp)
  · exact contDiff_leftHeight.differentiable (by simp)
  · exact contDiff_rightHeight.differentiable (by simp)

theorem contDiffAt_outerParam (r : Fin 3) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (outerParam r) s := by
  have h : ContDiffAt ℝ ∞ (fun s : ℝ => (1 - 3 / 7 * s)⁻¹) s :=
    (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).inv (one_sub_pos hs).ne'
  fin_cases r
  · exact h
  · exact h.neg
  · exact contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)

theorem contDiffAt_outerCurve (r : Fin 3) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (outerCurve r) s := by
  have h : ContDiff ℝ ∞ (outerHeight r) := by
    fin_cases r
    · exact contDiff_leftHeight
    · exact contDiff_leftHeight
    · exact contDiff_rightHeight
  exact (contDiff_id.prodMk (contDiff_const.prodMk h)).contDiffAt.comp s
    (contDiffAt_outerParam r hs)

/-- The speeds of the three parameters do not vanish, and their signs. -/
theorem deriv_outerParam (r : Fin 3) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < (![1, -1, -1] : Fin 3 → ℝ) r * deriv (outerParam r) s := by
  have h : HasDerivAt (fun s : ℝ => (1 - 3 / 7 * s)⁻¹)
      (3 / 7 / (1 - 3 / 7 * s) ^ 2) s := by
    simpa using (((hasDerivAt_id s).const_mul (3 / 7 : ℝ)).const_sub 1).fun_inv (one_sub_pos hs).ne'
  have hp : (0 : ℝ) < 3 / 7 / (1 - 3 / 7 * s) ^ 2 := by
    have := one_sub_pos hs
    positivity
  fin_cases r
  · simpa [outerParam, h.deriv] using hp
  · simpa [outerParam, h.fun_neg.deriv] using hp
  · simp [outerParam, deriv_const_sub]

theorem deriv_outerCurve (r : Fin 3) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    deriv (outerCurve r) s =
      deriv (outerParam r) s • ((1 : ℝ), (0 : ℝ), deriv (outerHeight r) (outerParam r s)) := by
  have h := (differentiable_planeCurve (differentiable_outerHeight r)
    (outerParam r s)).hasDerivAt.scomp s
      ((contDiffAt_outerParam r hs).differentiableAt (by simp)).hasDerivAt
  rw [show outerCurve r = planeCurve (outerHeight r) ∘ outerParam r from rfl, h.deriv,
    deriv_planeCurve (differentiable_outerHeight r)]

/-- The curves lie outside the ball, on the sphere only where the first two begin. -/
theorem one_lt_radSq_outerCurve (r : Fin 3) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : r ≠ 2 → s ≠ 0) : 1 < radSq (outerCurve r s) := by
  have hi : s ≠ 0 → 1 < (1 - 3 / 7 * s)⁻¹ := fun hne =>
    (one_lt_inv₀ (one_sub_pos hs)).2 (by linarith [lt_of_le_of_ne hs.1 (Ne.symm hne)])
  fin_cases r <;> simp only [outerCurve, planeCurve, radSq, outerParam, outerHeight]
  · have h1 := hi (h (by decide))
    simp
    rw [← inv_pow]
    nlinarith [sq_nonneg (leftHeight (1 - 3 / 7 * s)⁻¹)]
  · have h1 := hi (h (by decide))
    simp
    rw [← inv_pow]
    nlinarith [sq_nonneg (leftHeight (-(1 - 3 / 7 * s)⁻¹))]
  · simp
    nlinarith [rightHeight_le (7 / 4 - 7 / 2 * s), sq_nonneg (7 / 4 - 7 / 2 * s : ℝ)]

theorem one_le_radSq_outerCurve (r : Fin 3) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    1 ≤ radSq (outerCurve r s) := by
  by_cases h : r ≠ 2 → s ≠ 0
  · exact (one_lt_radSq_outerCurve r hs h).le
  · push Not at h
    obtain ⟨hr, rfl⟩ := h
    have hz : leftHeight 1 = 0 := by
      simp [leftHeight, closingBump_eq_zero (u := 1) ⟨by norm_num, by norm_num⟩]
    have hz' : leftHeight (-1) = 0 := by
      simp [leftHeight, closingBump_eq_zero (u := -1) ⟨by norm_num, by norm_num⟩]
    fin_cases r <;> simp_all [outerCurve, planeCurve, radSq, outerParam, outerHeight]

/-- Near their beginning the first two curves run along the diameter. -/
theorem outerCurve_start (r : Fin 3) (hr : r ≠ 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 6)) :
    outerCurve r s = ((if r = 0 then 1 else -1) * (1 - 3 / 7 * s)⁻¹, 0, 0) := by
  have h1 : (1 - 3 / 7 * s)⁻¹ ≤ (13 / 12 : ℝ) := by
    rw [inv_le_comm₀ (by linarith [hs.2]) (by norm_num)]
    norm_num
    linarith [hs.2]
  have h0 : (1 : ℝ) ≤ (1 - 3 / 7 * s)⁻¹ := (one_le_inv₀ (by linarith [hs.2])).2 (by linarith [hs.1])
  have hz : ∀ u ∈ Icc (-(19 / 12) : ℝ) (13 / 12), leftHeight u = 0 := fun u hu => by
    simp [leftHeight, closingBump_eq_zero hu]
  fin_cases r
  · simp [outerCurve, planeCurve, outerParam, outerHeight, hz _ ⟨by linarith, h1⟩]
  · simp [outerCurve, planeCurve, outerParam, outerHeight,
      hz _ (show -(1 - 3 / 7 * s)⁻¹ ∈ Icc (-(19 / 12) : ℝ) (13 / 12) from
        ⟨by linarith, by linarith⟩)]
  · exact absurd rfl hr

/-- The curves are disjoint and injective. -/
theorem outerCurve_eq_iff {r r' : Fin 3} {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (h : outerCurve r s = outerCurve r' s') : r = r' ∧ s = s' := by
  have a := inv_one_sub_mem hs
  have a' := inv_one_sub_mem hs'
  simp only [outerCurve, planeCurve, Prod.mk.injEq] at h
  have inj : ∀ {x y : ℝ}, (1 - 3 / 7 * x)⁻¹ = (1 - 3 / 7 * y)⁻¹ → x = y := fun {x y} e => by
    linarith [inv_inj.1 e]
  obtain ⟨hu, -, hH⟩ := h
  fin_cases r <;> fin_cases r' <;> simp [outerParam, outerHeight] at hu hH ⊢
  all_goals first
    | exact inj hu
    | linarith [a.1, a'.1]
    | linarith [(leftHeight_mem (1 - 3 / 7 * s)⁻¹).1, (leftHeight_mem (-(1 - 3 / 7 * s)⁻¹)).1,
        rightHeight_le (7 / 4 - 7 / 2 * s'), (leftHeight_mem (1 - 3 / 7 * s')⁻¹).1,
        (leftHeight_mem (-(1 - 3 / 7 * s')⁻¹)).1, rightHeight_le (7 / 4 - 7 / 2 * s)]

theorem contDiff_outerSquare (c : Fin 2) : ContDiff ℝ ∞ (outerSquare c) := by
  have h : ContDiff ℝ ∞ fun q : ℝ × ℝ => -sideProfile (q.1 / 2) :=
    (contDiff_sideProfile.comp (contDiff_fst.div_const 2)).neg
  fin_cases c
  · exact (contDiff_const.sub contDiff_snd).prodMk (contDiff_const.prodMk h)
  · exact (contDiff_const.sub (contDiff_snd.div_const 4)).prodMk (contDiff_const.prodMk h)

/-- The speeds of the squares along their first direction and along their second. -/
def squareRate : Fin 2 → ℝ :=
  ![1, 1 / 4]

theorem fderiv_outerSquare (c : Fin 2) (q v : ℝ × ℝ) :
    fderiv ℝ (outerSquare c) q v =
      (-(squareRate c * v.2), 0, -(deriv sideProfile (q.1 / 2) / 2 * v.1)) := by
  rw [← ((contDiff_outerSquare c).differentiable (by simp) q).lineDeriv_eq_fderiv]
  have hp : HasDerivAt (fun t : ℝ => -sideProfile ((q.1 + t * v.1) / 2))
      (-(deriv sideProfile (q.1 / 2) / 2 * v.1)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (q.1 + t * v.1) / 2) (v.1 / 2) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add q.1).div_const 2
    have h2 := ((contDiff_sideProfile.differentiable (by simp) _).hasDerivAt.comp 0 h1).fun_neg
    rw [show (q.1 + (0 : ℝ) * v.1) / 2 = q.1 / 2 by ring] at h2
    exact h2.congr_deriv (by ring)
  have hz : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0 := hasDerivAt_const _ _
  fin_cases c
  · have h1 : HasDerivAt (fun t : ℝ => 11 / 4 - (q.2 + t * v.2)) (-v.2) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add q.2).const_sub (11 / 4)
    simpa [lineDeriv, outerSquare, startSquare, squareRate] using (h1.prodMk (hz.prodMk hp)).deriv
  · have h1 : HasDerivAt (fun t : ℝ => -(7 / 4) - (q.2 + t * v.2) / 4) (-(v.2 / 4)) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add q.2).div_const 4).const_sub
        (-(7 / 4))
    refine Eq.trans ?_ ((h1.prodMk (hz.prodMk hp)).deriv.trans ?_)
    · simp [lineDeriv, outerSquare, stopSquare]
    · simp [squareRate, div_eq_inv_mul]

theorem squareRate_pos (c : Fin 2) : 0 < squareRate c := by
  fin_cases c <;> simp [squareRate]

theorem injective_fderiv_outerSquare (c : Fin 2) (q : ℝ × ℝ) :
    Function.Injective (fderiv ℝ (outerSquare c) q) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [fderiv_outerSquare] at hv
  simp [(squareRate_pos c).ne', (deriv_sideProfile_pos (q.1 / 2)).ne'] at hv
  exact Prod.ext hv.2 hv.1

theorem one_lt_radSq_outerSquare (c : Fin 2) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    1 < radSq (outerSquare c q) := by
  fin_cases c
  · simp [radSq, outerSquare, startSquare]
    nlinarith [hq.2.2, sq_nonneg (sideProfile (q.1 / 2))]
  · simp [radSq, outerSquare, stopSquare]
    nlinarith [hq.2.1, sq_nonneg (sideProfile (q.1 / 2))]

theorem outerSquare_eq_iff {c c' : Fin 2} {q q' : ℝ × ℝ} (hq : q ∈ unitSquare)
    (hq' : q' ∈ unitSquare) (h : outerSquare c q = outerSquare c' q') : c = c' ∧ q = q' := by
  have hi : ∀ {x y : ℝ}, sideProfile (x / 2) = sideProfile (y / 2) → x = y := fun {x y} e => by
    linarith [strictMono_sideProfile.injective e]
  fin_cases c <;> fin_cases c' <;> simp [outerSquare, startSquare, stopSquare] at h ⊢
  · exact Prod.ext (hi h.2) h.1
  · linarith [hq.2.2, hq'.2.1]
  · linarith [hq.2.1, hq'.2.2]
  · exact Prod.ext (hi h.2) (by linarith [h.1])

/-- A curve meets a square only at an end, on a base. -/
theorem outerCurve_square {r : Fin 3} {c : Fin 2} {s : ℝ} {q : ℝ × ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ unitSquare) (h : outerCurve r s = outerSquare c q) :
    (c = 0 ∧ q.2 = 1 ∧ (r = 0 ∧ s = 1 ∨ r = 2 ∧ s = 0)) ∨
      (c = 1 ∧ q.2 = 0 ∧ (r = 1 ∧ s = 1 ∨ r = 2 ∧ s = 1)) := by
  have a := inv_one_sub_mem hs
  have b : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → (1 - 3 / 7 * x)⁻¹ = 7 / 4 → x = 1 := fun {x} hx e => by
    have : 1 - 3 / 7 * x = (7 / 4 : ℝ)⁻¹ := by rw [← e, inv_inv]
    norm_num at this
    linarith
  fin_cases r <;> fin_cases c <;>
    simp [outerCurve, planeCurve, outerParam, outerHeight, outerSquare, startSquare,
      stopSquare] at h ⊢
  · exact ⟨by linarith [hq.2.2, a.2, h.1], b hs (by linarith [hq.2.2, a.2, h.1])⟩
  · linarith [hq.2.1, a.1, h.1]
  · linarith [hq.2.2, a.1, h.1]
  · exact ⟨by linarith [hq.2.1, a.2, h.1], b hs (by linarith [hq.2.1, a.2, h.1])⟩
  · exact ⟨by linarith [hq.2.2, hs.1, h.1], by linarith [hq.2.2, hs.1, h.1]⟩
  · exact ⟨by linarith [hq.2.1, hs.2, h.1], by linarith [hq.2.1, hs.2, h.1]⟩

/-- The ends of the curves on the bases of the squares. -/
theorem outerCurve_ends :
    outerCurve 0 1 = startSquare (1 / 4, 1) ∧ outerCurve 2 0 = startSquare (3 / 4, 1) ∧
      outerCurve 1 1 = stopSquare (1 / 4, 0) ∧ outerCurve 2 1 = stopSquare (3 / 4, 0) := by
  have e1 : closingBump (7 / 4) = 1 / 8 := by
    rw [closingBump_of_ge (by norm_num), smoothStep_of_le (by norm_num) (by norm_num)]
    ring
  have e2 : closingBump (-(7 / 4)) = 1 / 8 := by
    rw [closingBump_of_le (by norm_num), smoothStep_of_ge (by norm_num) (by norm_num)]
    ring
  have hl : ∀ u, closingBump u = 1 / 8 → leftHeight u = -sideProfile (1 / 4 / 2) ∧
      rightHeight u = -sideProfile (3 / 4 / 2) := fun u hu => by
    rw [← neg_sideProfile_bump, ← neg_sideProfile_sub_bump, hu]
    norm_num
  simp only [outerCurve, planeCurve, outerParam, outerHeight, startSquare, stopSquare,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num [(hl _ e1).1, (hl _ e1).2, (hl _ e2).1, (hl _ e2).2]

end DefectTQFT.ArcBall

end
