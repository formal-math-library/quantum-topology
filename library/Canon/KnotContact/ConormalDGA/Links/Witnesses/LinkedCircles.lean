/-
Two linked round circles and the shortest chord between them.
-/
import Canon.KnotContact.ConormalDGA.Links
import Canon.Lemmas.KnotContact.Oval

/-!
# Two linked circles

The circles of radius one about the origin in the plane `z = 0` and about `(3/2, 0, 0)` in the plane
`y = 0` pass through one another.

## Main definitions

* `KnotContact.Links.linkedCircles`: the link.
* `KnotContact.Links.shortChord`: its chord from `(1, 0, 0)` to `(1/2, 0, 0)`.

## Main results

* `KnotContact.Links.degree_shortChord`: this chord has degree zero.
-/

noncomputable section

namespace KnotContact.Links

open Real
open scoped ContDiff RealInnerProductSpace

/-- The two circles. -/
def circles : Fin 2 → ℝ → Space :=
  ![fun t => !₂[cos t, sin t, 0], fun t => !₂[3 / 2 + cos t, 0, sin t]]

theorem deriv_circles_zero : deriv (circles 0) = fun t => !₂[-sin t, cos t, 0] :=
  funext fun t => (hasDerivAt_vec (hasDerivAt_cos t) (hasDerivAt_sin t) (hasDerivAt_const t 0)).deriv

theorem deriv_circles_one : deriv (circles 1) = fun t => !₂[-sin t, 0, cos t] :=
  funext fun t => (hasDerivAt_vec ((hasDerivAt_cos t).const_add _) (hasDerivAt_const t 0)
    (hasDerivAt_sin t)).deriv

theorem deriv_deriv_circles_zero (t : ℝ) :
    deriv (deriv (circles 0)) t = !₂[-cos t, -sin t, 0] := by
  rw [deriv_circles_zero]
  exact (hasDerivAt_vec (hasDerivAt_sin t).neg (hasDerivAt_cos t) (hasDerivAt_const t 0)).deriv

theorem deriv_deriv_circles_one (t : ℝ) :
    deriv (deriv (circles 1)) t = !₂[-cos t, 0, -sin t] := by
  rw [deriv_circles_one]
  exact (hasDerivAt_vec (hasDerivAt_sin t).neg (hasDerivAt_const t 0) (hasDerivAt_cos t)).deriv

/-- A curve with smooth coordinates is smooth. -/
theorem contDiff_vec {f g h : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ fun s => (!₂[f s, g s, h s] : Space) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.contDiff.comp
    (contDiff_pi.2 fun j => by fin_cases j <;> simpa)

/-- The link of the two circles. -/
def linkedCircles : SpaceLink 2 :=
  Knot.Link.ofContDiff circles
    (Fin.forall_fin_two.2 ⟨contDiff_vec contDiff_cos contDiff_sin contDiff_const,
      contDiff_vec (contDiff_const.add contDiff_cos) contDiff_const contDiff_sin⟩)
    (fun i t => by fin_cases i <;> simp [circles, cos_add_two_pi, sin_add_two_pi])
    (fun i t h => by
      have h1 := sin_sq_add_cos_sq t
      fin_cases i
      · rw [Fin.zero_eta, deriv_circles_zero] at h
        have h2 := congrArg (fun v : Space => v 0) h
        have h3 := congrArg (fun v : Space => v 1) h
        simp at h2 h3
        simp [h2, h3] at h1
      · rw [Fin.mk_one, deriv_circles_one] at h
        have h2 := congrArg (fun v : Space => v 0) h
        have h3 := congrArg (fun v : Space => v 2) h
        simp at h2 h3
        simp [h2, h3] at h1)
    (fun i j s t h => by
      have e (hc : cos s = cos t) (hs : sin s = sin t) : ∃ k : ℤ, s - t = k * (2 * π) := by
        obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
          (Real.Angle.cos_sin_inj hc hs : (s : Real.Angle) = t)
        exact ⟨k, by linarith⟩
      have h0 := congrArg (fun v : Space => v 0) h
      have h1 := congrArg (fun v : Space => v 1) h
      have h2 := congrArg (fun v : Space => v 2) h
      have h3 := sin_sq_add_cos_sq s
      have h4 := sin_sq_add_cos_sq t
      fin_cases i <;> fin_cases j <;> simp [circles] at h0 h1 h2 ⊢
      · exact e h0 h1
      · rw [h1, h0] at h3
        rw [← h2] at h4
        nlinarith
      · rw [h2] at h3
        rw [← h1, ← h0] at h4
        nlinarith
      · exact e h0 h2)

/-- The shortest chord from the first circle to the second, from `(1, 0, 0)` to `(1/2, 0, 0)`. -/
def shortChord : Chord linkedCircles where
  source := 0
  target := 1
  start := (!₂[1, 0, 0], !₂[-1, 0, 0])
  length := 1 / 2
  length_pos := by norm_num
  start_mem := ⟨0, show circles 0 0 = _ by simp [circles], norm_vec_eq_one (by ring),
    show ⟪_, deriv (circles 0) 0⟫ = 0 by simp [deriv_circles_zero, inner_vec]⟩
  finish_mem := ⟨π, show circles 1 π = _ by
      ext i
      fin_cases i <;> simp [reebFlow, circles]
      norm_num,
    norm_vec_eq_one (by ring),
    show ⟪_, deriv (circles 1) π⟫ = 0 by simp [deriv_circles_one, reebFlow, inner_vec]⟩

/-- Its degree is zero. -/
theorem degree_shortChord : shortChord.degree = 0 := by
  have e1 : shortChord.finish.1 = !₂[1 / 2, 0, 0] := by
    ext i
    fin_cases i <;> simp [Chord.finish, shortChord, reebFlow]
    norm_num
  set s := parameter (linkedCircles.component 0) !₂[1, 0, 0]
  set t := parameter (linkedCircles.component 1) !₂[1 / 2, 0, 0]
  have h0 : circles 0 s = !₂[1, 0, 0] :=
    Function.invFun_eq (f := circles 0) ⟨0, by simp [circles]⟩
  have h1 : circles 1 t = !₂[1 / 2, 0, 0] :=
    Function.invFun_eq (f := circles 1) ⟨π, by simp [circles]; norm_num⟩
  have a0 := congrArg (fun v : Space => v 0) h0
  have a1 := congrArg (fun v : Space => v 1) h0
  have b0 := congrArg (fun v : Space => v 0) h1
  have b1 := congrArg (fun v : Space => v 2) h1
  simp [circles] at a0 a1 b0 b1
  have b0 : cos t = -1 := by linarith
  have e : shortChord.hessian = !![1 / 2, 0; 0, 1 / 2] := by
    rw [Chord.hessian, e1]
    show !![⟪deriv (circles 0) s, deriv (circles 0) s⟫ +
        ⟪(!₂[1, 0, 0] - !₂[1 / 2, 0, 0] : Space), deriv (deriv (circles 0)) s⟫,
        -⟪deriv (circles 0) s, deriv (circles 1) t⟫;
      -⟪deriv (circles 0) s, deriv (circles 1) t⟫, ⟪deriv (circles 1) t, deriv (circles 1) t⟫ -
        ⟪(!₂[1, 0, 0] - !₂[1 / 2, 0, 0] : Space), deriv (deriv (circles 1)) t⟫] = _
    simp only [deriv_deriv_circles_zero, deriv_deriv_circles_one, inner_sub_left]
    simp only [deriv_circles_zero, deriv_circles_one, inner_vec, a0, a1, b0, b1]
    norm_num
  simp [Chord.degree, e, Matrix.det_fin_two_of, Matrix.trace_fin_two_of]
  norm_num

end KnotContact.Links
