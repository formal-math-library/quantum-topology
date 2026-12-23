/-
Lengths of chords and arities of discs on the ellipse and on the round circle.
-/
import Canon.Lemmas.ContactCurves.ConormalDGA.Action
import Canon.Lemmas.KnotContact.AxisChord
import Canon.Lemmas.KnotContact.OvalChords
import Canon.Lemmas.KnotContact.UnknotTurn

/-!
# Discs on the ellipse and on the round circle

* `ContactCurves.ConormalDGA.ellipse_chord`: the chords of the ellipse are short, of length two
  and degree one, or long, of length four and degree two.
* `ContactCurves.ConormalDGA.arity_le_one_unknot`: discs on the circle have at most one negative
  puncture.
-/

open scoped RealInnerProductSpace
open Real

noncomputable section

namespace ContactCurves.ConormalDGA

open KnotContact

/-- Every chord of the ellipse is short, of length two and degree one, or long, of length four and
degree two. -/
theorem ellipse_chord (c : ReebChord ellipse) :
    c.length = 2 ∧ c.degree = 1 ∨ c.length = 4 ∧ c.degree = 2 := by
  obtain ⟨s, t, hs, ht, e4, e5, h3⟩ := ellipse_chord_ends c
  have hH : c.hessian = !![2 * sin s ^ 2 - 7 * cos s ^ 2, 4 * sin s ^ 2 + cos s ^ 2;
      4 * sin s ^ 2 + cos s ^ 2, 2 * sin s ^ 2 - 7 * cos s ^ 2] := by
    rw [ReebChord.hessian, ← hs, ← ht]
    simp only [(deriv_parameter ellipse s).1, (deriv_parameter ellipse s).2,
      (deriv_parameter ellipse t).1, (deriv_parameter ellipse t).2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [deriv_ellipse, deriv_deriv_ellipse, inner_sub_left, ellipse_apply, inner_vec, e4,
        e5, Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      ring
  have hl : c.length ^ 2 = 16 * cos s ^ 2 + 4 * sin s ^ 2 := by
    obtain ⟨-, -, hn, -⟩ := c.start_mem
    have e : c.length • c.start.2 = ellipse 0 t - ellipse 0 s := by
      rw [ht, hs]
      simp [ReebChord.finish, reebFlow]
    have h := congrArg (fun v : Space => ⟪v, v⟫) e
    simp only [real_inner_self_eq_norm_sq, norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs] at h
    rw [h, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      ellipse_apply, ellipse_apply, inner_vec, inner_vec, inner_vec, inner_vec, e4, e5]
    ring
  have es := sin_sq_add_cos_sq s
  rcases mul_eq_zero.1 h3 with e | e <;> rw [e] at es hl hH
  · right
    rw [show cos s ^ 2 = 1 by linarith] at hH hl
    refine ⟨by nlinarith [c.length_pos], ?_⟩
    rw [ReebChord.degree, hH, Matrix.det_fin_two_of, Matrix.trace_fin_two_of]
    norm_num
  · left
    rw [show sin s ^ 2 = 1 by linarith] at hH hl
    refine ⟨by nlinarith [c.length_pos], ?_⟩
    rw [ReebChord.degree, hH, Matrix.det_fin_two_of]
    norm_num

/-- No chord of the ellipse has degree zero. -/
theorem one_le_degree (c : ReebChord ellipse) : 1 ≤ c.degree := by
  rcases ellipse_chord c with ⟨-, h⟩ | ⟨-, h⟩ <;> omega

variable {J : Phase → Phase →L[ℝ] Phase}

/-- A disc on the round circle has at most one negative puncture, as all chords have length two. -/
theorem arity_le_one_unknot (D : ConeDisc Knot.unknot J) : D.arity ≤ 1 := by
  have hl : ∀ c : ReebChord Knot.unknot, c.length = 2 := fun c =>
    (UnknotTurn.exists_diameter c).elim fun _ ha => ha.2
  have h := arity_mul_le D (m := 2) fun i => (hl _).ge
  rw [hl] at h
  have : (D.arity : ℝ) ≤ 1 := by linarith
  exact_mod_cast this

end ContactCurves.ConormalDGA

end
