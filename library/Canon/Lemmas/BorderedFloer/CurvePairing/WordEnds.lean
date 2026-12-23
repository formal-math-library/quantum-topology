/-
The ends of the axis of a reduced word, seen from the squares it passes.
-/
import Canon.Lemmas.BorderedFloer.CurvePairing.CircleOrder
import Canon.Lemmas.BorderedFloer.CurvePairing.WordVertices
import Canon.Lemmas.BorderedFloer.CurvePosition.Meeting

/-!
# Ends of the axis of a word

Seen from the square after `n` steps, the attracting end of the axis of a reduced word lies beyond
the side of the next step, and the repelling end beyond the side that was just crossed: otherwise
the times of the translates would grow along a whole period, while a period scales them down.
Two axes cross exactly when the two ends of one are separated by the other.

## Main statements

* `BorderedFloer.CurvePairing.inCap_ahead`, `BorderedFloer.CurvePairing.inCap_behind`.
* `BorderedFloer.CurvePairing.abs_form_lt_one_iff`: crossing of two axes from the order of ends.
-/

noncomputable section

namespace BorderedFloer.CurvePairing

open CurvePosition CurveUniqueness PuncturedTorus Real

/-! ### Eigenvectors of an axis -/

section axis

variable {W : FreeGroup (Fin 2)} (A : Axis W)

/-- The end vectors are eigenvectors. -/
theorem boost_endVector {θ : ℝ} (hθ : θ * θ = 1) :
    boost W (A.endVector θ) = exp (θ * A.ℓ) • A.endVector θ := by
  rw [Axis.endVector, map_add, map_smul, A.boost_f, A.boost_h]
  rcases mul_self_eq_one_iff.1 hθ with rfl | rfl
  · rw [one_mul, ← cosh_add_sinh]
    module
  · rw [neg_one_mul, ← cosh_sub_sinh]
    module

/-- The inverse scales the end vectors by the inverse factor. -/
theorem boost_inv_endVector {θ : ℝ} (hθ : θ * θ = 1) :
    boost W⁻¹ (A.endVector θ) = exp (-(θ * A.ℓ)) • A.endVector θ := by
  have h := congrArg (fun x => exp (-(θ * A.ℓ)) • boost W⁻¹ x) (boost_endVector A hθ)
  simp only [boost_inv_boost, map_smul, smul_smul, ← exp_add, neg_add_cancel, exp_zero,
    one_smul] at h
  exact h.symm

/-- The direction of translation measures the length. -/
theorem dir_mul_ℓ : A.dir * A.ℓ = |A.ℓ| := by
  rw [Axis.dir, div_mul_eq_mul_div, div_eq_iff (abs_ne_zero.2 A.ℓ_ne), abs_mul_abs_self]

/-- The triple product with the ends of an axis is a multiple of the pairing with the normal. -/
theorem orient_endVector (x : Space) :
    orient (A.endVector (-A.dir)) (A.endVector A.dir) x = -(2 * A.dir * √2) * form A.e x := by
  have h4 := cr_cr A.e A.f A.f
  rw [A.cr_ef, A.form_ef, A.form_ff, cr_smul_left] at h4
  simp only [mul_zero, zero_smul, mul_one, zero_sub] at h4
  have h5 : cr A.h A.f = -√2 • A.e := by
    refine smul_right_injective Space (show √2 ≠ 0 by positivity) ?_
    simp only [h4]
    rw [neg_smul, smul_neg, smul_smul, mul_self_sqrt (by norm_num)]
  have e : cr (A.endVector A.dir) (A.endVector (-A.dir)) = (2 * A.dir) • cr A.h A.f := by
    simp [Axis.endVector, cr, Prod.ext_iff]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  rw [orient, e, h5, smul_smul, form_smul_left]
  ring

/-- Two axes cross exactly when the ends of the second lie on both sides of the first. -/
theorem abs_form_lt_one_iff {W' : FreeGroup (Fin 2)} (A' : Axis W') :
    |form A.e A'.e| < 1 ↔
      orient (A.endVector (-A.dir)) (A.endVector A.dir) (A'.endVector (-A'.dir)) *
        orient (A.endVector (-A.dir)) (A.endVector A.dir) (A'.endVector A'.dir) < 0 := by
  have h := A'.form_eq A.e A.e
  rw [A.form_ee] at h
  have hd := A.dir_sq
  have hd' := A'.dir_sq
  have hs : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have key : orient (A.endVector (-A.dir)) (A.endVector A.dir) (A'.endVector (-A'.dir)) *
      orient (A.endVector (-A.dir)) (A.endVector A.dir) (A'.endVector A'.dir) =
      8 * (form A.e A'.e ^ 2 - 1) := by
    rw [orient_endVector, orient_endVector]
    simp only [Axis.endVector, form_add_right, form_smul_right]
    linear_combination (8 * form A.e A'.f ^ 2 - 8 * A'.dir ^ 2 * form A.e A'.h ^ 2) * hd +
      4 * A.dir ^ 2 * (form A.e A'.f ^ 2 - A'.dir ^ 2 * form A.e A'.h ^ 2) * hs -
      8 * form A.e A'.h ^ 2 * hd' - 8 * h
  rw [key, ← sq_lt_one_iff_abs_lt_one]
  constructor <;> intro <;> linarith

end axis

/-! ### Ends seen from the vertices of a word -/

section word

variable {k : ℕ} {w : Fin (k + 1) → ZMod 4} (A : Axis (periodWord w))

/-- The attracting end seen from the vertex after `n` steps. -/
def ahead (n : ℤ) : Space :=
  boost (vertex w n)⁻¹ (A.endVector A.dir)

/-- The repelling end seen from the vertex after `n` steps. -/
def behind (n : ℤ) : Space :=
  boost (vertex w n)⁻¹ (A.endVector (-A.dir))

/-- The letter of a direction leads over the side through which the step leaves. -/
theorem dirLetter_eq_sideLetter (d : ZMod 4) : dirLetter d = sideLetter (outSide d) := by
  revert d; decide

/-- One step moves what is seen by the letter of the side that is entered. -/
theorem boost_inv_vertex_add_one (x : Space) (n : ℤ) :
    boost (vertex w (n + 1))⁻¹ x =
      letterBoost (sideLetter (inSide (w (stepIdx k n)))) (boost (vertex w n)⁻¹ x) := by
  rw [vertex_add_one, mul_inv_rev, boost_mul_apply, FreeGroup.inv_mk]
  have key : ∀ d : ZMod 4,
      FreeGroup.invRev [dirLetter d] = [sideLetter (inSide d)] := by decide
  rw [key, boost_mk_cons, ← FreeGroup.one_eq_mk, boost_one_apply]

/-- One step back moves what is seen by the letter of the side that is left. -/
theorem boost_inv_vertex (x : Space) (n : ℤ) :
    boost (vertex w n)⁻¹ x =
      letterBoost (sideLetter (outSide (w (stepIdx k n)))) (boost (vertex w (n + 1))⁻¹ x) := by
  have e : vertex w n = vertex w (n + 1) * (FreeGroup.mk [dirLetter (w (stepIdx k n))])⁻¹ := by
    rw [vertex_add_one, mul_inv_cancel_right]
  conv_lhs => rw [e, mul_inv_rev, inv_inv, boost_mul_apply, dirLetter_eq_sideLetter,
    boost_mk_cons, ← FreeGroup.one_eq_mk, boost_one_apply]

/-- An end of the axis seen from any vertex is ideal and beyond one side. -/
theorem exists_inCap_end (n : ℤ) {θ : ℝ} (hθ : θ * θ = 1) :
    ∃ s, InCap s (boost (vertex w n)⁻¹ (A.endVector θ)) := by
  obtain ⟨h0, h1, -⟩ := A.endVector_null hθ
  have hc := causal_boost (vertex w n)⁻¹ (x := A.endVector θ) ⟨h0, h1.ge⟩
  refine exists_inCap_of_eigenvector (g := (vertex w n)⁻¹ * periodWord w * vertex w n)
    (exp_pos (θ * A.ℓ)) ?_ hc.1 (by rw [form_boost, h1]) ?_
  · rw [ne_eq, exp_eq_one_iff]
    rcases mul_self_eq_one_iff.1 hθ with rfl | rfl <;> simp [A.ℓ_ne]
  · rw [boost_mul_apply, boost_boost_inv, boost_mul_apply, boost_endVector A hθ, map_smul]

/-- The sides of two consecutive steps of a reduced word. -/
theorem inSide_ne_outSide (hw : IsReducedWord w) (n : ℤ) :
    inSide (w (stepIdx k n)) ≠ outSide (w (stepIdx k (n + 1))) := by
  have key : ∀ a b : ZMod 4, b ≠ a + 2 → inSide a ≠ outSide b := by decide
  rw [stepIdx_add_one]
  exact key _ _ (hw _)

/-- The attracting end lies beyond the side of the next step. -/
theorem inCap_ahead (hw : IsReducedWord w) (n : ℤ) :
    InCap (outSide (w (stepIdx k n))) (ahead A n) := by
  obtain ⟨s, hs⟩ := exists_inCap_end A n A.dir_sq
  change InCap s (ahead A n) at hs
  by_contra hne
  have hne' : inSide (w (stepIdx k n)) + 2 ≠ s := fun e => hne (by
    have key : ∀ d, inSide d + 2 = outSide d := by decide
    rwa [← e, key] at hs)
  -- otherwise the time grows along the period
  have grow : ∀ m : ℕ, InCap (inSide (w (stepIdx k (n + m)))) (ahead A (n + m + 1)) ∧
      (ahead A n).1 < (ahead A (n + m + 1)).1 := by
    intro m
    induction m with
    | zero =>
      rw [Nat.cast_zero, add_zero, ahead, boost_inv_vertex_add_one]
      exact hs.letterBoost hne'
    | succ m ih =>
      rw [Nat.cast_succ, ← add_assoc]
      have key : ∀ d, inSide d + 2 = outSide d := by decide
      have h := ih.1.letterBoost (s := inSide (w (stepIdx k (n + m + 1)))) (fun e =>
        inSide_ne_outSide hw (n + m) (by rw [← e, key]))
      rw [ahead, boost_inv_vertex_add_one]
      exact ⟨h.1, ih.2.trans h.2⟩
  have h := (grow k).2
  rw [add_assoc, ahead, ahead, vertex_add_period, mul_inv_rev, boost_mul_apply,
    boost_inv_endVector A A.dir_sq, dir_mul_ℓ, map_smul] at h
  have hlt : exp (-|A.ℓ|) < 1 := exp_lt_one_iff.2 (by simp [A.ℓ_ne])
  have h0 := hs.time_pos
  simp only [ahead] at h0
  simp only [Prod.smul_fst, smul_eq_mul] at h
  nlinarith

/-- The repelling end lies beyond the side of the step before. -/
theorem inCap_behind (hw : IsReducedWord w) (n : ℤ) :
    InCap (inSide (w (stepIdx k n))) (behind A (n + 1)) := by
  have hd : -A.dir * -A.dir = 1 := by rw [neg_mul_neg, A.dir_sq]
  obtain ⟨s, hs⟩ := exists_inCap_end A (n + 1) hd
  change InCap s (behind A (n + 1)) at hs
  by_contra hne
  have key : ∀ d, outSide d + 2 = inSide d := by decide
  have hne' : outSide (w (stepIdx k n)) + 2 ≠ s := fun e => hne (by
    rwa [← e, key] at hs)
  -- otherwise the time grows backwards along the period
  have grow : ∀ m : ℕ, InCap (outSide (w (stepIdx k (n - m)))) (behind A (n - m)) ∧
      (behind A (n + 1)).1 < (behind A (n - m)).1 := by
    intro m
    induction m with
    | zero =>
      rw [Nat.cast_zero, sub_zero, behind, behind, boost_inv_vertex]
      exact hs.letterBoost hne'
    | succ m ih =>
      have e : n - (m : ℤ) = n - ((m + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
      rw [e] at ih
      have h := ih.1.letterBoost (s := outSide (w (stepIdx k (n - (m + 1 : ℕ))))) (fun e' =>
        inSide_ne_outSide hw (n - (m + 1 : ℕ)) (by rw [← e', key]))
      rw [behind, boost_inv_vertex]
      exact ⟨h.1, ih.2.trans h.2⟩
  have h := (grow k).2
  have e : vertex w (n + 1) = periodWord w * vertex w (n - k) := by
    rw [← vertex_add_period]; congr 1; ring
  rw [behind, behind, e, mul_inv_rev, boost_mul_apply, boost_inv_endVector A hd, neg_mul,
    dir_mul_ℓ, neg_neg, map_smul] at h
  have hlt : 1 < exp |A.ℓ| := one_lt_exp_iff.2 (by simp [A.ℓ_ne])
  have h0 := (causal_boost (vertex w (n - k))⁻¹
    (x := A.endVector (-A.dir)) ⟨(A.endVector_null hd).1, (A.endVector_null hd).2.1.ge⟩).1
  simp only [Prod.smul_fst, smul_eq_mul] at h
  nlinarith

end word

end BorderedFloer.CurvePairing
