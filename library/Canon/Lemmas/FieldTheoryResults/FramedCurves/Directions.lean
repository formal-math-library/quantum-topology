/-
The directions of the arcs of framed tangles.
-/
import Canon.Lemmas.FieldTheoryResults.FramedCurves.FramedSystem
import Canon.Lemmas.FieldTheoryResults.FramedCurves.Positions

/-!
# Directions of arcs

The bases of a framed tangle direct its arcs.  At positive points all arcs go up, or all go down, as
the dimension tells, and at negative points they go the other way.

## Main results

* `FieldTheoryResults.FramedCurves.IsFramedSystem.sign_eq`
-/

open Matrix hiding row
open Set Topology Function InnerProductSpace
open FurtherTheorems FurtherTheorems.FramedCurves
open scoped RealInnerProductSpace

noncomputable section

namespace FieldTheoryResults.FramedCurves

variable {k : ℕ} {a b : List Bool} {α β : Type*}

/-- **Directions.**  The arcs begin where they go up from the bottom or down from the top. -/
theorem IsFramedSystem.sign_eq {e : α × Bool ≃ Fin a.length ⊕ Fin b.length}
    {A : α ⊕ β → ℝ → EuclideanSpace ℝ (Fin (k + 2))}
    {V : α ⊕ β → ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))} (h : IsFramedSystem e A V)
    (i : α) (ε : Bool) : (e (i, ε)).elim a.get (fun r => !b.get r) = xor ε (upSign k) := by
  obtain ⟨P, hP⟩ := h.exists_hasEnds
  obtain ⟨c, hc, hd⟩ := hP.exists_deriv_beyond
    (((h.motion.contDiff (.inl i)).comp (contDiff_prodMk_right 0)).differentiable (by simp)) ε
  have h1 := h.inner_cross_pos (.inl i) (beyond ε 0)
  have h2 : deriv (A (.inl i)) (beyond ε 0) = _ := hd 0 le_rfl
  rw [h.hasEndFrames i ε 0 le_rfl, h2, endFrame, cross_signFrame_eq, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right] at h1
  have hup : ⟪up k, up k⟫ = 1 := by simp [up]
  have key : ∀ {r : ℝ} {o : Bool}, 0 < c * (r * (cross (signFrame true) :
      EuclideanSpace ℝ (Fin (k + 2))) height) → r = (bif o then 1 else -1) → upSign k = o := by
    intro r o h3 hr
    have h4 := (mul_pos_iff_of_pos_left hc).1 h3
    subst hr
    cases o
    · exact decide_eq_false (by simpa using h4.le)
    · exact decide_eq_true (by simpa using h4)
  generalize e (i, ε) = z at h1 ⊢
  rcases z with r | r
  · simp only [Sum.elim_inl, outward, inner_neg_right, hup] at h1 ⊢
    rw [key (o := xor ε (a.get r)) (r := -((bif a.get r then 1 else -1) * bif ε then 1 else -1))
      (by linarith) (by cases ε <;> cases a.get r <;> simp)]
    simp
  · simp only [Sum.elim_inr, outward, hup] at h1 ⊢
    rw [key (o := xor ε (!b.get r)) (r := (bif b.get r then 1 else -1) * bif ε then 1 else -1)
      (by linarith) (by cases ε <;> cases b.get r <;> simp)]
    simp

end FieldTheoryResults.FramedCurves
