/-
Tests for the insertion of a straight string.
-/
import Canon.Knot.DiscStringLink.Insertion
import Canon.Knot.DiscStringLink.HomotopyClass.Sanity
import Canon.Lemmas.LinkHomotopy.Insertion.EscapeArc
import Canon.Lemmas.LinkHomotopy.Insertion.Section

/-!
# Tests for the insertion of a straight string

Escape arcs and their failures, straight insertion as a section of deletion, and the twist, whose
straight string is not inserted since the other string crosses the wall.
-/

noncomputable section

namespace DiscStringLink.InsertionSanity

open Set unitInterval DiscStringLink.ClassSanity

variable {n : ℕ}

/-- Example. The segment from `1 / 2` to `1` is an escape arc of the second point of the twist. -/
theorem isEscapeArc_outward :
    IsEscapeArc twistPts 1 ⟨fun t => (((1 + (t : ℝ)) / 2 : ℝ) : ℂ), by fun_prop⟩ := by
  refine ⟨by simp [twistPts_one], by norm_num, fun t ht => ?_, fun s t e => ?_, fun j hj t e => ?_⟩
  · have h : (t : ℝ) < 1 := t.2.2.lt_of_ne fun e => ht (Subtype.ext e)
    show ‖(((1 + (t : ℝ)) / 2 : ℝ) : ℂ)‖ < 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [t.2.1])]
    linarith
  · exact Subtype.ext (by linarith [Complex.ofReal_inj.1 e])
  · obtain rfl : j = 0 := by omega
    have e' : (((1 + (t : ℝ)) / 2 : ℝ) : ℂ) = ((0 : ℝ) : ℂ) := e.trans (by simp [twistPts_zero])
    linarith [Complex.ofReal_inj.1 e', t.2.1]

/-- Non-example. The segment from `1 / 2` to `-1` passes through the other point. -/
theorem not_isEscapeArc_through :
    ¬ IsEscapeArc twistPts 1 ⟨fun t => ((1 / 2 - 3 / 2 * (t : ℝ) : ℝ) : ℂ), by fun_prop⟩ :=
  fun h => h.2.2.2.2 0 (by decide) ⟨1 / 3, by norm_num, by norm_num⟩
    (by simp [twistPts_zero]; norm_num)

/-- Non-example. The segment from `1 / 2` to `3 / 4` does not reach the circle. -/
theorem not_isEscapeArc_short :
    ¬ IsEscapeArc twistPts 1 ⟨fun t => (((2 + (t : ℝ)) / 4 : ℝ) : ℂ), by fun_prop⟩ := fun h => by
  have := h.2.1
  norm_num at this

/-- Non-example. An arc that goes back and then returns through its starting point `1 / 2` on the
way to `1` is not embedded. -/
theorem not_isEscapeArc_return :
    ¬ IsEscapeArc twistPts 1
      ⟨fun t => (((1 + (t : ℝ) * (4 * (t : ℝ) - 3)) / 2 : ℝ) : ℂ), by fun_prop⟩ := fun h => by
  have := congrArg Subtype.val (@h.2.2.2.1 0 ⟨3 / 4, by norm_num, by norm_num⟩ (by norm_num))
  norm_num at this

/-- Non-example. An embedded arc from `1 / 2` to `1` that leaves the disc on the way. -/
theorem not_isEscapeArc_outside :
    ¬ IsEscapeArc twistPts 1 ⟨fun t => (((1 + (t : ℝ)) / 2 : ℝ) : ℂ) +
      ((4 * (t : ℝ) * (1 - (t : ℝ)) : ℝ) : ℂ) * Complex.I, by fun_prop⟩ := fun h => by
  have h1 := (Complex.abs_im_le_norm _).trans_lt
    (h.2.2.1 ⟨1 / 2, by norm_num, by norm_num⟩ fun e => by
      have := congrArg Subtype.val e
      norm_num at this)
  norm_num at h1

/-- Property. Every point of a configuration has an escape arc. -/
theorem exists_escapeArc (p : Fin n ↪ openDisc) (i : Fin n) : ∃ α, IsEscapeArc p i α :=
  LinkHomotopy.exists_isEscapeArc p i

/-- Property. Straight insertion along an arc is a function, a homomorphism and a section of the
deletion. -/
theorem exists_section {p : Fin (n + 1) ↪ openDisc} {i : Fin (n + 1)} {α : C(I, ℂ)}
    (hα : IsEscapeArc p i α) :
    ∃ s : HomotopyClass (i.succAboveEmb.trans p) →* HomotopyClass p,
      (∀ τ u, HomotopyClass.IsStraightInsertion i α τ u ↔ s τ = u) ∧
      ∀ τ, HomotopyClass.sublinkHom i.succAboveEmb (s τ) = τ :=
  LinkHomotopy.exists_insertionHom hα

/-- Value. A straight string inserted into the trivial string link gives the trivial one. -/
theorem isStraightInsertion_trivial {p : Fin (n + 1) ↪ openDisc} {i : Fin (n + 1)} {α : C(I, ℂ)}
    (hα : IsEscapeArc p i α) : HomotopyClass.IsStraightInsertion (p := p) i α 1 1 :=
  ⟨hα, trivial p, fun _ => rfl, fun j hj _ t e => hα.2.2.2.2 j hj t e.symm, rfl, rfl⟩

/-- Example. The segment from `0` to `-1` is an escape arc of the first point of the twist. -/
theorem isEscapeArc_left :
    IsEscapeArc twistPts 0 ⟨fun t => (((-(t : ℝ)) : ℝ) : ℂ), by fun_prop⟩ := by
  refine ⟨by simp [twistPts_zero], by norm_num, fun t ht => ?_, fun s t e => ?_, fun j hj t e => ?_⟩
  · have h : (t : ℝ) < 1 := t.2.2.lt_of_ne fun e => ht (Subtype.ext e)
    show ‖(((-(t : ℝ)) : ℝ) : ℂ)‖ < 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg t.2.1]
    linarith
  · exact Subtype.ext (by linarith [Complex.ofReal_inj.1 e])
  · obtain rfl : j = 1 := by omega
    have e' : (((-(t : ℝ)) : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := e.trans (by simp [twistPts_one])
    linarith [Complex.ofReal_inj.1 e', t.2.1]

/-- Non-example. The first string of the twist is straight and deleting it leaves a trivial
string, yet the twist is no straight insertion: its second string crosses the wall. -/
theorem not_isStraightInsertion_twist :
    ¬ HomotopyClass.IsStraightInsertion (p := twistPts) 0
      ⟨fun t => (((-(t : ℝ)) : ℝ) : ℂ), by fun_prop⟩
      (HomotopyClass.mk (twist.sublink (Fin.succAboveEmb 0))) (HomotopyClass.mk twist) := fun h => by
  obtain ⟨s, hs, -⟩ := exists_section isEscapeArc_left
  rw [hs, (subsingleton_one _).elim (HomotopyClass.mk (twist.sublink (Fin.succAboveEmb 0))) 1,
    map_one] at h
  exact twist_ne_one h.symm

/-- Non-example. A path that does not run from the point to the circle is no arc to insert along:
with one far outside the disc, which every string avoids, the twist is no straight insertion. -/
theorem not_isStraightInsertion_farPath :
    ¬ HomotopyClass.IsStraightInsertion (p := twistPts) 0 (ContinuousMap.const I (5 : ℂ))
      (HomotopyClass.mk (twist.sublink (Fin.succAboveEmb 0))) (HomotopyClass.mk twist) := fun h => by
  have := h.1.2.1
  norm_num at this

end DiscStringLink.InsertionSanity

end
