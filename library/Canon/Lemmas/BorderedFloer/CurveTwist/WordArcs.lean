/-
The arcs of a reduced cyclic word.
-/
import Canon.Lemmas.BorderedFloer.CurveTwist.Arcs
import Canon.Lemmas.BorderedFloer.CurvePairing.WordArcs
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Merge

/-!
# Words as arcs

The steps of a reduced cyclic word are pieces; the end in the square that is entered is joined to
the other end of the next step.  The type D structure of these arcs is that of the word.

## Main definitions

* `BorderedFloer.CurveTwist.wordArcs`: the arcs of a word.

## Main results

* `BorderedFloer.CurveTwist.typeD_wordArcs_δ`: their type D structure.
-/

noncomputable section

namespace BorderedFloer.CurveTwist

open Matrix TorusAlgebra CurveClassification CurveUniqueness CurvePairing

/-- The handle of a step. -/
def stepIdem (d : ZMod 4) : ZMod 2 :=
  (d.val : ZMod 2) + 1

/-- Whether a step goes on into the square after it from its high end. -/
def headsHigh (d : ZMod 4) : Bool :=
  isHigh (inSide d)

/-- The side of the end in the square that is entered. -/
theorem endSide_headsHigh (d : ZMod 4) : endSide (stepIdem d) (headsHigh d) = inSide d := by
  revert d; decide

/-- The side of the end in the square that is left. -/
theorem endSide_not_headsHigh (d : ZMod 4) : endSide (stepIdem d) (!headsHigh d) = outSide d := by
  revert d; decide

/-- A side of the handle of a step is one of its two sides. -/
theorem isHigh_eq_headsHigh_iff {d : ZMod 4} {s : Fin 4} (h : stepIdem d = sideIdem s) :
    (isHigh s = headsHigh d ↔ s = inSide d) ∧ (isHigh s = !headsHigh d ↔ s = outSide d) := by
  revert h; revert d s; decide

variable {k n : ℕ} (w : Fin (k + 1) → ZMod 4)

/-- The end at the other end of the arc. -/
def wordArc (e : Fin (k + 1) × Bool) : Fin (k + 1) × Bool :=
  if e.2 = headsHigh (w e.1) then (e.1 + 1, !headsHigh (w (e.1 + 1)))
  else (e.1 - 1, headsHigh (w (e.1 - 1)))

/-- The matrix along the arc that starts at an end. -/
def wordGlue (Φ : GL (Fin n) (ZMod 2)) (e : Fin (k + 1) × Bool) : GL (Fin n) (ZMod 2) :=
  if e.2 = headsHigh (w e.1) then transposeUnit (arcMatrix Φ e.1)
  else (transposeUnit (arcMatrix Φ (e.1 - 1)))⁻¹

/-- The arcs of a reduced word with a local system. -/
def wordArcs (hw : IsReducedWord w) (Φ : GL (Fin n) (ZMod 2)) : Arcs (Fin (k + 1)) n where
  idem i := stepIdem (w i)
  arc := wordArc w
  glue := wordGlue w Φ
  arc_arc := by
    rintro ⟨i, b⟩
    by_cases h : b = headsHigh (w i)
    · simp [wordArc, h]
    · simpa [wordArc, h] using (Bool.eq_not_of_ne h).symm
  glue_arc := by
    rintro ⟨i, b⟩
    by_cases h : b = headsHigh (w i)
    · simp [wordGlue, wordArc, h]
    · simp [wordGlue, wordArc, h]
  side_arc_ne := by
    have key : ∀ a b : ZMod 4, b ≠ a + 2 → inSide a ≠ outSide b := by decide
    rintro ⟨i, b⟩
    by_cases h : b = headsHigh (w i)
    · subst h
      simpa [wordArc, endSide_headsHigh, endSide_not_headsHigh] using (key _ _ (hw i)).symm
    · obtain rfl := Bool.eq_not_of_ne h
      have := key _ _ (hw (i - 1))
      rw [sub_add_cancel] at this
      simpa [wordArc, endSide_headsHigh, endSide_not_headsHigh] using this

variable {w} (hw : IsReducedWord w) (Φ : GL (Fin n) (ZMod 2))

/-- The coefficient matrices of the arcs of a word are those of the word. -/
theorem part_wordArcs {a b : Fin 4} (hab : a < b) (x y : Fin (k + 1) × Fin n) :
    (wordArcs w hw Φ).part a b x y = (wordArrows w Φ x y).1 a b := by
  obtain ⟨x, p⟩ := x
  obtain ⟨y, q⟩ := y
  have hid : (wordArrows w Φ (x, p) (y, q)).1 a b ≠ 0 →
      stepIdem (w x) = sideIdem a ∧ stepIdem (w y) = sideIdem b := fun h =>
    (coe_wordArrows_idem hw Φ (x, p) (y, q) a b h).imp Eq.symm Eq.symm
  by_cases hi : stepIdem (w x) = sideIdem a ∧ stepIdem (w y) = sideIdem b
  swap
  · rw [not_not.1 fun h => hi (hid h)]
    simp [Arcs.part, unblock, Arcs.partBlock, wordArcs, hi]
  obtain ⟨hx, hy⟩ := hi
  show (wordArcs w hw Φ).partBlock a b x y p q = _
  rw [Arcs.partBlock, if_pos (by exact ⟨hx, hy⟩), coe_wordArrows hw, Finset.sum_add_distrib]
  have ha := isHigh_eq_headsHigh_iff hx
  have hb := isHigh_eq_headsHigh_iff hy
  have hne : inSide (w x) ≠ outSide (w x) := by
    generalize w x = d; revert d; decide
  by_cases hf : a = inSide (w x)
  · have e : isHigh a = headsHigh (w x) := ha.1.2 hf
    rw [Finset.sum_eq_single x, Finset.sum_eq_zero (fun i _ => ?_), add_zero]
    · by_cases hc : y = x + 1 ∧ b = outSide (w (x + 1))
      · obtain ⟨rfl, hb'⟩ := hc
        simp only [Arcs.endMatrix, wordArcs, wordArc, wordGlue, e, if_true]
        rw [if_pos (by rw [hb.2.2 hb']), if_pos ⟨trivial, trivial, hf, hb', hab⟩]
        rfl
      · rw [if_neg fun h => hc ⟨h.2.1, h.2.2.2.1⟩, Arcs.endMatrix, if_neg]
        · rfl
        · intro h
          simp only [wordArcs, wordArc, e, if_true, Prod.mk.injEq] at h
          obtain ⟨rfl, h2⟩ := h
          exact hc ⟨rfl, hb.2.1 h2.symm⟩
    · refine if_neg fun h => hne ?_
      obtain ⟨h1, -, h3, -, -⟩ := h
      rw [← hf, h3, show i + 1 = x from h1.symm]
    · exact fun i _ hne => if_neg fun h => hne h.1.symm
    · simp
  · have e : ¬ isHigh a = headsHigh (w x) := fun h => hf (ha.1.1 h)
    have hout : a = outSide (w x) := ha.2.1 (Bool.eq_not_of_ne e)
    rw [Finset.sum_eq_zero (fun i _ => ?_), zero_add, Finset.sum_eq_single (x - 1)]
    · by_cases hc : y = x - 1 ∧ b = inSide (w (x - 1))
      · obtain ⟨rfl, hb'⟩ := hc
        simp only [Arcs.endMatrix, wordArcs, wordArc, wordGlue, e, if_false]
        rw [if_pos (by rw [hb.1.2 hb']),
          if_pos ⟨(sub_add_cancel x 1).symm, trivial, by rw [sub_add_cancel]; exact hout, hb', hab⟩]
        rfl
      · rw [if_neg fun h => hc ⟨h.2.1, h.2.2.2.1⟩, Arcs.endMatrix, if_neg]
        · rfl
        · intro h
          simp only [wordArcs, wordArc, e, if_false, Prod.mk.injEq] at h
          obtain ⟨rfl, h2⟩ := h
          exact hc ⟨rfl, hb.1.1 h2.symm⟩
    · exact fun i _ hne => if_neg fun h => hne (eq_sub_of_add_eq h.1.symm)
    · simp
    · refine if_neg fun h => hf ?_
      obtain ⟨h1, -, h3, -, -⟩ := h
      rw [h3, show i = x from h1.symm]

/-- The type D structure of the arcs of a word is that of the word. -/
theorem typeD_wordArcs_δ : (wordArcs w hw Φ).typeD.δ = wordArrows w Φ := by
  have hdiag : ∀ x y a, (wordArrows w Φ x y).1 a a = 0 := fun x y a => by
    rw [coe_wordArrows hw]
    simp
  refine matrix_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [Arcs.typeD, Arcs.δ, block_ofParts_00, block_ofParts_11, block_ofParts_01,
      block_ofParts_12, block_ofParts_23, block_ofParts_02, block_ofParts_13, block_ofParts_03] <;>
    ext x y <;> first
      | exact (hdiag x y _).symm
      | exact part_wordArcs hw Φ (by decide) x y

end BorderedFloer.CurveTwist
