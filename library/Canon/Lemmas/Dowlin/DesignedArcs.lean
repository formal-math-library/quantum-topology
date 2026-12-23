/-
The signed arcs of the columns of the designed grid.
-/
import Canon.Lemmas.Dowlin.DesignedCircles
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Ring.Parity

/-!
# The variables of the designed grid on the arcs of the closure diagram

The variable of a column of the designed grid goes to the arc through the column, with the sign
of the parity of the position of its strand.  In the variables of the circles of a state two
columns following one another then have the same image, except the two pairs of segments at a
block smoothed against the orientation, which have opposite images.

* `Grid.BraidGrid.arcsMap`, `Grid.BraidGrid.arcsMap_surjective`: the map and its surjectivity.
* `Grid.BraidGrid.rename_arcsMap_outside`, `Grid.BraidGrid.rename_arcsMap_oriented`,
  `Grid.BraidGrid.rename_arcsMap_incoming`, `Grid.BraidGrid.rename_arcsMap_outgoing`: the images
  of joined columns.
-/

open MvPolynomial Function

namespace Grid

namespace BraidGrid

variable {m : ℕ} (w v : List (Fin (m - 1) × Bool))

/-- The sign of a column: the parity of the position of its strand. -/
def colSign (i : Fin (size w)) : ℚ := (-1) ^ (position w ((colIdx w).symm i)).val

/-- The sign of a column squares to one. -/
theorem colSign_mul_self (i : Fin (size w)) : colSign w i * colSign w i = 1 := by
  rw [colSign, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩]

/-- The sign of a numbered column. -/
theorem colSign_colIdx (c : Col w) :
    colSign w (colIdx w c) = (-1) ^ (position w c).val := by
  rw [colSign, OrderIso.symm_apply_apply]

/-- The variables of the columns, sent to the signed arcs of the closure diagram of `v`. -/
noncomputable def arcsMap :
    MvPolynomial (Fin (size w)) ℚ →ₐ[ℚ] MvPolynomial (Braid.closureDiagram v).Edge ℚ :=
  aeval fun i => C (colSign w i) * X (colArc w v i)

/-- The image of the variable of a column. -/
theorem arcsMap_X (i : Fin (size w)) :
    arcsMap w v (X i) = C (colSign w i) * X (colArc w v i) :=
  aeval_X _ i

/-- Every variable goes to a nonzero multiple of an arc. -/
theorem exists_arcsMap_X (i : Fin (size w)) :
    ∃ (u : ℚ) (e : (Braid.closureDiagram v).Edge), u ≠ 0 ∧ arcsMap w v (X i) = C u * X e :=
  ⟨colSign w i, colArc w v i, pow_ne_zero _ (by norm_num), arcsMap_X w v i⟩

/-- Every polynomial in the arcs comes from the columns. -/
theorem arcsMap_surjective (hv : v.length = w.length) : Surjective (arcsMap w v) := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨C r, aeval_C _ r⟩
  | add p q hp hq =>
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    exact ⟨a + b, map_add _ a b⟩
  | mul_X p e hp =>
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨i, rfl⟩ := colArc_surjective w v hv e
    refine ⟨a * (C (colSign w i) * X i), ?_⟩
    rw [map_mul, map_mul, arcsMap_X, show arcsMap w v (C (colSign w i)) = C (colSign w i) from
      aeval_C _ _, ← mul_assoc (C (colSign w i)), ← C_mul, colSign_mul_self, C_1, one_mul]

variable (hv : v.length = w.length)
  (hpos : ∀ t : Fin w.length, ((v.get (t.cast hv.symm)).1 : ℕ) = pos w t)
  {s : (Braid.closureDiagram v).State}

include hv hpos

/-- Columns following one another go to one circle, with the signs of their positions. -/
theorem rename_arcsMap_X_of_smoothingJoin {a c : Fin (size w)}
    (h : (diagram w (crossings w)).SmoothingJoin (colW w) (colE w)
      (smoothingChoice w v hv s) a c) :
    rename ((Braid.closureDiagram v).circleOf s) (arcsMap w v (X a)) =
      C (colSign w a * colSign w c) *
        rename ((Braid.closureDiagram v).circleOf s) (arcsMap w v (X c)) := by
  simp only [arcsMap_X, map_mul, rename_C, rename_X,
    circleOf_colArc_of_smoothingJoin w v hv hpos h]
  rw [mul_assoc, ← mul_assoc (C (colSign w c)), ← C_mul, colSign_mul_self, C_1, one_mul]

/-- Outside the blocks joined columns have the same image. -/
theorem rename_arcsMap_outside {a c : Fin (size w)} (hc : ∀ t, c ≠ colW w t ∧ c ≠ colE w t)
    (h : (diagram w (crossings w)).O a = (diagram w (crossings w)).X c) :
    rename ((Braid.closureDiagram v).circleOf s) (arcsMap w v (X a)) =
      rename ((Braid.closureDiagram v).circleOf s) (arcsMap w v (X c)) := by
  have hj : (diagram w (crossings w)).SmoothingJoin (colW w) (colE w)
      (fun _ => true) a c := .outside hc h
  have hp : position w ((colIdx w).symm a) = position w ((colIdx w).symm c) :=
    (smoothingJoin_position w hj).resolve_right fun ⟨_, ht, _⟩ => by simp at ht
  have hsign : colSign w a = colSign w c := by rw [colSign, colSign, hp]
  rw [rename_arcsMap_X_of_smoothingJoin w v hv hpos (.outside hc h), hsign, colSign_mul_self,
    C_1, one_mul]

/-- At a block that respects the orientation a strand coming in and the one leaving at its
position have the same image. -/
theorem rename_arcsMap_oriented {t : Fin w.length} (hr : smoothingChoice w v hv s t = true)
    (e : Bool) :
    rename ((Braid.closureDiagram v).circleOf s)
        (arcsMap w v (X (colIdx w (.step t (side w t (!(sgn w t ^^ e))))))) =
      rename ((Braid.closureDiagram v).circleOf s) (arcsMap w v (X (colIdx w (.exit t e)))) := by
  have hO : (diagram w (crossings w)).O (colIdx w (.step t (side w t (!(sgn w t ^^ e))))) =
      (diagram w (crossings w)).X (colIdx w (.exit t !e)) := by
    rw [diagram_O, diagram_X]
    refine congrArg (rowIdx w) ((rowO_colO w (.block t (!(sgn w t ^^ e)))).trans ?_)
    simp only [rowX, crossings]
    cases sgn w t <;> cases e <;> rfl
  have hj : (diagram w (crossings w)).SmoothingJoin (colW w) (colE w) (smoothingChoice w v hv s)
      (colIdx w (.step t (side w t (!(sgn w t ^^ e))))) (colIdx w (.exit t e)) := by
    cases e
    · exact .orientedW hr hO
    · exact .orientedE hr hO
  rw [rename_arcsMap_X_of_smoothingJoin w v hv hpos hj, colSign_colIdx, colSign_colIdx,
    position_exit, show position w (Col.step t (side w t (!(sgn w t ^^ e)))) =
      side w t (!(sgn w t ^^ e)) from rfl, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, C_1, one_mul]

/-- At a block against the orientation the two strands coming in have opposite images. -/
theorem rename_arcsMap_incoming {t : Fin w.length} (hr : smoothingChoice w v hv s t = false) :
    rename ((Braid.closureDiagram v).circleOf s) (arcsMap w v (X (colIdx w (.step t (lo w t))))) =
      -rename ((Braid.closureDiagram v).circleOf s)
        (arcsMap w v (X (colIdx w (.step t (hi w t))))) := by
  have hO : ∀ e, (diagram w (crossings w)).O (colIdx w (.step t (side w t (sgn w t ^^ e)))) =
      (diagram w (crossings w)).X (colIdx w (.exit t e)) := fun e => by
    rw [diagram_O, diagram_X]
    refine congrArg (rowIdx w) ((rowO_colO w (.block t (sgn w t ^^ e))).trans ?_)
    simp [rowX, crossings]
  have h := rename_arcsMap_X_of_smoothingJoin w v hv hpos (s := s)
    (.incoming hr (hO false) (hO true))
  simp only [colSign_colIdx, position] at h
  cases hb : sgn w t <;>
    simp only [hb, side, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, if_false, if_true, lo, hi] at h ⊢ <;>
    rw [h] <;> simp [pow_succ, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, map_neg]

/-- At a block against the orientation the two strands going out have opposite images. -/
theorem rename_arcsMap_outgoing {t : Fin w.length} (hr : smoothingChoice w v hv s t = false) :
    rename ((Braid.closureDiagram v).circleOf s) (arcsMap w v (X (colW w t))) =
      -rename ((Braid.closureDiagram v).circleOf s) (arcsMap w v (X (colE w t))) := by
  rw [rename_arcsMap_X_of_smoothingJoin w v hv hpos (.outgoing hr), colW, colE, colSign_colIdx,
    colSign_colIdx, position_exit, position_exit]
  cases sgn w t <;> simp [side, lo, hi, pow_succ, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩]

end BraidGrid

end Grid
