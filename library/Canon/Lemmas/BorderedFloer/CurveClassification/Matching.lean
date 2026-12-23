/-
A matrix conjugate to a matching by a triangular matrix has a flexible basis.
-/
import Canon.Lemmas.BorderedFloer.CurveClassification.Graded

/-!
# The starting basis

A matrix conjugate to a matching by a matrix triangular for the sides is the matching in a basis
preserving the sides, up to a unitriangular change.  The corners of each side are labelled by the
distance to the side of their partner, clockwise, and every change of basis graded for this
labelling extends to a matrix that commutes with the matching.

## Main definitions

* `BorderedFloer.CurveClassification.sidePart`: the diagonal blocks of a matrix.

## Main statements

* `BorderedFloer.CurveClassification.exists_flexible`: the starting flexible basis.
-/

namespace BorderedFloer.CurveClassification

variable {I : Type*} [Fintype I] [DecidableEq I] (F : Frame I)

/-- The blocks of a matrix between corners of one side. -/
def sidePart (A : Matrix I I (ZMod 2)) : Matrix I I (ZMod 2) :=
  Matrix.of fun i j => if F.side i = F.side j then A i j else 0

omit [DecidableEq I] in
/-- Taking the diagonal blocks is multiplicative on triangular matrices. -/
theorem sidePart_mul {A C : Matrix I I (ZMod 2)} (hA : A.BlockTriangular F.side)
    (hC : C.BlockTriangular F.side) : sidePart F (A * C) = sidePart F A * sidePart F C := by
  ext i j
  simp only [sidePart, Matrix.of_apply]
  rw [Matrix.mul_apply (M := Matrix.of _)]
  split_ifs with hij
  · rw [mul_apply_of_eq hA hC hij, Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : F.side l = F.side i
    · simp [hl, hij]
    · simp [hl, Ne.symm hl]
  · refine (Finset.sum_eq_zero fun l _ => ?_).symm
    by_cases hl : F.side i = F.side l
    · simp [show F.side l ≠ F.side j from fun e => hij (hl.trans e)]
    · simp [hl]

omit [Fintype I] [DecidableEq I] in
/-- A matrix preserving the sides is its own diagonal part. -/
theorem sidePart_of_sideDiagonal {A : Matrix I I (ZMod 2)} (hA : IsSideDiagonal F A) :
    sidePart F A = A := by
  ext i j
  simp only [sidePart, Matrix.of_apply]
  split_ifs with h
  · rfl
  · exact (hA i j h).symm

/-- A unit preserving the sides with the diagonal blocks of a triangular unit. -/
theorem exists_sidePart_unit (P : (Matrix I I (ZMod 2))ˣ) (hP : P.val.BlockTriangular F.side) :
    ∃ D : (Matrix I I (ZMod 2))ˣ, IsSideDiagonal F D.val ∧ D.val = sidePart F P.val ∧
      (↑(D⁻¹) : Matrix I I (ZMod 2)) = sidePart F ↑(P⁻¹) := by
  have hone : sidePart F 1 = 1 := sidePart_of_sideDiagonal F fun i j h =>
    Matrix.one_apply_ne fun e => h (congrArg F.side e)
  have h1 : sidePart F P.val * sidePart F ↑(P⁻¹) = 1 := by
    rw [← sidePart_mul F hP (blockTriangular_unit_inv hP), Units.mul_inv, hone]
  refine ⟨⟨_, _, h1, mul_eq_one_comm.1 h1⟩, fun i j h => ?_, rfl, rfl⟩
  simp [sidePart, h]

/-- The starting labels: the side and the clockwise distance to the side of the partner. -/
def baseLabel (i : I) : ℕ :=
  4 * (F.side i).val + (F.side (F.partner i) - F.side i).val

omit [Fintype I] [DecidableEq I] in
/-- Two corners share a starting label exactly when their sides and partner sides agree. -/
theorem baseLabel_eq_iff (i j : I) : baseLabel F i = baseLabel F j ↔
    F.side i = F.side j ∧ F.side (F.partner i) = F.side (F.partner j) := by
  simp only [baseLabel]
  generalize F.side i = a
  generalize F.side j = b
  generalize F.side (F.partner i) = c
  generalize F.side (F.partner j) = e
  revert a b c e; decide

omit [Fintype I] [DecidableEq I] in
/-- The starting labels form a labelling. -/
theorem isLabelling_baseLabel : IsLabelling F (baseLabel F) :=
  ⟨fun i j h => ((baseLabel_eq_iff F i j).1 h).1, fun i j h => by
    rw [baseLabel_eq_iff, F.partner_partner, F.partner_partner]
    exact ⟨((baseLabel_eq_iff F i j).1 h).2, ((baseLabel_eq_iff F i j).1 h).1⟩⟩

/-- The extension of a graded matrix to one commuting with the matching: above the diagonal it
copies the matched diagonal blocks. -/
def matchingExtension (U : Matrix I I (ZMod 2)) : Matrix I I (ZMod 2) :=
  Matrix.of fun i j =>
    if F.side i = F.side j then U i j
    else if F.side i < F.side j ∧ F.side (F.partner i) = F.side (F.partner j) then
      U (F.partner i) (F.partner j)
    else 0

/-- The extension of a graded matrix commutes with the matching. -/
theorem matchingExtension_mul_matching {U : Matrix I I (ZMod 2)}
    (hU : IsGraded F (baseLabel F) U) :
    matchingExtension F U * matchingMatrix F = matchingMatrix F * matchingExtension F U := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (F.partner j),
    Finset.sum_eq_single (F.partner i)]
  rotate_left
  · intro l _ hl
    simp [matchingMatrix, hl]
  · simp
  · intro l _ hl
    have : j ≠ F.partner l := fun e => hl (by rw [e, F.partner_partner])
    simp [matchingMatrix, this]
  · simp
  simp only [matchingMatrix, matchingExtension, Matrix.of_apply, F.partner_partner, true_and]
  have hsym : F.side i = F.side (F.partner j) → F.side (F.partner i) = F.side j →
      U (F.partner i) j = U i (F.partner j) := fun h1 h2 => by
    have := hU.partner_apply i (F.partner j)
      ((baseLabel_eq_iff F _ _).2 ⟨h1, by rw [h2, F.partner_partner]⟩)
    rwa [F.partner_partner] at this
  have hz1 : F.side i = F.side (F.partner j) →
      4 * (F.side (F.partner j)).val + (F.side j - F.side (F.partner j)).val <
        4 * (F.side i).val + (F.side (F.partner i) - F.side i).val → U i (F.partner j) = 0 :=
    fun _ h => hU.blockTriangular (by simpa only [baseLabel, F.partner_partner] using h)
  have hz2 : F.side (F.partner i) = F.side j →
      4 * (F.side j).val + (F.side (F.partner j) - F.side j).val <
        4 * (F.side (F.partner i)).val + (F.side i - F.side (F.partner i)).val →
      U (F.partner i) j = 0 :=
    fun _ h => hU.blockTriangular (by simpa only [baseLabel, F.partner_partner] using h)
  have hab := F.side_partner i
  have hce := F.side_partner j
  generalize U i (F.partner j) = u at *
  generalize U (F.partner i) j = v at *
  generalize F.side i = a at *
  generalize F.side (F.partner i) = b at *
  generalize F.side j = c at *
  generalize F.side (F.partner j) = e at *
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;>
    simp_all <;> first | exact (hz2 (by decide)).symm | exact hz1 (by decide)

/-- A matrix conjugate to the matching by a triangular unit has a flexible basis. -/
theorem exists_flexible {d : Matrix I I (ZMod 2)} (P : (Matrix I I (ZMod 2))ˣ)
    (hP : P.val.BlockTriangular F.side)
    (hd : P.val * d * (↑(P⁻¹) : Matrix I I (ZMod 2)) = matchingMatrix F) :
    ∃ (κ : I → ℕ) (B : (Matrix I I (ZMod 2))ˣ), IsFlexible F d κ B := by
  obtain ⟨D, hD, hDP, hDPi⟩ := exists_sidePart_unit F P hP
  refine ⟨baseLabel F, D, isLabelling_baseLabel F, hD, fun U hU => ?_⟩
  let Pm := matchingExtension F U.val
  have hPmtri : Pm.BlockTriangular F.side := fun i j h => by
    simp [Pm, matchingExtension, h.ne', not_lt.2 h.le]
  have hPmside : sidePart F Pm = U.val := by
    ext i j
    simp only [sidePart, Pm, matchingExtension, Matrix.of_apply]
    split_ifs with h
    · rfl
    · exact (hU.sideDiagonal i j h).symm
  have hUit : (↑(U⁻¹) : Matrix I I (ZMod 2)).BlockTriangular F.side :=
    ((isSideDiagonal_iff F).1 (hU.sideDiagonal.inv F)).1
  have hw : IsUnit ((↑(U⁻¹) : Matrix I I (ZMod 2)) * Pm) := by
    refine isUnit_of_diag_eq_one (hUit.mul hPmtri) fun i j h => ?_
    have e : sidePart F ((↑(U⁻¹) : Matrix I I (ZMod 2)) * Pm) = 1 := by
      rw [sidePart_mul F hUit hPmtri, sidePart_of_sideDiagonal F (hU.sideDiagonal.inv F), hPmside,
        Units.inv_mul]
    have := congrFun (congrFun e i) j
    simpa [sidePart, h] using this
  obtain ⟨w, hw⟩ := hw
  let Pu : (Matrix I I (ZMod 2))ˣ := U * w
  have hPu : Pu.val = Pm := by simp [Pu, hw]
  have hPui := blockTriangular_unit_inv (U := Pu) (b := F.side) (hPu ▸ hPmtri)
  let Y : (Matrix I I (ZMod 2))ˣ := P⁻¹ * Pu⁻¹ * U * D
  have hUt : U.val.BlockTriangular F.side := ((isSideDiagonal_iff F).1 hU.sideDiagonal).1
  have hDt : D.val.BlockTriangular F.side := ((isSideDiagonal_iff F).1 hD).1
  have hY : sidePart F Y.val = 1 := by
    have e1 : sidePart F (↑(Pu⁻¹) : Matrix I I (ZMod 2)) = ↑(U⁻¹) := by
      have h1 : sidePart F (↑(Pu⁻¹) : Matrix I I (ZMod 2)) * sidePart F Pu.val = 1 := by
        rw [← sidePart_mul F hPui (hPu ▸ hPmtri), Units.inv_mul]
        exact sidePart_of_sideDiagonal F fun i j h =>
          Matrix.one_apply_ne fun e => h (congrArg F.side e)
      rw [hPu, hPmside] at h1
      exact left_inv_eq_right_inv h1 (Units.mul_inv U)
    show sidePart F ((↑(P⁻¹) : Matrix I I (ZMod 2)) * (↑(Pu⁻¹) : Matrix I I (ZMod 2)) * U.val * D.val) = 1
    rw [sidePart_mul F (((blockTriangular_unit_inv hP).mul hPui).mul hUt) hDt,
      sidePart_mul F ((blockTriangular_unit_inv hP).mul hPui) hUt,
      sidePart_mul F (blockTriangular_unit_inv hP) hPui, e1, sidePart_of_sideDiagonal F hU.sideDiagonal,
      sidePart_of_sideDiagonal F hD, ← hDPi, Matrix.mul_assoc (↑(D⁻¹) : Matrix I I (ZMod 2)),
      Units.inv_mul, Matrix.mul_one, Units.inv_mul]
  refine ⟨Y, ⟨(((blockTriangular_unit_inv hP).mul hPui).mul hUt).mul hDt, fun i j h => ?_⟩, ?_⟩
  · have h1 := congrFun (congrFun hY i) j
    have h2 := congrFun (congrFun hY (F.handle i)) (F.handle j)
    simp only [sidePart, Matrix.of_apply, F.side_handle, h, if_true] at h1 h2
    rw [h1, h2]
    simp [Matrix.one_apply]
  · have hc : Pu.val * matchingMatrix F * (↑(Pu⁻¹) : Matrix I I (ZMod 2)) = matchingMatrix F := by
      rw [hPu, matchingExtension_mul_matching F hU,
        show matchingExtension F U.val = Pu.val from hPu.symm, Matrix.mul_assoc, Units.mul_inv,
        Matrix.mul_one]
    conv_lhs => rw [matchingMap, ← hc, ← hd]
    simp [Y, _root_.mul_inv_rev, Matrix.mul_assoc]

end BorderedFloer.CurveClassification
