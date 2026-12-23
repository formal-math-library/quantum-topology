/-
The normal form of a type D structure conjugate to a matching of corners.
-/
import Canon.Lemmas.BorderedFloer.CurveClassification.Matching
import Canon.Lemmas.BorderedFloer.CurveClassification.PiecesOfMonomial

/-!
# Normal form

A type D structure whose matrix on corners is conjugate to a matching by a matrix triangular for
the sides is homotopy equivalent to the structure of glued pieces.

## Main statements

* `BorderedFloer.CurveClassification.exists_gluedPieces_isHomotopyEquivalent`: that equivalence.
-/

namespace BorderedFloer.CurveClassification

open Matrix

variable {G : Type*} [Fintype G] [DecidableEq G] (N : TypeD G)

/-- The corners of a type D structure with a matching that changes sides, as a frame. -/
def cornerFrame (π : Equiv.Perm (Corner N)) (hπ : ∀ p, π (π p) = p)
    (hπs : ∀ p, (π p).side ≠ p.side) : Frame (Corner N) where
  side := Corner.side
  handle := Function.Involutive.toPerm Corner.opp Corner.opp_opp
  partner := π
  handle_handle := Corner.opp_opp
  side_handle := Corner.side_opp
  partner_partner := hπ
  side_partner := hπs

/-- A structure conjugate to a matching of corners is homotopy equivalent to that of glued
pieces. -/
theorem exists_gluedPieces_isHomotopyEquivalent (π : Equiv.Perm (Corner N))
    (hπ : ∀ p, π (π p) = p) (hπs : ∀ p, (π p).side ≠ p.side)
    (Q : (Matrix (Corner N) (Corner N) (ZMod 2))ˣ) (hQ : Q.val.BlockTriangular Corner.side)
    (hd : Q.val * cornerMatrix N N N.δ * (↑(Q⁻¹) : Matrix (Corner N) (Corner N) (ZMod 2)) =
      matchingMatrix (cornerFrame N π hπ hπs)) :
    ∃ (P : GluedPieces) (N' : TypeD P.Strand),
      P.IsDefined N' ∧ P.ChangesSides ∧ N.IsHomotopyEquivalent N' := by
  classical
  set F := cornerFrame N π hπ hπs with hF
  obtain ⟨κ₀, B₀, h₀⟩ := exists_flexible F Q hQ hd
  obtain ⟨κ, B₁, h₁, hst⟩ := exists_stable F κ₀ h₀
  choose q hq hqs hqt using exists_opposite_step F κ B₁ h₁.1 hst h₁
  obtain ⟨B, hB, hmono⟩ := exists_monomial F κ B₁ h₁.1 hst h₁
  have hqc : ∀ i j, κ i = κ j → κ (q i) = κ (q j) := fun i j h =>
    (hq i).trans ((topThreshold_congr F κ B₁ h₁.1 h).trans (hq j).symm)
  obtain ⟨P, N', A, A', hdef, hch, hAA', hA'A, hAs, hA's, hAh, hN'⟩ :=
    exists_gluedPieces F κ hB.1 B hB.2.1 q hqc (fun i => (hq (q i)).trans (hqt i)) hqs
      (fun i j h => hmono i j fun e => h (e.trans (hq i).symm))
  obtain ⟨Y, hY, hYd⟩ := hB.areConjugate F
  -- the two changes of coordinates
  let Bi : Matrix (Corner N) (Corner N) (ZMod 2) := ↑(B⁻¹)
  let Yi : Matrix (Corner N) (Corner N) (ZMod 2) := ↑(Y⁻¹)
  let C : Matrix (Corner N') (Corner N) (ZMod 2) := A * B.val
  let C' : Matrix (Corner N) (Corner N') (ZMod 2) := Bi * A'
  have hCC' : C * C' = 1 := by
    calc A * B.val * (Bi * A') = A * (B.val * Bi) * A' := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Units.mul_inv, Matrix.mul_one, hAA']
  have hC'C : C' * C = 1 := by
    calc Bi * A' * (A * B.val) = Bi * (A' * A) * B.val := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hA'A, Matrix.mul_one, Units.inv_mul]
  have hCs : ∀ p i, p.side ≠ i.side → C p i = 0 := fun p i h =>
    Finset.sum_eq_zero fun l _ => by
      by_cases hl : p.side = l.side
      · simp [hB.2.1 l i (show F.side l ≠ F.side i from fun e => h (hl.trans e))]
      · simp [hAs p l hl]
  have hC's : ∀ i p, p.side ≠ i.side → C' i p = 0 := fun i p h =>
    Finset.sum_eq_zero fun l _ => by
      by_cases hl : i.side = l.side
      · simp [hA's p l (show p.side ≠ F.side l from fun e => h (e.trans hl.symm))]
      · show Bi i l * A' l p = 0
        rw [show Bi i l = 0 from hB.2.1.inv F i l hl, zero_mul]
  have hC'h : ∀ i p, C' i.opp p.opp = C' i p := by
    intro i p
    let oN : Corner N' ≃ Corner N' := Function.Involutive.toPerm Corner.opp Corner.opp_opp
    have hsub : C.submatrix oN F.handle = C := Matrix.ext fun r l => hAh r l
    have h2 : C'.submatrix F.handle oN * C = 1 := by
      conv_lhs => rw [← hsub]
      rw [Matrix.submatrix_mul_equiv, hC'C, Matrix.submatrix_one_equiv]
    have h3 : C'.submatrix F.handle oN = C' := by
      calc C'.submatrix F.handle oN = C'.submatrix F.handle oN * (C * C') := by
            rw [hCC', Matrix.mul_one]
        _ = C' := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
    exact congrFun (congrFun h3 i) p
  have hP : IsAlgebraValued (N := N) (N' := N') (Y.val * C') := by
    refine ⟨fun i p h => ?_, fun i p h => ?_⟩
    · refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : p.side = l.side
      · show Y.val i l * C' l p = 0
        rw [hY.blockTriangular (show F.side l < F.side i from lt_of_eq_of_lt hl.symm h), zero_mul]
      · simp [hC's l p hl]
    · simp only [Matrix.mul_apply]
      refine (Fintype.sum_equiv F.handle _ _ fun l => ?_).symm
      show Y.val i l * C' l p = Y.val i.opp l.opp * C' l.opp p.opp
      rw [hC'h]
      by_cases hl : p.side = l.side
      · rw [show Y.val i.opp l.opp = Y.val i l from hY.handle_apply i l (h.trans hl)]
      · simp [hC's l p hl]
  have hYi := HandleTriangular.inv F hY
  have hQ' : IsAlgebraValued (N := N') (N' := N) (C * Yi) := by
    refine ⟨fun p i h => ?_, fun p i h => ?_⟩
    · refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : p.side = l.side
      · show C p l * Yi l i = 0
        rw [show Yi l i = 0 from
          hYi.blockTriangular (show F.side i < F.side l from lt_of_lt_of_eq h hl), mul_zero]
      · simp [hCs p l hl]
    · simp only [Matrix.mul_apply]
      refine (Fintype.sum_equiv F.handle _ _ fun l => ?_).symm
      show C p l * Yi l i = C p.opp l.opp * Yi l.opp i.opp
      rw [show C p.opp l.opp = C p l from hAh p l]
      by_cases hl : p.side = l.side
      · rw [show Yi l.opp i.opp = Yi l i from hYi.handle_apply l i (hl.symm.trans h)]
      · simp [hCs p l hl]
  refine ⟨P, N', hdef, hch, isHomotopyEquivalent_of_cornerMatrix hP hQ' ?_ ?_ ?_⟩
  · calc Y.val * C' * (C * Yi) = Y.val * (C' * C) * Yi := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hC'C, Matrix.mul_one, Units.mul_inv]
  · calc C * Yi * (Y.val * C') = C * (Yi * Y.val) * C' := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Units.inv_mul, Matrix.mul_one, hCC']
  · have h4 : cornerMatrix N N N.δ * Y.val = Y.val * matchingMap F B := by
      rw [hYd, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
    calc cornerMatrix N N N.δ * (Y.val * C') = Y.val * matchingMap F B * C' := by
          rw [← Matrix.mul_assoc, h4]
      _ = Y.val * (Bi * matchingMatrix F * (B.val * Bi) * A') := by
          simp only [matchingMap, C', Bi, Matrix.mul_assoc]
      _ = Y.val * (Bi * (A' * A) * matchingMatrix F * A') := by
          rw [Units.mul_inv, hA'A, Matrix.mul_one, Matrix.mul_one]
      _ = Y.val * C' * cornerMatrix N' N' N'.δ := by
          rw [hN']; simp only [C', Matrix.mul_assoc]

end BorderedFloer.CurveClassification
