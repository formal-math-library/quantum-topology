/-
The unnormalized Jones polynomial of an oriented code in the two parts of the library.
-/
import Canon.Bridge.Proofs.Diagram.CodeInvariants
import Canon.LinkPoly.UnnormalizedJones
import Canon.Other.Proofs.KnotPolynomial.KhovanovBracket

/-!
# The unnormalized Jones polynomial of an oriented code

The translation of an oriented code keeps the states with their circles and the signs of the
crossings, so it keeps the unnormalized Jones polynomial.

## Main results

* `Diagram.PD.unnormalizedJones_toLinkDiagram`.
-/

noncomputable section

open LaurentPolynomial

namespace Diagram.PD

variable (P : PD) (o : P.Orientation)

/-- The positive crossings are those of sign `1`. -/
theorem filter_sign_eq_one :
    (Finset.univ.filter fun c => P.sign o c = 1) =
      Finset.univ.filter fun c => P.isPositiveAt o c = true := by
  refine Finset.filter_congr fun c _ => ?_
  rw [sign_eq_ite_isPositiveAt]
  cases P.isPositiveAt o c <;> simp

/-- The negative crossings are those of sign `-1`. -/
theorem filter_sign_eq_neg_one :
    (Finset.univ.filter fun c => P.sign o c = -1) =
      Finset.univ.filter fun c => P.isPositiveAt o c = false := by
  refine Finset.filter_congr fun c _ => ?_
  rw [sign_eq_ite_isPositiveAt]
  cases P.isPositiveAt o c <;> simp

/-- The translation keeps the unnormalized Jones polynomial. -/
theorem unnormalizedJones_toLinkDiagram :
    (P.toLinkDiagram o).unnormalizedJones = LinkPoly.unnormalizedJones P o := by
  classical
  set q := (isUnit_T (R := ℤ) 1).unit with hq
  have hqv : (q : ℤ[T;T⁻¹]) = T 1 := IsUnit.unit_spec _
  have hqi : ((q⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hqv, ← T_add, add_neg_cancel, T_zero])
  let e : Finset P.Crossing ≃ P.State :=
    { toFun := fun B c => decide (c ∈ B)
      invFun := fun s => Finset.univ.filter fun c => s c = true
      left_inv := fun B => Finset.ext fun c => by simp
      right_inv := fun s => funext fun c => by simp }
  have hterm : ∀ B : Finset P.Crossing,
      (-1 : ℤ[T;T⁻¹]) ^ B.card * T (B.card : ℤ) *
          (T 1 + T (-1)) ^ P.numCircles (fun c => decide (c ∈ B)) =
        (-(q : ℤ[T;T⁻¹])) ^ (Finset.univ.filter fun c => e B c = true).card *
          ((q : ℤ[T;T⁻¹]) + ((q⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) ^ P.numCircles (e B) := by
    intro B
    have hB : (Finset.univ.filter fun c => e B c = true) = B := e.left_inv B
    rw [hB, hqv, hqi, neg_pow (T 1 : ℤ[T;T⁻¹]) B.card, T_pow, mul_one]
    rfl
  have hbracket : (P.toLinkDiagram o).khovanovBracket = LinkPoly.qBracketAt q P :=
    (Finset.sum_congr rfl fun B _ =>
      (congrArg (fun k => (-1 : ℤ[T;T⁻¹]) ^ B.card * T (B.card : ℤ) * (T 1 + T (-1)) ^ k)
        (P.stateCircles_toLinkDiagram o B)).trans (hterm B)).trans
      (Fintype.sum_equiv e _ (fun s => (-(q : ℤ[T;T⁻¹])) ^
        (Finset.univ.filter fun c => s c = true).card *
          ((q : ℤ[T;T⁻¹]) + ((q⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) ^ P.numCircles s) fun _ => rfl)
  unfold Canon.LinkDiagram.unnormalizedJones LinkPoly.unnormalizedJones
    LinkPoly.unnormalizedJonesAt
  rw [filter_sign_eq_one, filter_sign_eq_neg_one, hbracket, ← hq, hqv, hqi, T_pow, T_pow]
  show (-1 : ℤ[T;T⁻¹]) ^ (Finset.univ.filter fun c => P.isPositiveAt o c = false).card *
      T (((Finset.univ.filter fun c => P.isPositiveAt o c = true).card : ℤ) -
        2 * ((Finset.univ.filter fun c => P.isPositiveAt o c = false).card : ℤ)) * _ = _
  conv_rhs => rw [mul_assoc _ (T _) (T _), ← T_add]
  push_cast
  ring_nf

end Diagram.PD

end
