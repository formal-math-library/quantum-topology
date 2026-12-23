/-
The generalised Alexander polynomial of the virtual knot 4.12.
-/
import Canon.Lemmas.Virtual.DiagramExamples
import Canon.Virtual.GeneralizedAlexander
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The virtual knot 4.12

The virtual knot `4.12` of Green's table has the Gauss code `O1- O2- U1- O3+ U2- O4+ U3+ U4+`.  It
is the closure of the virtual braid `σ₁⁻¹ σ₂ σ₁⁻¹ σ₂ v₂ v₁`, and its generalised Alexander
polynomial is `(1 - t) (1 - s) (t - s) (1 - s t)²`, up to a power of `s t`.  The value changes its
sign when `s` and `t` trade places, so it fixes the roles of the two variables.

## Main results

* `Checks.FourTwelve.joinedTo_iff`, `Checks.FourTwelve.sign_eq`: the Gauss code of the diagram.
* `Checks.FourTwelve.generalizedAlexanderPolynomial_eq`: its generalised Alexander polynomial.
-/

open Diagram Virtual Virtual.Witnesses

namespace Checks.FourTwelve

instance : Fact (IsPlanarPairing (gluing (n := 6)
    [10, 22, 5, 13, 14, 2, 21, 20, 19, 18, 0, 12, 11, 3, 4, 16, 15, 23, 9, 8, 7, 6, 1, 17])) :=
  ⟨by decide +kernel⟩

/-- The closure of the virtual braid `σ₁⁻¹ σ₂ σ₁⁻¹ σ₂ v₂ v₁`, its classical crossings numbered as
in the Gauss code of the virtual knot `4.12`. -/
def diagram : OrientedDiagram where
  code :=
    { numCrossings := 6
      edge := gluing
        [10, 22, 5, 13, 14, 2, 21, 20, 19, 18, 0, 12, 11, 3, 4, 16, 15, 23, 9, 8, 7, 6, 1, 17]
      edge_edge := by decide +kernel
      edge_ne := by decide +kernel
      isOver := PD.overOfOdd ![true, true, false, false, false, false]
      isOver_rot := PD.overOfOdd_rot _
      loops := 0 }
  isVirtual := ![false, false, false, false, true, true]
  orientation := ⟨upwards, by decide +kernel, by decide +kernel, fun _ => true⟩

/-- The passages `O1 O2 U1 O3 U2 O4 U3 U4` through the classical crossings. -/
def passage : Fin 8 ≃ diagram.Passage where
  toFun := ![(⟨⟨0, by decide⟩, by decide⟩, true), (⟨⟨1, by decide⟩, by decide⟩, true),
    (⟨⟨0, by decide⟩, by decide⟩, false), (⟨⟨2, by decide⟩, by decide⟩, true),
    (⟨⟨1, by decide⟩, by decide⟩, false), (⟨⟨3, by decide⟩, by decide⟩, true),
    (⟨⟨2, by decide⟩, by decide⟩, false), (⟨⟨3, by decide⟩, by decide⟩, false)]
  invFun p := if p.2 then ![0, 1, 3, 5] ⟨p.1.1.val, by revert p; decide +kernel⟩
    else ![2, 4, 6, 7] ⟨p.1.1.val, by revert p; decide +kernel⟩
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The knot runs through the passages in the order of the Gauss code. -/
theorem joinedTo_iff (i j : Fin 8) : diagram.JoinedTo (passage i) (passage j) ↔ j = i + 1 := by
  revert i j; decide +kernel

/-- The crossings `1` and `2` are negative, `3` and `4` are positive. -/
theorem sign_eq (i : Fin 8) : diagram.code.sign diagram.orientation (passage i).1.1 =
    ![-1, -1, -1, 1, -1, 1, 1, 1] i := by
  revert i; decide +kernel

variable {R : Type*} [CommRing R]

/-- The matrix `M - P` of the diagram. -/
theorem squareMatrix_eq (s t : Rˣ) : (diagram.squareMatrix s t).submatrix passage passage =
    !![(s : R), -1, 0, 0, 0, 0, 0, 0;
      0, (s : R), -1, 0, 0, 0, 0, 0;
      1 - (s : R) * t, 0, (t : R), -1, 0, 0, 0, 0;
      0, 0, 0, ((s⁻¹ : Rˣ) : R), -1, 0, 0, 0;
      0, 1 - (s : R) * t, 0, 0, (t : R), -1, 0, 0;
      0, 0, 0, 0, 0, ((s⁻¹ : Rˣ) : R), -1, 0;
      0, 0, 0, 1 - (((s * t)⁻¹ : Rˣ) : R), 0, 0, ((t⁻¹ : Rˣ) : R), -1;
      -1, 0, 0, 0, 0, 1 - (((s * t)⁻¹ : Rˣ) : R), 0, ((t⁻¹ : Rˣ) : R)] := by
  ext i j
  simp only [OrientedDiagram.squareMatrix, OrientedDiagram.relationMatrix, Matrix.submatrix_apply,
    id_eq, joinedTo_iff, sign_eq]
  fin_cases i <;> fin_cases j <;> simp +decide [passage]

set_option maxHeartbeats 400000 in
-- the determinant has eight rows
/-- The generalised Alexander polynomial of the virtual knot `4.12`. -/
theorem generalizedAlexanderPolynomial_eq (s t : Rˣ) :
    diagram.generalizedAlexanderPolynomial s t =
      (((s * t) ^ (-2 : ℤ) : Rˣ) : R) *
        ((1 - (t : R)) * (1 - (s : R)) * ((t : R) - s) * (1 - (s : R) * t) ^ 2) := by
  rw [OrientedDiagram.generalizedAlexanderPolynomial, if_pos (by decide +kernel),
    ← Matrix.det_submatrix_equiv_self passage, squareMatrix_eq]
  have hs := s.mul_inv
  have ht := t.mul_inv
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, zpow_neg]
  generalize ((s⁻¹ : Rˣ) : R) = a at *
  generalize ((t⁻¹ : Rˣ) : R) = b at *
  generalize (s : R) = s at *
  generalize (t : R) = t at *
  grind

end Checks.FourTwelve
