/-
The algebra of a slice and its opposite.
-/
import Canon.Lemmas.BorderedKnot.GenCentral
import Canon.Lemmas.BorderedKnot.OppositeCrossing

/-!
# The algebra of a slice and its opposite

Ozsváth and Szabó identify the algebra of a slice with its opposite: the idempotents, the variables
`U_i` and the exterior generators `C_j` stay, and the shifts `L_i` and `R_i` change places.

## Main results

* `BorderedKnot.SliceAlgebra.exists_ringEquiv_opposite`: the identification.
-/

namespace BorderedKnot.SliceAlgebra

open MulOpposite

variable {m k : ℕ} {S : Finset ℕ}

/-- Turning round takes right shifts to left shifts. -/
theorem opposite_rightShift (i : ℕ) :
    opposite (rightShift i : SliceAlgebra m k S) = leftShift i := by
  rw [rightShift, leftShift, map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [apply_ite opposite, opposite_pureOf, map_zero]

/-- **The algebra of a slice is isomorphic to its opposite.**  Turning pure elements round is an
isomorphism of differential algebras from the algebra of a slice to its opposite.  It is the only
homomorphism that fixes `I_x`, `U_i` and `C_j` and exchanges `L_i` and `R_i`. -/
theorem exists_ringEquiv_opposite (m k : ℕ) (S : Finset ℕ) :
    ∃ Ψ : SliceAlgebra m k S ≃+* (SliceAlgebra m k S)ᵐᵒᵖ,
      (∀ a, Ψ a = op (opposite a)) ∧
      (∀ a : SliceAlgebra m k S, differential (opposite a) = opposite (differential a)) ∧
      ∀ f : SliceAlgebra m k S →+* (SliceAlgebra m k S)ᵐᵒᵖ, f = Ψ ↔
        (∀ x, f (idempotent x) = op (idempotent x)) ∧ (∀ i, f (leftShift i) = op (rightShift i)) ∧
        (∀ i, f (rightShift i) = op (leftShift i)) ∧ (∀ i, f (varU i) = op (varU i)) ∧
        ∀ j, f (genC j) = op (genC j) := by
  let Ψ : SliceAlgebra m k S ≃+* (SliceAlgebra m k S)ᵐᵒᵖ :=
    { toFun a := op (opposite a)
      invFun a := opposite a.unop
      left_inv a := opposite_opposite a
      right_inv a := congrArg op (opposite_opposite a.unop)
      map_mul' a b := congrArg op (opposite_mul a b)
      map_add' a b := congrArg op (map_add opposite a b) }
  have hI (x : IdemState m k) : opposite (idempotent x : SliceAlgebra m k S) = idempotent x :=
    extend_basisElem _ _
  have hU (i : ℕ) : opposite (varU i : SliceAlgebra m k S) = varU i := by
    rw [varU, map_sum]
    exact Finset.sum_congr rfl fun x _ => opposite_pureOf _ _ _ _
  have hC (j : ℕ) : opposite (genC j : SliceAlgebra m k S) = genC j := by
    rw [genC, map_sum]
    exact Finset.sum_congr rfl fun x _ => opposite_pureOf _ _ _ _
  have hL (i : ℕ) : opposite (leftShift i : SliceAlgebra m k S) = rightShift i := by
    rw [← opposite_rightShift, opposite_opposite]
  refine ⟨Ψ, fun _ => rfl, differential_opposite, fun f => ⟨?_, fun ⟨h1, h2, h3, h4, h5⟩ => ?_⟩⟩
  · rintro rfl
    exact ⟨fun x => congrArg op (hI x), fun i => congrArg op (hL i),
      fun i => congrArg op (opposite_rightShift i), fun i => congrArg op (hU i),
      fun j => congrArg op (hC j)⟩
  · refine RingHom.eq_of_eqOn_set_dense closure_generators_eq_top ?_
    rintro _ ((((⟨x, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨j, hj, rfl⟩)
    · exact (h1 x).trans (congrArg op (hI x)).symm
    · exact (h4 i).trans (congrArg op (hU i)).symm
    · exact (h3 i).trans (congrArg op (opposite_rightShift i)).symm
    · exact (h2 i).trans (congrArg op (hL i)).symm
    · exact (h5 j).trans (congrArg op (hC j)).symm

end BorderedKnot.SliceAlgebra
