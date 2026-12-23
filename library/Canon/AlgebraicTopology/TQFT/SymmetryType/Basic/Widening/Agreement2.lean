import Canon.AlgebraicTopology.TQFT.SymmetryType.Basic


namespace Minkowski.Agreement

open Matrix

theorem form_eq_pairing (n : ℕ) (v : Space n) : form n v = pairing n v v :=
  LinearMap.BilinMap.toQuadraticMap_apply (pairing n) v

theorem pairing_comm (n : ℕ) (x y : Space n) : pairing n x y = pairing n y x := by
  simp only [pairing, toLinearMap₂'_apply', dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem associated_form (n : ℕ) : QuadraticMap.associated (form n) = pairing n :=
  QuadraticMap.associated_left_inverse (S := ℕ) (h := pairing_comm n)

theorem pairing_eq_polar (n : ℕ) (x y : Space n) :
    pairing n x y = (form n (x + y) - form n x - form n y) / 2 := by
  simp only [form_eq_pairing, map_add, LinearMap.add_apply, pairing_comm n y x]
  ring

theorem form_succ_apply (m : ℕ) (v : Space (m + 1)) :
    form (m + 1) v = v 0 ^ 2 - ∑ i : Fin m, v i.succ ^ 2 := by
  have h : ∀ i : Fin m, v i.succ * (-1 * v i.succ) = -(v i.succ ^ 2) := fun i => by ring
  simp only [form_eq_pairing, pairing, toLinearMap₂'_apply', dotProduct, mulVec_diagonal,
    Fin.sum_univ_succ, Fin.val_zero, if_true, Fin.val_succ, Nat.add_one_ne_zero, if_false, h,
    Finset.sum_neg_distrib]
  ring

theorem ι_time_mul_self (m : ℕ) :
    CliffordAlgebra.ι (form (m + 1)) (Pi.single 0 1) *
      CliffordAlgebra.ι (form (m + 1)) (Pi.single 0 1) = 1 := by
  rw [CliffordAlgebra.ι_sq_scalar, form_succ_apply]
  simp [Fin.succ_ne_zero]

theorem ι_space_mul_self (m : ℕ) (i : Fin m) :
    CliffordAlgebra.ι (form (m + 1)) (Pi.single i.succ 1) *
      CliffordAlgebra.ι (form (m + 1)) (Pi.single i.succ 1) = -1 := by
  rw [CliffordAlgebra.ι_sq_scalar, form_succ_apply]
  simp [(Fin.succ_ne_zero i).symm, Pi.single_apply, Fin.succ_inj]

end Minkowski.Agreement
