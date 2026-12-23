/-
Tests for the data of the classical series.
-/
import Canon.Hopf.FRT.Classical.Datum
import Canon.QuantumGroup.GlCartan

/-!
# Tests for the classical series

* The dimension, the rank, the least parameter and the scale take the values of `sl_n`,
  `so_{2n+1}`, `sp_{2n}` and `so_{2n}`.
* The Cartan data are those of the simple roots: the symmetrised matrix is the scaled Gram
  matrix of the roots. Below the least parameter of type `D` this fails.
* The small Cartan matrices are displayed; the matrices of types `B` and `C` are each other's
  transposes and are not symmetric.
* In type `A` the datum is the one of `gl_n`.
* The weights of the vector representation are paired with the roots as in `so_5` and `sp_4`.
-/

namespace ClassicalSeries.DatumSanity

open Matrix

/-- The dimensions of `sl_4`, `so_7`, `sp_6` and `so_8`. -/
theorem dim_values : A.dim 4 = 4 ∧ B.dim 3 = 7 ∧ C.dim 3 = 6 ∧ D.dim 4 = 8 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The ranks of `sl_4`, `so_7`, `sp_6` and `so_8`. -/
theorem rank_values : A.rank 4 = 3 ∧ B.rank 3 = 3 ∧ C.rank 3 = 3 ∧ D.rank 4 = 4 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The least cases are `sl_2`, `so_3`, `sp_2` and `so_4`. -/
theorem dim_minParam :
    A.dim A.minParam = 2 ∧ B.dim B.minParam = 3 ∧ C.dim C.minParam = 2 ∧ D.dim D.minParam = 4 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The least parameter gives semisimple series of rank `1`, `1`, `1`, `2`. -/
theorem rank_minParam :
    A.rank A.minParam = 1 ∧ B.rank B.minParam = 1 ∧ C.rank C.minParam = 1 ∧ D.rank D.minParam = 2 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The four series are different. -/
theorem series_ne : A ≠ B ∧ A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D ∧ C ≠ D := by decide

/-- There is no series besides the four. -/
theorem series_cases (S : ClassicalSeries) : S = A ∨ S = B ∨ S = C ∨ S = D := by
  rcases S with _ | (_ | _) | _ <;> decide

/-- The form is scaled for type `B` alone. -/
theorem scale_values : A.scale = 1 ∧ B.scale = 2 ∧ C.scale = 1 ∧ D.scale = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Link. In type `A` the datum is `QuantumGroup.glCartan`. -/
theorem cartanDatum_A_eq_glCartan (n : ℕ) : A.cartanDatum n = QuantumGroup.glCartan n :=
  rfl

/-- The Cartan matrix of `sl_3`. -/
theorem cartan_A_three : (A.cartanDatum 3).cartan = !![2, -1; -1, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The Cartan matrix of `so_5`, the short root last. -/
theorem cartan_B_two : (B.cartanDatum 2).cartan = !![2, -1; -2, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The Cartan matrix of `sp_4`, the long root last. -/
theorem cartan_C_two : (C.cartanDatum 2).cartan = !![2, -2; -1, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The Cartan matrix of `so_8`: the node `1` is joined to the three others. -/
theorem cartan_D_four :
    (D.cartanDatum 4).cartan = !![2, -1, 0, 0; -1, 2, -1, -1; 0, -1, 2, 0; 0, -1, 0, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The two short roots of `sp_6` come first, the short root of `so_7` last. -/
theorem symmetrizer_values :
    (B.cartanDatum 3).d = ![2, 2, 1] ∧ (C.cartanDatum 3).d = ![1, 1, 2] ∧
      (A.cartanDatum 4).d = ![1, 1, 1] ∧ (D.cartanDatum 4).d = ![1, 1, 1, 1] :=
  by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;> rfl)

/-- The matrices of types `B` and `C` are not symmetric. -/
theorem cartan_B_not_symm : ¬ (B.cartanDatum 2).cartan.IsSymm := by decide

/-- The symmetrised Cartan matrices are the scaled Gram matrices of the simple roots. -/
theorem gram_values :
    ∀ n ∈ [2, 3, 4], ∀ S ∈ [A, B, C, D], ∀ i j : Fin (S.rank n),
      ((S.cartanDatum n).d i : ℤ) * (S.cartanDatum n).cartan i j =
        (S.scale : ℤ) * (S.simpleRoot n i ⬝ᵥ S.simpleRoot n j) := by
  decide

/-- The same for the least cases `so_3` and `sp_2`. -/
theorem gram_least :
    ∀ S ∈ [B, C], ∀ i j : Fin (S.rank 1),
      ((S.cartanDatum 1).d i : ℤ) * (S.cartanDatum 1).cartan i j =
        (S.scale : ℤ) * (S.simpleRoot 1 i ⬝ᵥ S.simpleRoot 1 j) := by
  decide

/-- In `so_2`, below the least parameter of type `D`, the data are not those of a root. -/
theorem gram_D_one_fails :
    ¬ ∀ i j : Fin (D.rank 1), ((D.cartanDatum 1).d i : ℤ) * (D.cartanDatum 1).cartan i j =
      (D.scale : ℤ) * (D.simpleRoot 1 i ⬝ᵥ D.simpleRoot 1 j) := by
  decide

/-- The roots of `so_5`, `sp_4` and `so_4`. -/
theorem simpleRoot_values :
    B.simpleRoot 2 = ![![1, -1], ![0, 1]] ∧ C.simpleRoot 2 = ![![1, -1], ![0, 2]] ∧
      D.simpleRoot 2 = ![![1, -1], ![1, 1]] := by
  refine ⟨?_, ?_, ?_⟩ <;> (ext i l; fin_cases i <;> fin_cases l <;> rfl)

/-- The exponents of `K` on the vector representation, whose highest weight is last. -/
theorem rootWeightPairing_values :
    A.rootWeightPairing 2 = ![![-1, 1]] ∧
      B.rootWeightPairing 2 = ![![-2, 2, 0, -2, 2], ![0, -2, 0, 2, 0]] ∧
      C.rootWeightPairing 2 = ![![-1, 1, -1, 1], ![0, -2, 2, 0]] ∧
      D.rootWeightPairing 2 = ![![-1, 1, -1, 1], ![-1, -1, 1, 1]] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext i a; fin_cases i <;> fin_cases a <;> rfl)

/-- The highest weight, on the last vector, is the first fundamental one: it pairs to zero with
every root after the first. -/
theorem rootWeightPairing_last :
    ∀ n ∈ [2, 3, 4], ∀ S ∈ [B, C], ∀ (i : Fin (S.rank n)) (a : Fin (S.dim n)),
      (a : ℕ) + 1 = S.dim n →
        S.rootWeightPairing n i a = if (i : ℕ) = 0 then (S.scale : ℤ) else 0 := by
  decide

end ClassicalSeries.DatumSanity
