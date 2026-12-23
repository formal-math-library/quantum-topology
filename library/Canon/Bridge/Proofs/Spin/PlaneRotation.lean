/-
A change of frame followed by a rotation of a plane.
-/
import Canon.Lemmas.Matrix.DetPosRotation

/-!
# A change of frame followed by a rotation of a plane

## Main results

* `Matrix.exists_detPos_planeRotation_mul`: the turns of two coordinate planes are conjugate.
-/

open Module

noncomputable section

namespace Matrix

variable {n : ℕ}

/-- For two different indices `i`, `j` of `n ≥ 3` there is a matrix of positive determinant that
conjugates the turn of the first two coordinates into the turn of the coordinates `i` and `j`. -/
theorem exists_detPos_planeRotation_mul (hn : 3 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    ∃ g : Matrix (Fin n) (Fin n) ℝ, g ∈ DetPos (Fin n) ∧
      ∀ z : ℂ, planeRotation i j z * g =
        g * planeRotation (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ z := by
  classical
  set a : Fin n := ⟨0, by omega⟩
  set b : Fin n := ⟨1, by omega⟩
  set c : Fin n := ⟨2, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  have hac : c ≠ a := by simp [a, c, Fin.ext_iff]
  have hbc : c ≠ b := by simp [b, c, Fin.ext_iff]
  obtain ⟨σ, hσa, hσb⟩ : ∃ σ : Equiv.Perm (Fin n), σ a = i ∧ σ b = j := by
    refine ⟨(Equiv.swap a i).trans (Equiv.swap (Equiv.swap a i b) j), ?_, ?_⟩
    · rw [Equiv.trans_apply, Equiv.swap_apply_left]
      refine Equiv.swap_apply_of_ne_of_ne (fun h => hab ?_) hij
      exact (Equiv.swap a i).injective (by rw [Equiv.swap_apply_left]; exact h)
    · rw [Equiv.trans_apply, Equiv.swap_apply_left]
  set d : Fin n → ℝ := Function.update (fun _ => 1) c ((Equiv.Perm.sign σ : ℤ) : ℝ)
  have hda : d a = 1 := Function.update_of_ne hac.symm _ _
  have hdb : d b = 1 := Function.update_of_ne hbc.symm _ _
  refine ⟨Matrix.of fun r s => if σ s = r then d s else 0, ?_, fun z => ?_⟩
  · have he : (Matrix.of fun r s => if σ s = r then d s else 0) =
        ((diagonal d).submatrix σ.symm id : Matrix (Fin n) (Fin n) ℝ) := by
      ext r s
      simp only [of_apply, submatrix_apply, diagonal_apply, id_eq, Equiv.symm_apply_eq]
      by_cases hs : σ s = r
      · rw [if_pos hs, if_pos hs.symm, show σ.symm r = s by rw [← hs, Equiv.symm_apply_apply]]
      · rw [if_neg hs, if_neg (fun h => hs h.symm)]
    rw [he]
    change 0 < ((diagonal d).submatrix σ.symm id : Matrix (Fin n) (Fin n) ℝ).det
    have hdet : ((diagonal d).submatrix σ.symm id).det =
        ((Equiv.Perm.sign σ.symm : ℤ) : ℝ) * (diagonal d).det := det_permute _ _
    rw [hdet, det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ c)]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  · ext r s
    obtain ⟨x, rfl⟩ := σ.surjective r
    rw [mul_apply, mul_apply, Finset.sum_eq_single (σ s) (fun k _ hk => by simp [hk.symm])
      (fun h => absurd (Finset.mem_univ _) h), Finset.sum_eq_single x
      (fun k _ hk => by simp [σ.apply_eq_iff_eq, hk])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp only [of_apply, if_pos, planeRotation_apply]
    rw [← hσa, ← hσb]
    simp only [σ.apply_eq_iff_eq]
    by_cases hxa : x = a
    · subst hxa
      by_cases hsa : a = s <;> by_cases hsb : b = s <;> simp_all
    · by_cases hxb : x = b
      · subst hxb
        by_cases hsa : a = s <;> by_cases hsb : b = s <;> simp_all
      · by_cases hxs : x = s <;> simp_all [mul_comm]

end Matrix
