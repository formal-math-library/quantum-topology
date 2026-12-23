import Canon.AlgebraicTopology.InstantonFloer.Setup

namespace InstantonFloer

/-- The entries of the standard holonomy element: `i` and `-i` on the diagonal, `0` off it. -/
theorem holonomyI_val :
    (holonomyI : Matrix (Fin 2) (Fin 2) ℂ) = !![Complex.I, 0; 0, -Complex.I] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [holonomyI, diagI]

/-- Like the quaternion `i`, the element squares to `-1`; so it has order four. -/
theorem holonomyI_mul_self :
    (holonomyI * holonomyI : Matrix.specialUnitaryGroup (Fin 2) ℂ).1 = -1 ∧
      holonomyI ^ 4 = 1 ∧ holonomyI ^ 2 ≠ 1 := by
  have h2 : (holonomyI * holonomyI : Matrix.specialUnitaryGroup (Fin 2) ℂ).1 = -1 := by
    change (holonomyI : Matrix (Fin 2) (Fin 2) ℂ) * (holonomyI : Matrix (Fin 2) (Fin 2) ℂ) = -1
    rw [holonomyI_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨h2, ?_, ?_⟩
  · apply Subtype.ext
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, pow_two]
    change (holonomyI * holonomyI : Matrix.specialUnitaryGroup (Fin 2) ℂ).1 *
      (holonomyI * holonomyI : Matrix.specialUnitaryGroup (Fin 2) ℂ).1 = 1
    rw [h2]
    simp
  · intro h
    rw [pow_two] at h
    have h3 := congrArg Subtype.val h
    rw [h2] at h3
    have h4 := congrFun (congrFun h3 0) 0
    simp at h4
    norm_num at h4

/-- Its trace is `0`: it lies in the conjugacy class of `SU(2)` made of the elements of trace
`0`, and is neither of the central elements `1` and `-1`. -/
theorem trace_holonomyI :
    Matrix.trace (holonomyI : Matrix (Fin 2) (Fin 2) ℂ) = 0 ∧
      (holonomyI : Matrix (Fin 2) (Fin 2) ℂ) ≠ 1 ∧ (holonomyI : Matrix (Fin 2) (Fin 2) ℂ) ≠ -1 := by
  rw [holonomyI_val]
  refine ⟨by simp [Matrix.trace, Fin.sum_univ_two], fun h => ?_, fun h => ?_⟩
  · have h1 := congrFun (congrFun h 0) 0
    simp at h1
    have h2 := congrArg Complex.im h1
    simp at h2
  · have h1 := congrFun (congrFun h 0) 0
    simp at h1
    have h2 := congrArg Complex.im h1
    simp at h2

/-- It is not central: with `j = [[0, 1], [-1, 0]]` one has `i j = - j i`, the relation of the
quaternion units. -/
theorem holonomyI_mul_j :
    (holonomyI : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; -1, 0] =
      -(!![0, 1; -1, 0] * (holonomyI : Matrix (Fin 2) (Fin 2) ℂ)) ∧
    (holonomyI : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; -1, 0] ≠
      !![0, 1; -1, 0] * (holonomyI : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [holonomyI_val]
  refine ⟨?_, fun h => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · have h1 := congrFun (congrFun h 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h1
    have h2 := congrArg Complex.im h1
    simp at h2
    norm_num at h2

/-- Its determinant is `1` and its inverse is its conjugate transpose `diag(-i, i)`. -/
theorem det_holonomyI :
    Matrix.det (holonomyI : Matrix (Fin 2) (Fin 2) ℂ) = 1 ∧
      ((holonomyI⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        !![-Complex.I, 0; 0, Complex.I] := by
  refine ⟨(Matrix.mem_specialUnitaryGroup_iff.1 holonomyI.2).2, ?_⟩
  change star (holonomyI : Matrix (Fin 2) (Fin 2) ℂ) = _
  rw [holonomyI_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]

end InstantonFloer
