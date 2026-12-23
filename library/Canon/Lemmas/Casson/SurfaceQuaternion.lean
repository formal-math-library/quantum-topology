/-
Crossed homomorphisms of the group of the surface of genus two at a quaternion representation.
-/
import Canon.Casson.Heegaard
import Canon.Lemmas.SU2Rep.QuaternionConj

/-!
# A quaternion representation of the group of the surface of genus two

The group of the closed orientable surface of genus two is presented by four generators `a`,
`b`, `c`, `d` and the product of commutators `⁅a, b⁆ ⁅c, d⁆`.  It has the representation
`a ↦ i`, `b ↦ j`, `c ↦ j`, `d ↦ i` by quaternion units, since `⁅i, j⁆ ⁅j, i⁆ = 1`.  This file
computes, for a crossed homomorphism of the free group on the four generators given by its
values on them, its value on the relator and the derivatives of six trace functions.

## Main results

* `Casson.freeCocycle_surfaceRel`: the value on `⁅a, b⁆ ⁅c, d⁆` of the crossed homomorphism with
  given coordinates on `a`, `b`, `c`, `d`.
* `Casson.traceDeriv_surfaceQuaternionRep`: the derivatives along it of the trace functions of
  `a b`, `a c`, `b`, `a`, `a b c`, `a b d`.
-/

open Matrix

namespace Casson

open SU2Rep IsCassonOrientation

/-- The values on the generators of the representation `a ↦ i`, `b ↦ j`, `c ↦ j`, `d ↦ i` of
the free group on `a`, `b`, `c`, `d`. -/
theorem surfaceQuaternionRep_of :
    FreeGroup.lift ![diagI, rotJ, rotJ, diagI] (FreeGroup.of 0) = diagI ∧
      FreeGroup.lift ![diagI, rotJ, rotJ, diagI] (FreeGroup.of 1) = rotJ ∧
      FreeGroup.lift ![diagI, rotJ, rotJ, diagI] (FreeGroup.of 2) = rotJ ∧
      FreeGroup.lift ![diagI, rotJ, rotJ, diagI] (FreeGroup.of 3) = diagI := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [FreeGroup.lift_apply_of] <;> rfl

/-- The derivative of the relator of the surface of genus two at the representation `a ↦ i`,
`b ↦ j`, `c ↦ j`, `d ↦ i`: the value on `⁅a, b⁆ ⁅c, d⁆` of the crossed homomorphism of the free
group whose values on the four generators have the coordinates `x`. -/
theorem freeCocycle_surfaceRel (x : Fin 4 → Fin 3 → ℝ) :
    freeCocycle (FreeGroup.lift ![diagI, rotJ, rotJ, diagI])
        (fun i => su2Mat (x i 0) (x i 1) (x i 2))
        (commutatorWord (g := 2) fun i : Fin 4 => FreeGroup.of i) =
      su2Mat (2 * (x 0 0 - x 3 0)) (2 * (x 2 1 - x 1 1))
        (2 * (x 0 2 - x 1 2 + x 2 2 - x 3 2)) := by
  obtain ⟨h0, h1, h2, h3⟩ := surfaceQuaternionRep_of
  have hw : commutatorWord (g := 2) (fun i : Fin 4 => (FreeGroup.of i : FreeGroup (Fin 4))) =
      FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ *
        (FreeGroup.of 2 * FreeGroup.of 3 * (FreeGroup.of 2)⁻¹ * (FreeGroup.of 3)⁻¹) := by
    simp [commutatorWord, List.ofFn_succ]
  rw [hw]
  simp only [mul_assoc]
  simp only [freeCocycle_mul, freeCocycle_of, freeCocycle_inv_of, h0, h1, h2, h3,
    map_inv, inv_inv, diagI_conj_su2Mat, inv_diagI_conj_su2Mat, rotJ_conj_su2Mat,
    inv_rotJ_conj_su2Mat, su2Mat_add, su2Mat_neg]
  congr 1 <;> ring

/-- The images of the words `a b`, `a c`, `b`, `a`, `a b c`, `a b d` under the representation
`a ↦ i`, `b ↦ j`, `c ↦ j`, `d ↦ i`: the quaternions `k`, `k`, `j`, `i`, `-i`, `j`. -/
theorem surfaceQuaternionRep_words :
    (FreeGroup.lift ![diagI, rotJ, rotJ, diagI] (FreeGroup.of 0 * FreeGroup.of 1)).1 =
        su2Mat 0 0 1 ∧
      (FreeGroup.lift ![diagI, rotJ, rotJ, diagI] (FreeGroup.of 0 * FreeGroup.of 2)).1 =
        su2Mat 0 0 1 ∧
      (FreeGroup.lift ![diagI, rotJ, rotJ, diagI] (FreeGroup.of 1)).1 = su2Mat 0 1 0 ∧
      (FreeGroup.lift ![diagI, rotJ, rotJ, diagI] (FreeGroup.of 0)).1 = su2Mat 1 0 0 ∧
      (FreeGroup.lift ![diagI, rotJ, rotJ, diagI]
        (FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 2)).1 = su2Mat (-1) 0 0 ∧
      (FreeGroup.lift ![diagI, rotJ, rotJ, diagI]
        (FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 3)).1 = su2Mat 0 1 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := surfaceQuaternionRep_of
  have hk : diagI.1 * rotJ.1 = su2Mat 0 0 1 := by
    rw [coe_diagI, coe_rotJ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [su2Mat, Matrix.mul_apply, Fin.sum_univ_two]
  have hkj : su2Mat 0 0 1 * rotJ.1 = su2Mat (-1) 0 0 := by
    rw [coe_rotJ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [su2Mat, Matrix.mul_apply, Fin.sum_univ_two]
  have hki : su2Mat 0 0 1 * diagI.1 = su2Mat 0 1 0 := by
    rw [coe_diagI]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [su2Mat, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [map_mul, h0, h1, Submonoid.coe_mul, hk]
  · rw [map_mul, h0, h2, Submonoid.coe_mul, hk]
  · rw [h1, coe_rotJ_eq_su2Mat]
  · rw [h0, coe_diagI_eq_su2Mat]
  · rw [map_mul, map_mul, h0, h1, h2, Submonoid.coe_mul, Submonoid.coe_mul, hk, hkj]
  · rw [map_mul, map_mul, h0, h1, h3, Submonoid.coe_mul, Submonoid.coe_mul, hk, hki]

/-- The derivatives of the trace functions of the words `a b`, `a c`, `b`, `a`, `a b c`,
`a b d` at the representation `a ↦ i`, `b ↦ j`, `c ↦ j`, `d ↦ i`, along the crossed
homomorphism of the free group whose values on the four generators have the coordinates `x`. -/
theorem traceDeriv_surfaceQuaternionRep (x : Fin 4 → Fin 3 → ℝ) :
    traceDeriv (FreeGroup.lift ![diagI, rotJ, rotJ, diagI]) (FreeGroup.of 0 * FreeGroup.of 1)
        (freeCocycle (FreeGroup.lift ![diagI, rotJ, rotJ, diagI])
          fun g => su2Mat (x g 0) (x g 1) (x g 2)) = -2 * x 0 2 + 2 * x 1 2 ∧
      traceDeriv (FreeGroup.lift ![diagI, rotJ, rotJ, diagI]) (FreeGroup.of 0 * FreeGroup.of 2)
        (freeCocycle (FreeGroup.lift ![diagI, rotJ, rotJ, diagI])
          fun g => su2Mat (x g 0) (x g 1) (x g 2)) = -2 * x 0 2 + 2 * x 2 2 ∧
      traceDeriv (FreeGroup.lift ![diagI, rotJ, rotJ, diagI]) (FreeGroup.of 1)
        (freeCocycle (FreeGroup.lift ![diagI, rotJ, rotJ, diagI])
          fun g => su2Mat (x g 0) (x g 1) (x g 2)) = -2 * x 1 1 ∧
      traceDeriv (FreeGroup.lift ![diagI, rotJ, rotJ, diagI]) (FreeGroup.of 0)
        (freeCocycle (FreeGroup.lift ![diagI, rotJ, rotJ, diagI])
          fun g => su2Mat (x g 0) (x g 1) (x g 2)) = -2 * x 0 0 ∧
      traceDeriv (FreeGroup.lift ![diagI, rotJ, rotJ, diagI])
        (FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 2)
        (freeCocycle (FreeGroup.lift ![diagI, rotJ, rotJ, diagI])
          fun g => su2Mat (x g 0) (x g 1) (x g 2)) = 2 * x 0 0 + 2 * x 1 0 - 2 * x 2 0 ∧
      traceDeriv (FreeGroup.lift ![diagI, rotJ, rotJ, diagI])
        (FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 3)
        (freeCocycle (FreeGroup.lift ![diagI, rotJ, rotJ, diagI])
          fun g => su2Mat (x g 0) (x g 1) (x g 2)) = -2 * x 0 1 + 2 * x 1 1 + 2 * x 3 1 := by
  obtain ⟨h0, h1, -, -⟩ := surfaceQuaternionRep_of
  obtain ⟨w0, w1, w2, w3, w4, w5⟩ := surfaceQuaternionRep_words
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [traceDeriv, w0, freeCocycle_mul, freeCocycle_of, h0, diagI_conj_su2Mat,
      su2Mat_add, re_trace_su2Mat_mul]
    ring
  · simp only [traceDeriv, w1, freeCocycle_mul, freeCocycle_of, h0, diagI_conj_su2Mat,
      su2Mat_add, re_trace_su2Mat_mul]
    ring
  · simp only [traceDeriv, w2, freeCocycle_of, re_trace_su2Mat_mul]
    ring
  · simp only [traceDeriv, w3, freeCocycle_of, re_trace_su2Mat_mul]
    ring
  · simp only [traceDeriv, w4]
    simp only [mul_assoc]
    simp only [freeCocycle_mul, freeCocycle_of, h0, h1, diagI_conj_su2Mat, rotJ_conj_su2Mat,
      su2Mat_add, re_trace_su2Mat_mul]
    ring
  · simp only [traceDeriv, w5]
    simp only [mul_assoc]
    simp only [freeCocycle_mul, freeCocycle_of, h0, h1, diagI_conj_su2Mat, rotJ_conj_su2Mat,
      su2Mat_add, re_trace_su2Mat_mul]
    ring

end Casson
