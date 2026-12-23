/-
The half turn about a horizontal axis through the base point of hyperbolic 3-space.
-/
import Canon.Hyperbolic.ChernSimons
import Canon.Lemmas.Hyperbolic.MoebiusDerivative

/-!
# The half turn

The half turn about a horizontal axis through the base point turns the vertical direction round.  A
map to `SL(2, ℂ)` may be multiplied by it on the right without a change of its form
`-1/6 tr ((g⁻¹ dg)³)`.

## Main results

* `Checks.ChernSimonsMetric.fderiv_halfTurn`
* `Checks.ChernSimonsMetric.chernSimonsDensity_mul_halfTurn`
-/

open Filter Topology ComplexConjugate Hyperbolic
open scoped MatrixGroups ContDiff

noncomputable section

namespace Checks.ChernSimonsMetric

open UpperHalfSpace

/-- The half turn `z ↦ -1/z`. -/
def halfTurn : SL(2, ℂ) := ⟨!![0, 1; -1, 0], by simp⟩

/-- The half turn in coordinates, on the vertical axis. -/
theorem coords_halfTurn_smul_mk {t : ℝ} (ht : 0 < t) :
    coords (halfTurn • UpperHalfSpace.mk 0 t ht) = (0, t⁻¹) := by
  have hd : denom halfTurn (UpperHalfSpace.mk 0 t ht) = t ^ 2 := by simp [denom, halfTurn]
  refine Prod.ext ?_ ?_
  · rw [coords_fst, smul_z, hd]
    simp [halfTurn]
  · rw [coords_snd, smul_t, hd]
    show t / t ^ 2 = t⁻¹
    field_simp

/-- The half turn fixes the base point. -/
theorem moebius_halfTurn_basePoint : moebius halfTurn basePoint = basePoint :=
  coords_injective ((coords_halfTurn_smul_mk one_pos).trans (Prod.ext rfl inv_one))

/-- **The half turn turns the vertical direction round.** -/
theorem fderiv_halfTurn :
    fderiv ℝ (coordinateMap (moebius halfTurn)) (coords basePoint) (0, 1) = (0, -1) := by
  have h1 := (differentiableAt_coordinateMap (moebius halfTurn) basePoint).hasFDerivAt
    |>.hasLineDerivAt (0, 1)
  have h2 : HasDerivAt (fun s : ℝ => ((0 : ℂ), (1 + s)⁻¹)) (0, -1) 0 := by
    refine (hasDerivAt_const _ _).prodMk ?_
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).fun_inv (by simp)
  refine HasDerivAt.unique h1 (h2.congr_of_eventuallyEq ?_)
  filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with s hs
  have hs' : 0 < 1 + s := by linarith
  rw [← coords_halfTurn_smul_mk hs', show coords basePoint + s • ((0 : ℂ), (1 : ℝ)) =
    coords (UpperHalfSpace.mk 0 (1 + s) hs') from Prod.ext
      ((congrArg (0 + ·) (smul_zero s)).trans (add_zero 0)) (congrArg (1 + ·) (mul_one s))]
  exact coordinateMap_coords _ _

/-- Multiplication by the half turn on the right, on the entries. -/
def mulHalfTurn : (Fin 2 → Fin 2 → ℂ) ≃L[ℝ] (Fin 2 → Fin 2 → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun X i => ![-X i 1, X i 0]
      invFun := fun X i => ![X i 1, -X i 0]
      map_add' := fun X Y => by
        ext i j
        fin_cases j <;> simp [add_comm]
      map_smul' := fun c X => by
        ext i j
        fin_cases j <;> simp
      left_inv := fun X => by
        ext i j
        fin_cases j <;> simp
      right_inv := fun X => by
        ext i j
        fin_cases j <;> simp }

/-- The entries of the product with the half turn. -/
theorem gaugeEntries_mul_halfTurn (g : UpperHalfSpace → SL(2, ℂ)) :
    gaugeEntries (fun p => g p * halfTurn) = mulHalfTurn ∘ gaugeEntries g := by
  funext x i j
  by_cases hx : 0 < x.2
  · simp only [gaugeEntries, dif_pos hx, Function.comp_apply, Matrix.SpecialLinearGroup.coe_mul]
    fin_cases j <;> simp [mulHalfTurn, halfTurn, Matrix.mul_apply, Fin.sum_univ_two]
  · simp only [gaugeEntries, dif_neg hx, Function.comp_apply, map_zero]

/-- **The half turn on the right does not change the form.** -/
theorem chernSimonsDensity_mul_halfTurn (g : UpperHalfSpace → SL(2, ℂ)) (x : ℂ × ℝ) :
    chernSimonsDensity (fun p => g p * halfTurn) x = chernSimonsDensity g x := by
  set W : Matrix (Fin 2) (Fin 2) ℂ := halfTurn.1 with hW
  have hm : ∀ X, Matrix.of (mulHalfTurn X) = Matrix.of X * W := fun X => by
    ext i j
    fin_cases j <;> simp [mulHalfTurn, hW, halfTurn, Matrix.mul_apply, Fin.sum_univ_two]
  have hu : W * W⁻¹ = 1 := Matrix.mul_nonsing_inv _ (by rw [hW, halfTurn.det_coe]; exact isUnit_one)
  have hc : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ, W⁻¹ * X * W * (W⁻¹ * Y * W) = W⁻¹ * (X * Y) * W :=
    fun X Y => by
      rw [show W⁻¹ * X * W * (W⁻¹ * Y * W) = W⁻¹ * X * (W * W⁻¹) * Y * W by noncomm_ring, hu]
      noncomm_ring
  have hA : ∀ v, (Matrix.of (gaugeEntries (fun p => g p * halfTurn) x))⁻¹ *
      Matrix.of (fderiv ℝ (gaugeEntries fun p => g p * halfTurn) x v) =
        W⁻¹ * ((Matrix.of (gaugeEntries g x))⁻¹ * Matrix.of (fderiv ℝ (gaugeEntries g) x v)) * W :=
    fun v => by
      rw [gaugeEntries_mul_halfTurn, ContinuousLinearEquiv.comp_fderiv]
      show (Matrix.of (mulHalfTurn _))⁻¹ * Matrix.of (mulHalfTurn _) = _
      rw [hm, hm, Matrix.mul_inv_rev]
      noncomm_ring
  simp only [chernSimonsDensity, hA, hc, ← Matrix.mul_sub, ← Matrix.sub_mul]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hu, Matrix.one_mul]

end Checks.ChernSimonsMetric

end
