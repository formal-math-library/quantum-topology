/-
Rescaling the rows of a map of the plane towards their tangent lines at the middle column.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Analysis.PlanePartials

/-!
# Rescaling rows

Let `F` be a smooth map of the plane into a Banach space. For `l ≠ 0` the row `y ↦ F (y, t)` is
rescaled about its point on the column `y = 0` to the row `y ↦ l⁻¹ • (F (l * y, t) - F (0, t))`.
By Hadamard's lemma these rows extend smoothly to `l = 0`, where the row is the line
`y ↦ y • ∂₁F (0, t)` spanned by the tangent vector of the row at the middle column. This
straightens the rows of a band: `l = 1` gives the rows of `F`, and `l = 0` their tangent lines.

## Main definitions and results

* `RowRescale.rowRescale F l`: the rows of `F` rescaled by `l`, measured from the middle column.
* `RowRescale.contDiff_rowRescale`: it is jointly smooth in `l` and the point of the plane.
* `RowRescale.rowRescale_of_ne`, `RowRescale.rowRescale_zero`, `RowRescale.rowRescale_one`: its
  values for `l ≠ 0`, `l = 0` and `l = 1`.
* `RowRescale.hasDerivAt_rowRescale`: its derivative along the rows.
* `RowRescale.rowRescale_of_affine`: a row that is a line is not changed.
-/

open scoped ContDiff Topology
open Set MeasureTheory

noncomputable section

namespace RowRescale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {F : ℝ × ℝ → E}

/-- The rows of `F` rescaled by `l` about the column `y = 0`, measured from their points on this
column: for `l ≠ 0` the map `(y, t) ↦ l⁻¹ • (F (l * y, t) - F (0, t))`, and for `l = 0` the map
`(y, t) ↦ y • ∂₁F (0, t)`. It is the mean over `s ∈ [0, 1]` of the derivative of `F` along the
row at `(s * l * y, t)`, applied to `y`. -/
def rowRescale (F : ℝ × ℝ → E) (l : ℝ) (q : ℝ × ℝ) : E :=
  ∫ s in (0 : ℝ)..1, fderiv ℝ F (s * l * q.1, q.2) (q.1, 0)

/-- The rescaled rows are jointly smooth in the scale and the point of the plane. -/
theorem contDiff_rowRescale (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => rowRescale F p.1 p.2 := by
  refine contDiff_intervalIntegral_of_contDiff
    (ψ := fun (p : ℝ × (ℝ × ℝ)) (s : ℝ) => fderiv ℝ F (s * p.1 * p.2.1, p.2.2) (p.2.1, 0)) ?_
  have h1 : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
  have h2 : ContDiff ℝ ∞ fun z : (ℝ × (ℝ × ℝ)) × ℝ => (z.2 * z.1.1 * z.1.2.1, z.1.2.2) := by
    fun_prop
  have h3 : ContDiff ℝ ∞ fun z : (ℝ × (ℝ × ℝ)) × ℝ => (z.1.2.1, (0 : ℝ)) := by
    fun_prop
  exact (h1.comp h2).clm_apply h3

/-- For a scale `l ≠ 0` the rescaled row is the row of `F` rescaled about its point on the
middle column. -/
theorem rowRescale_of_ne (hF : ContDiff ℝ ∞ F) {l : ℝ} (hl : l ≠ 0) (q : ℝ × ℝ) :
    rowRescale F l q = l⁻¹ • (F (l * q.1, q.2) - F (0, q.2)) := by
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => F (s * l * q.1, q.2))
      (l • fderiv ℝ F (s * l * q.1, q.2) (q.1, 0)) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ => s * l * q.1) (l * q.1) s := by
      simpa using ((hasDerivAt_id s).mul_const l).mul_const q.1
    have h2 : HasDerivAt (fun s : ℝ => (s * l * q.1, q.2)) (l * q.1, (0 : ℝ)) s :=
      h1.prodMk (hasDerivAt_const s q.2)
    have h3 := ((hF.differentiable (by simp)) (s * l * q.1, q.2)).hasFDerivAt.comp_hasDerivAt
      s h2
    have e : ((l * q.1, (0 : ℝ)) : ℝ × ℝ) = l • (q.1, (0 : ℝ)) := by simp
    rw [e, map_smul] at h3
    exact h3
  have h1 : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
  have hc : Continuous fun s : ℝ => fderiv ℝ F (s * l * q.1, q.2) (q.1, 0) :=
    (h1.continuous.comp (by fun_prop)).clm_apply continuous_const
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hc.const_smul l).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_smul] at h
  simp only [one_mul, zero_mul] at h
  rw [rowRescale, ← h, smul_smul, inv_mul_cancel₀ hl, one_smul]

/-- For the scale `0` the rescaled row is the tangent line of the row of `F` at the middle
column. -/
theorem rowRescale_zero (F : ℝ × ℝ → E) (q : ℝ × ℝ) :
    rowRescale F 0 q = fderiv ℝ F (0, q.2) (q.1, 0) := by
  simp [rowRescale]

/-- For the scale `1` the rescaled row is the row of `F`, measured from its point on the middle
column. -/
theorem rowRescale_one (hF : ContDiff ℝ ∞ F) (q : ℝ × ℝ) :
    rowRescale F 1 q = F q - F (0, q.2) := by
  rw [rowRescale_of_ne hF one_ne_zero]
  simp

omit [CompleteSpace E] in
/-- The rescaled rows start at the origin. -/
theorem rowRescale_zero_left (F : ℝ × ℝ → E) (l t : ℝ) : rowRescale F l (0, t) = 0 := by
  have e : (((0 : ℝ), (0 : ℝ)) : ℝ × ℝ) = 0 := rfl
  simp [rowRescale, e]

/-- The derivative of a rescaled row along the row is the derivative of `F` along its row at
the rescaled point. -/
theorem hasDerivAt_rowRescale (hF : ContDiff ℝ ∞ F) (l y t : ℝ) :
    HasDerivAt (fun y' => rowRescale F l (y', t)) (fderiv ℝ F (l * y, t) (1, 0)) y := by
  rcases eq_or_ne l 0 with rfl | hl
  · have e : (fun y' => rowRescale F 0 (y', t)) = fun y' => y' • fderiv ℝ F (0, t) (1, 0) := by
      funext y'
      rw [rowRescale_zero, ← map_smul]
      simp
    rw [e, zero_mul]
    simpa using (hasDerivAt_id y).smul_const (fderiv ℝ F (0, t) (1, 0))
  · have e : (fun y' => rowRescale F l (y', t)) = fun y' => l⁻¹ • (F (l * y', t) - F (0, t)) :=
      funext fun y' => rowRescale_of_ne hF hl (y', t)
    rw [e]
    have h1 : HasDerivAt (fun y' : ℝ => l * y') l y := by
      simpa using (hasDerivAt_id y).const_mul l
    have h2 : HasDerivAt (fun y' : ℝ => (l * y', t)) (l, (0 : ℝ)) y :=
      h1.prodMk (hasDerivAt_const y t)
    have h3 := ((hF.differentiable (by simp)) (l * y, t)).hasFDerivAt.comp_hasDerivAt y h2
    have h4 := (h3.sub_const (F (0, t))).const_smul l⁻¹
    have e' : l⁻¹ • fderiv ℝ F (l * y, t) (l, 0) = fderiv ℝ F (l * y, t) (1, 0) := by
      rw [← map_smul]
      congr 1
      ext <;> simp [hl]
    rw [← e']
    exact h4

/-- A row of `F` that is a line is not changed by the rescaling. -/
theorem rowRescale_of_affine (hF : ContDiff ℝ ∞ F) {t : ℝ} {A v : E}
    (h : ∀ y, F (y, t) = A + y • v) (l y : ℝ) : rowRescale F l (y, t) = y • v := by
  have hd : ∀ y', fderiv ℝ F (y', t) (1, 0) = v := by
    intro y'
    refine fderiv_apply_one_zero (hF.differentiable (by simp)).differentiableAt ?_
    have e : (fun y'' => F (y'', t)) = fun y'' => A + y'' • v := funext h
    rw [e]
    simpa using ((hasDerivAt_id y').smul_const v).const_add A
  have e : ∀ s : ℝ, fderiv ℝ F (s * l * y, t) (y, 0) = y • v := by
    intro s
    have e1 : ((y, (0 : ℝ)) : ℝ × ℝ) = y • ((1 : ℝ), (0 : ℝ)) := by simp
    rw [e1, map_smul, hd]
  simp [rowRescale, e]

end RowRescale

end
