/-
A path from the identity to a diagonal matrix.
-/
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.ProductDensity

/-!
# A path to a diagonal matrix

In the first and last coordinate of `ℂ³` a diagonal matrix of determinant one is a product of
elementary matrices, so there is a family `V (c, s)` of matrices of determinant one, algebraic in
`c`, `c⁻¹`, `s`, equal to the identity for `s = 0` and to `diag (c, 1, c⁻¹)` for `s = 1`. Composed
with two functions on hyperbolic space its cubic density is zero.

## Main definitions and results

* `FiniteTypeFoundations.collarMatrix`, `collarMap`.
* `FiniteTypeFoundations.cubicDensity_collarMap`: the density is zero.
-/

noncomputable section

open Matrix Filter Topology Hyperbolic Hyperbolic.UpperHalfSpace
open scoped MatrixGroups ContDiff

namespace FiniteTypeFoundations

/-- The entries of the family. -/
def collarEntries (c s : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(1 - s ^ 2) ^ 2 + (1 - (1 - s ^ 2) ^ 2) * c, 0,
      (c - 1) * (s * (1 - s ^ 2) * (2 - s ^ 2));
    0, 1, 0;
    (1 - c⁻¹) * (s * (1 - s ^ 2)), 0, (1 - s ^ 2) ^ 2 + (1 - (1 - s ^ 2) ^ 2) * c⁻¹]

/-- The family has determinant one. -/
theorem det_collarEntries {c : ℂ} (hc : c ≠ 0) (s : ℂ) : (collarEntries c s).det = 1 := by
  simp [collarEntries, det_fin_three]
  field_simp
  ring

/-- The matrix of the family. -/
def collarMatrix (c : ℂ) (hc : c ≠ 0) (s : ℂ) : SL(3, ℂ) :=
  ⟨collarEntries c s, det_collarEntries hc s⟩

/-- The family starts at the identity. -/
theorem collarMatrix_zero (c : ℂ) (hc : c ≠ 0) : collarMatrix c hc 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [collarMatrix, collarEntries]

/-- The family ends at the diagonal matrix. -/
theorem collarMatrix_one (c : ℂ) (hc : c ≠ 0) :
    (collarMatrix c hc 1 : Matrix (Fin 3) (Fin 3) ℂ) = diagonal ![c, 1, c⁻¹] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [collarMatrix, collarEntries]

/-- The family along two functions. -/
def collarMap (c s : ℂ × ℝ → ℂ) (hc : ∀ x, c x ≠ 0) (p : UpperHalfSpace) : SL(3, ℂ) :=
  collarMatrix (c (coords p)) (hc _) (s (coords p))

variable {c s : ℂ × ℝ → ℂ} {hc : ∀ x, c x ≠ 0} {x : ℂ × ℝ}

/-- The entries along two functions. -/
theorem matrixEntries_collarMap (hx : 0 < x.2) :
    matrixEntries (collarMap c s hc) x = fun i j => collarEntries (c x) (s x) i j := by
  obtain ⟨q, rfl⟩ := exists_coords_eq hx
  rw [matrixEntries_coords]
  rfl

/-- Where the second function vanishes nearby the map is the identity. -/
theorem matrixEntries_collarMap_eventuallyEq_one (hx : 0 < x.2) (h : s =ᶠ[𝓝 x] fun _ => 0) :
    matrixEntries (collarMap c s hc) =ᶠ[𝓝 x] fun _ i j => (1 : Matrix (Fin 3) (Fin 3) ℂ) i j := by
  filter_upwards [h, isOpen_halfSpace.mem_nhds hx] with y hy hy'
  obtain ⟨q, rfl⟩ := exists_coords_eq hy'
  simp only [matrixEntries_coords, collarMap, hy, collarMatrix_zero]
  rfl

/-- The family is smooth in its parameters. -/
theorem contDiffAt_collarEntries {z : ℂ × ℂ} (hz : z.1 ≠ 0) (i j : Fin 3) {e : WithTop ℕ∞} :
    ContDiffAt ℂ e (fun w : ℂ × ℂ => collarEntries w.1 w.2 i j) z := by
  have h1 : ContDiffAt ℂ e (fun w : ℂ × ℂ => w.1) z := contDiffAt_fst
  have h2 : ContDiffAt ℂ e (fun w : ℂ × ℂ => w.2) z := contDiffAt_snd
  have hq := (contDiffAt_const (c := (1 : ℂ))).sub (h2.pow 2)
  have hi := h1.inv hz
  fin_cases i <;> fin_cases j <;> simp [collarEntries]
  exacts [(hq.pow 2).add ((contDiffAt_const.sub (hq.pow 2)).mul h1), contDiffAt_const,
    (h1.sub contDiffAt_const).mul ((h2.mul hq).mul (contDiffAt_const.sub (h2.pow 2))),
    contDiffAt_const, contDiffAt_const, contDiffAt_const,
    (contDiffAt_const.sub hi).mul (h2.mul hq), contDiffAt_const,
    (hq.pow 2).add ((contDiffAt_const.sub (hq.pow 2)).mul hi)]

/-- The map is smooth where the functions are, or where the second one vanishes nearby. -/
theorem contDiffAt_matrixEntries_collarMap {e : WithTop ℕ∞} (hx : 0 < x.2)
    (h : ContDiffAt ℝ e c x ∧ ContDiffAt ℝ e s x ∨ s =ᶠ[𝓝 x] fun _ => 0) :
    ContDiffAt ℝ e (matrixEntries (collarMap c s hc)) x := by
  rcases h with ⟨hcx, hsx⟩ | h
  · refine (contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => ?_).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_halfSpace.mem_nhds hx) fun y hy => matrixEntries_collarMap hy)
    exact ((contDiffAt_collarEntries (z := (c x, s x)) (hc x) i j).restrict_scalars ℝ).comp x
      (hcx.prodMk hsx)
  · exact contDiffAt_const.congr_of_eventuallyEq (matrixEntries_collarMap_eventuallyEq_one hx h)

/-- **The density of the map is zero.** -/
theorem cubicDensity_collarMap (hx : 0 < x.2)
    (h : ContDiffAt ℝ 1 c x ∧ ContDiffAt ℝ 1 s x ∨ s =ᶠ[𝓝 x] fun _ => 0) :
    cubicDensity (collarMap c s hc) x = 0 := by
  have hd := (contDiffAt_matrixEntries_collarMap (hc := hc) hx h).differentiableAt one_ne_zero
  rcases h with ⟨hcx, hsx⟩ | h
  · refine cubicDensity_eq_zero_of_span hx hd (U := gradient c x) (W := gradient s x)
      (fun i j => fderiv ℂ (fun w : ℂ × ℂ => collarEntries w.1 w.2 i j) (c x, s x) (1, 0))
      (fun i j => fderiv ℂ (fun w : ℂ × ℂ => collarEntries w.1 w.2 i j) (c x, s x) (0, 1))
      fun i j => ?_
    rw [gradient_congr (eventually_of_mem (isOpen_halfSpace.mem_nhds hx) fun y hy =>
      congrFun (congrFun (matrixEntries_collarMap hy) i) j)]
    have hΦ := ((contDiffAt_collarEntries (e := 1) (z := (c x, s x)) (hc x) i j).differentiableAt
      one_ne_zero).hasFDerivAt
    have hcomp := ((hΦ.restrictScalars ℝ).comp x
      ((hcx.differentiableAt one_ne_zero).hasFDerivAt.prodMk
        (hsx.differentiableAt one_ne_zero).hasFDerivAt)).fderiv
    funext a
    refine (congrArg (fun L : (ℂ × ℝ) →L[ℝ] ℂ => L (coordAxis a)) hcomp).trans ?_
    set D := fderiv ℂ (fun w : ℂ × ℂ => collarEntries w.1 w.2 i j) (c x, s x)
    show D (fderiv ℝ c x (coordAxis a), fderiv ℝ s x (coordAxis a)) =
      D (1, 0) * fderiv ℝ c x (coordAxis a) + D (0, 1) * fderiv ℝ s x (coordAxis a)
    rw [show (fderiv ℝ c x (coordAxis a), fderiv ℝ s x (coordAxis a)) =
      fderiv ℝ c x (coordAxis a) • ((1, 0) : ℂ × ℂ) +
        fderiv ℝ s x (coordAxis a) • ((0, 1) : ℂ × ℂ) by simp, map_add, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, mul_comm (D (1, 0)), mul_comm (D (0, 1))]
  · refine cubicDensity_eq_zero_of_span hx hd (U := 0) (W := 0) 0 0 fun i j => ?_
    rw [gradient_congr ((matrixEntries_collarMap_eventuallyEq_one hx h).mono fun y hy =>
      congrFun (congrFun hy i) j), gradient_const]
    simp

end FiniteTypeFoundations

end
