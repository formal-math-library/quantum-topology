import Canon.Lemmas.Manifold.IntervalBundle
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Charts of the affine line `{t ∈ ℝ² | t₀ + t₁ = 1}`

Three homeomorphisms of the affine line `{t ∈ ℝ² | t₀ + t₁ = 1}` onto `ℝ^1`: the affine one
`t ↦ t₁`, and `t ↦ t₁³` and `t ↦ ∛t₁`. The changes of coordinates from the last two to the affine
one involve the cube root `Real.cubeHomeomorph.symm` of `Canon.Lemmas.Manifold.IntervalBundle`,
which is not differentiable at `0`.
-/

open scoped ContDiff
open Set Filter

noncomputable section

namespace ExtendedSimplex

/-- The coordinate `ℝ^1 ≃ ℝ` of the Euclidean line. -/
def lineCoord : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)

/-- The cube root, read on `ℝ^1`, is not smooth. -/
theorem not_contDiffOn_lineCoord_cube_symm :
    ¬ ContDiffOn ℝ ∞
      (fun s : EuclideanSpace ℝ (Fin 1) => lineCoord.symm (Real.cubeHomeomorph.symm (lineCoord s)))
      univ := by
  intro h
  have h1 : ContDiff ℝ ∞ fun x : ℝ =>
      lineCoord (lineCoord.symm (Real.cubeHomeomorph.symm (lineCoord (lineCoord.symm x)))) :=
    lineCoord.contDiff.comp ((contDiffOn_univ.1 h).comp lineCoord.symm.contDiff)
  have h2 : (fun x : ℝ =>
      lineCoord (lineCoord.symm (Real.cubeHomeomorph.symm (lineCoord (lineCoord.symm x))))) =
      Real.cubeHomeomorph.symm := by
    funext x; simp
  rw [h2] at h1
  exact Real.not_differentiableAt_cubeHomeomorph_symm
    ((h1.differentiable (by simp)).differentiableAt)

/-- The affine coordinate `t ↦ t₁` of the line `{t ∈ ℝ² | t₀ + t₁ = 1}`, with inverse
`x ↦ (1 - x, x)`. -/
def lineHomeomorph : {t : Fin (1 + 1) → ℝ // ∑ i, t i = 1} ≃ₜ ℝ where
  toFun t := t.1 1
  invFun x := ⟨![1 - x, x], by simp [Fin.sum_univ_succ]⟩
  left_inv t := by
    have h := t.2
    rw [Fin.sum_univ_succ, Fin.sum_univ_one] at h
    change t.1 0 + t.1 1 = 1 at h
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]; linarith
    · simp
  right_inv x := by simp
  continuous_toFun := (continuous_apply 1).comp continuous_subtype_val
  continuous_invFun := Continuous.subtype_mk (f := fun x : ℝ => ![1 - x, x])
    (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)
    fun x => by simp [Fin.sum_univ_succ]

/-- The affine chart `t ↦ t₁` of the line `{t ∈ ℝ² | t₀ + t₁ = 1}`. -/
def lineAffineChart :
    OpenPartialHomeomorph {t : Fin (1 + 1) → ℝ // ∑ i, t i = 1} (EuclideanSpace ℝ (Fin 1)) :=
  (lineHomeomorph.trans lineCoord.symm.toHomeomorph).toOpenPartialHomeomorph

/-- The homeomorphism `t ↦ t₁³` of the line `{t ∈ ℝ² | t₀ + t₁ = 1}` onto `ℝ^1`, with inverse
`s ↦ (1 - ∛s, ∛s)`. -/
def lineCubeChart :
    OpenPartialHomeomorph {t : Fin (1 + 1) → ℝ // ∑ i, t i = 1} (EuclideanSpace ℝ (Fin 1)) :=
  (lineHomeomorph.trans
    (Real.cubeHomeomorph.trans lineCoord.symm.toHomeomorph)).toOpenPartialHomeomorph

/-- The homeomorphism `t ↦ ∛t₁` of the line `{t ∈ ℝ² | t₀ + t₁ = 1}` onto `ℝ^1`, with inverse
`s ↦ (1 - s³, s³)`. -/
def lineCbrtChart :
    OpenPartialHomeomorph {t : Fin (1 + 1) → ℝ // ∑ i, t i = 1} (EuclideanSpace ℝ (Fin 1)) :=
  (lineHomeomorph.trans
    (Real.cubeHomeomorph.symm.trans lineCoord.symm.toHomeomorph)).toOpenPartialHomeomorph

/-- The affine chart of the line is the restriction of the linear map `x ↦ x₁` of `ℝ²`. -/
theorem contDiff_lineCoord_symm_apply_one :
    ContDiff ℝ ∞ fun x : Fin (1 + 1) → ℝ => lineCoord.symm (x 1) :=
  lineCoord.symm.contDiff.comp (contDiff_apply ℝ ℝ 1)

/-- The chart `t ↦ t₁³` of the line is the restriction of the smooth map `x ↦ x₁³` of `ℝ²`. -/
theorem contDiff_lineCoord_symm_apply_one_pow :
    ContDiff ℝ ∞ fun x : Fin (1 + 1) → ℝ => lineCoord.symm (x 1 ^ 3) :=
  lineCoord.symm.contDiff.comp ((contDiff_apply ℝ ℝ 1).pow 3)

/-- The inverse `s ↦ (1 - s, s)` of the affine chart of the line is smooth into `ℝ²`. -/
theorem contDiff_val_lineAffineChart_symm :
    ContDiff ℝ ∞ fun s : EuclideanSpace ℝ (Fin 1) => (lineAffineChart.symm s).1 := by
  have : (fun s : EuclideanSpace ℝ (Fin 1) => (lineAffineChart.symm s).1) =
      fun s => ![1 - lineCoord s, lineCoord s] := by
    funext s; simp [lineAffineChart, lineHomeomorph]
  rw [this]
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact contDiff_const.sub lineCoord.contDiff
  · exact lineCoord.contDiff

/-- The inverse `s ↦ (1 - s³, s³)` of the chart `t ↦ ∛t₁` of the line is smooth into `ℝ²`. -/
theorem contDiff_val_lineCbrtChart_symm :
    ContDiff ℝ ∞ fun s : EuclideanSpace ℝ (Fin 1) => (lineCbrtChart.symm s).1 := by
  have : (fun s : EuclideanSpace ℝ (Fin 1) => (lineCbrtChart.symm s).1) =
      fun s => ![1 - lineCoord s ^ 3, lineCoord s ^ 3] := by
    funext s; simp [lineCbrtChart, lineHomeomorph]
  rw [this]
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact contDiff_const.sub (lineCoord.contDiff.pow 3)
  · exact lineCoord.contDiff.pow 3

/-- The change of coordinates from `t ↦ t₁³` to the affine chart of the line is the cube root,
which is not smooth. -/
theorem not_contDiffOn_lineAffineChart_lineCubeChart_symm :
    ¬ ContDiffOn ℝ ∞ (fun s => lineAffineChart (lineCubeChart.symm s))
      (lineCubeChart.target ∩ lineCubeChart.symm ⁻¹' lineAffineChart.source) := fun h =>
  not_contDiffOn_lineCoord_cube_symm <| (h.mono (by simp [lineCubeChart, lineAffineChart])).congr
    fun s _ => by simp [lineCubeChart, lineAffineChart]

/-- The change of coordinates from the affine chart of the line to `t ↦ ∛t₁` is the cube root,
which is not smooth. -/
theorem not_contDiffOn_lineCbrtChart_lineAffineChart_symm :
    ¬ ContDiffOn ℝ ∞ (fun s => lineCbrtChart (lineAffineChart.symm s))
      (lineAffineChart.target ∩ lineAffineChart.symm ⁻¹' lineCbrtChart.source) := fun h =>
  not_contDiffOn_lineCoord_cube_symm <| (h.mono (by simp [lineCbrtChart, lineAffineChart])).congr
    fun s _ => by simp [lineCbrtChart, lineAffineChart]

end ExtendedSimplex
