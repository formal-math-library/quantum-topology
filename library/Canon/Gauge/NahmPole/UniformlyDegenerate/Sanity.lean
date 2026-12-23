/-
Tests for elliptic uniformly degenerate operators of first order.
-/
import Canon.Gauge.NahmPole.Linearisation.Sanity
import Canon.Gauge.NahmPole.UniformlyDegenerate
import Canon.Lemmas.Gauge.NahmPole.EdgeElliptic
import Canon.Lemmas.Gauge.NahmPole.HalfSpaceChart
import Canon.Lemmas.Gauge.NahmPole.NormalQuotient
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Quaternion
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Tests for elliptic uniformly degenerate operators

* At the Nahm pole of the half space `y L`, with `L` the linearised Kapustin-Witten operator, is
  elliptic uniformly degenerate, and `L` is not.
* In the standard chart of the half space `u ↦ y (∂₀ + i ∂₁ + j ∂₂ + k ∂_y) u + k u` on
  quaternion-valued functions is elliptic uniformly degenerate; `y² Δ`, of order two, is a composite
  of two such operators.
* An operator that is elliptic uniformly degenerate in one chart is so in the smooth charts inside
  it.  In coordinates that are only continuous none is.
* The same operator without the factor `y` (coefficients blow up), with the factor `y²` (symbol
  zero at `y = 0`), with `∂_y` alone (symbol not injective), followed by a non-surjective
  inclusion (symbol not onto), with a term that reads `u` at another point (not a differential
  operator) and with a term `y⁻¹ u` (coefficient blows up) are none.
* A factor `1 + √y` (leading coefficients not smooth at `y = 0`) and a term `|x⁰| u` (zero order
  coefficient not smooth in the interior) are not allowed.  A term `√y u` is allowed exactly if the
  zero order coefficient need only be continuous at `y = 0`.
* The coefficients of the derivatives are determined by the operator up to the boundary, and in
  the interior the operator is elliptic in the usual sense.
* An operator given by smooth square matrices is elliptic uniformly degenerate exactly when the
  matrix polynomial in `-i k` has non-zero determinant for `k ≠ 0`, up to the boundary; when it is,
  its symbol in the usual sense still vanishes at every boundary point.
* Freezing the coefficients at a boundary point gives the normal operator: it is again elliptic
  uniformly degenerate on the half space, and commutes with dilations and tangential translations.
-/

noncomputable section

namespace KapustinWitten.UniformlyDegenerateSanity

open Set Filter HalfSpace
open scoped Topology Quaternion Manifold ContDiff Matrix

/-- The quaternion with the coordinates of a covector. -/
def quat (ξ : Fin 4 → ℝ) : ℍ[ℝ] := ⟨ξ 0, ξ 1, ξ 2, ξ 3⟩

/-- The quaternions `1, i, j, k`. -/
def quatUnit (μ : Fin 4) : ℍ[ℝ] := quat (Pi.single μ 1)

/-- The first of the four units is `1`. -/
theorem quatUnit_zero : quatUnit 0 = 1 := by
  ext <;> simp [quatUnit, quat]

/-- The operator `∂₀ + i ∂₁ + j ∂₂ + k ∂_y` at a point. -/
def dirac (u : Coord → ℍ[ℝ]) (z : Coord) : ℍ[ℝ] :=
  ∑ μ, quatUnit μ * fderiv ℝ u z (Pi.single μ 1)

/-- The symbol of the operator is multiplication by the quaternion of the covector. -/
theorem sum_smul_quatUnit_mul (ξ : Fin 4 → ℝ) (p : ℍ[ℝ]) :
    ∑ μ, ξ μ • (quatUnit μ * p) = quat ξ * p := by
  have h : quat ξ = ∑ μ, ξ μ • quatUnit μ := by
    ext <;> simp [Fin.sum_univ_four] <;> simp [quatUnit, quat]
  rw [h, Finset.sum_mul]
  simp

/-- The quaternion of a non-zero covector is not zero. -/
theorem quat_ne_zero {ξ : Fin 4 → ℝ} (hξ : ξ ≠ 0) : quat ξ ≠ 0 := fun h => hξ (funext fun μ => by
  fin_cases μ
  exacts [congrArg QuaternionAlgebra.re h, congrArg QuaternionAlgebra.imI h,
    congrArg QuaternionAlgebra.imJ h, congrArg QuaternionAlgebra.imK h])

/-- Multiplication by a non-zero covector is bijective. -/
theorem bijective_symbol {ξ : Fin 4 → ℝ} (hξ : ξ ≠ 0) :
    Function.Bijective fun p => ∑ μ, ξ μ • (quatUnit μ * p) := by
  simp only [sum_smul_quatUnit_mul]
  exact mulLeft_bijective₀ _ (quat_ne_zero hξ)

/-- The operator `y (∂₀ + i ∂₁ + j ∂₂ + k ∂_y) + k` is elliptic uniformly degenerate in the chart
of the half space, with smooth coefficients. -/
theorem isElliptic_dirac {n : ℕ∞ω} :
    IsEllipticUniformlyDegenerateOn chart
      (fun (u : Coord → ℍ[ℝ]) z => z 3 • dirac u z + quatUnit 3 * u z) n := by
  refine ⟨chart_mem_maximalAtlas, fun μ _ => ContinuousLinearMap.mul ℝ ℍ[ℝ] (quatUnit μ),
    fun _ => ContinuousLinearMap.mul ℝ ℍ[ℝ] (quatUnit 3), fun _ => contDiffOn_const,
    contDiffOn_const, contDiffOn_const, fun u z _ _ _ => ?_, fun z _ ξ hξ => ?_⟩
  · simp [dirac, Finset.smul_sum]
  · simpa using bijective_symbol hξ

/-- The operator `y (∂₀ - i ∂₁ - j ∂₂ - k ∂_y) + k` is elliptic uniformly degenerate, too. -/
theorem isElliptic_conjugate :
    IsEllipticUniformlyDegenerateOn chart (fun (u : Coord → ℍ[ℝ]) z =>
      z 3 • ∑ μ, star (quatUnit μ) * fderiv ℝ u z (Pi.single μ 1) + quatUnit 3 * u z) := by
  refine ⟨chart_mem_maximalAtlas, fun μ _ => ContinuousLinearMap.mul ℝ ℍ[ℝ] (star (quatUnit μ)),
    fun _ => ContinuousLinearMap.mul ℝ ℍ[ℝ] (quatUnit 3), fun _ => contDiffOn_const,
    contDiffOn_const, contDiffOn_const, fun u z _ _ _ => ?_, fun z _ ξ hξ => ?_⟩
  · simp [Finset.smul_sum]
  · have h : star (quat ξ) = ∑ μ, ξ μ • star (quatUnit μ) := by
      ext <;> simp [Fin.sum_univ_four] <;> simp [quatUnit, quat]
    have h1 : (fun p => ∑ μ, ξ μ • ContinuousLinearMap.mul ℝ ℍ[ℝ] (star (quatUnit μ)) p) =
        fun p => star (quat ξ) * p := by
      funext p
      simp [h, Finset.sum_mul]
    rw [h1]
    exact mulLeft_bijective₀ _ (star_ne_zero.2 (quat_ne_zero hξ))

/-- The Dirac operator followed by its conjugate, on the second derivatives at a point. -/
theorem sum_star_mul_quatUnit_mul {h : Fin 4 → Fin 4 → ℍ[ℝ]} (hs : ∀ μ ν, h μ ν = h ν μ) :
    ∑ μ, star (quatUnit μ) * ∑ ν, quatUnit ν * h μ ν = ∑ μ, h μ μ := by
  have h0 : ∀ μ, (quatUnit μ).re = (Pi.single μ 1 : Fin 4 → ℝ) 0 := fun _ => rfl
  have h1 : ∀ μ, (quatUnit μ).imI = (Pi.single μ 1 : Fin 4 → ℝ) 1 := fun _ => rfl
  have h2 : ∀ μ, (quatUnit μ).imJ = (Pi.single μ 1 : Fin 4 → ℝ) 2 := fun _ => rfl
  have h3 : ∀ μ, (quatUnit μ).imK = (Pi.single μ 1 : Fin 4 → ℝ) 3 := fun _ => rfl
  simp only [Fin.sum_univ_four, hs 1 0, hs 2 0, hs 3 0, hs 2 1, hs 3 1, hs 3 2]
  ext <;> simp [h0, h1, h2, h3] <;> ring

/-- **The Laplacian.**  The operator `y² Δ`, of order two, is a composite of two such operators,
`(y D* + k) (y D)`. -/
theorem exists_comp_eq_laplacian : ∃ L₁ L₂ : (Coord → ℍ[ℝ]) → Coord → ℍ[ℝ],
    IsEllipticUniformlyDegenerateOn chart L₁ ∧ IsEllipticUniformlyDegenerateOn chart L₂ ∧
      ∀ (u : Coord → ℍ[ℝ]) (z : Coord), ContDiffAt ℝ 2 u z → L₂ (L₁ u) z =
        z 3 ^ 2 • ∑ μ, fderiv ℝ (fun w => fderiv ℝ u w (Pi.single μ 1)) z (Pi.single μ 1) := by
  refine ⟨fun u z => z 3 • dirac u z, _, ⟨chart_mem_maximalAtlas,
    fun μ _ => ContinuousLinearMap.mul ℝ ℍ[ℝ] (quatUnit μ), 0, fun _ => contDiffOn_const,
    contDiffOn_const, contDiffOn_const, fun u z _ _ _ => ?_, fun z _ ξ hξ => ?_⟩,
    isElliptic_conjugate, fun u z hu => ?_⟩
  · simp [dirac, Finset.smul_sum]
  · simpa using bijective_symbol hξ
  · have hd : DifferentiableAt ℝ (fderiv ℝ u) z :=
      (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hH : ∀ ν, HasFDerivAt (fun w => fderiv ℝ u w (Pi.single ν 1))
        ((ContinuousLinearMap.apply ℝ ℍ[ℝ] (Pi.single ν 1 : Coord)).comp (fderiv ℝ (fderiv ℝ u) z))
        z := fun ν => (ContinuousLinearMap.apply ℝ ℍ[ℝ] (Pi.single ν 1 : Coord)).hasFDerivAt.comp z
      hd.hasFDerivAt
    have hs := hu.isSymmSndFDerivAt (by simp)
    have hD : HasFDerivAt (dirac u) (∑ ν, (ContinuousLinearMap.mul ℝ ℍ[ℝ] (quatUnit ν)).comp
        ((ContinuousLinearMap.apply ℝ ℍ[ℝ] (Pi.single ν 1 : Coord)).comp
          (fderiv ℝ (fderiv ℝ u) z))) z :=
      HasFDerivAt.fun_sum fun ν _ =>
        (ContinuousLinearMap.mul ℝ ℍ[ℝ] (quatUnit ν)).hasFDerivAt.comp z (hH ν)
    set h : Fin 4 → Fin 4 → ℍ[ℝ] :=
      fun μ ν => fderiv ℝ (fderiv ℝ u) z (Pi.single μ 1) (Pi.single ν 1) with hh
    have hf : ∀ μ, fderiv ℝ (fun w => w 3 • dirac u w) z (Pi.single μ 1) =
        z 3 • ∑ ν, quatUnit ν * h μ ν + (Pi.single μ 1 : Coord) 3 • dirac u z := fun μ => by
      rw [((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 3 z).fun_smul hD).fderiv]
      simp [hh]
    have h3 : star (quatUnit 3) = -quatUnit 3 := by
      ext
      all_goals simp
      all_goals simp [quatUnit, quat]
    simp only [hf, fun ν => (hH ν).fderiv]
    calc _ = z 3 ^ 2 • ∑ μ, star (quatUnit μ) * ∑ ν, quatUnit ν * h μ ν := by
            simp only [mul_add, mul_smul_comm, Finset.sum_add_distrib, ← Finset.smul_sum]
            rw [Finset.sum_eq_single (a := (3 : Fin 4)) (f := fun μ => (Pi.single μ 1 : Coord) 3 •
              (star (quatUnit μ) * dirac u z)) (fun μ _ hμ => by simp [hμ.symm]) (by simp), h3]
            simp [smul_smul, sq]
      _ = _ := by
        rw [sum_star_mul_quatUnit_mul fun μ ν => hs _ _]
        rfl

/-- A function continuous on the closed half space with known values at the positive points of
the normal axis has its value at the origin as their limit. -/
theorem tendsto_normal_axis {α : Type*} [TopologicalSpace α] {f : Coord → α}
    (hf : ContinuousOn f (domain chart)) :
    Tendsto (fun s : ℝ => f (Pi.single 3 s)) (𝓝[>] 0) (𝓝 (f 0)) := by
  refine (hf 0 (by simp [domain_chart])).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · refine tendsto_pi_nhds.2 fun μ => ?_
    by_cases hμ : μ = 3
    · subst hμ
      simp only [Pi.single_eq_same, Pi.zero_apply]
      exact tendsto_id.mono_left nhdsWithin_le_nhds
    · simp [hμ]
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    simpa [domain_chart] using hs.le

/-- The linear function `v ↦ v⁰` has the partial derivatives `(1, 0, 0, 0)`. -/
theorem fderiv_first (z : Coord) (μ : Fin 4) :
    fderiv ℝ (fun v : Coord => v 0 • (1 : ℍ[ℝ])) z (Pi.single μ 1) =
      if μ = 0 then 1 else 0 := by
  have h := (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 0 z).smul_const (1 : ℍ[ℝ])
  rw [h.fderiv]
  simp [Pi.single_apply, eq_comm]

/-- It is differentiable. -/
theorem differentiableAt_first (z : Coord) :
    DifferentiableAt ℝ (fun v : Coord => v 0 • (1 : ℍ[ℝ])) z :=
  ((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 0 z).smul_const
    (1 : ℍ[ℝ])).differentiableAt

/-- Without the factor `y` the operator is not uniformly degenerate. -/
theorem not_isElliptic_dirac_unweighted :
    ¬ IsEllipticUniformlyDegenerateOn chart (fun (u : Coord → ℍ[ℝ]) z => dirac u z) := by
  rintro ⟨-, a, b, ha, -, -, heq, -⟩
  have h : ∀ s : ℝ, 0 < s → s • a 0 (Pi.single 3 s) 1 = 1 := fun s hs => by
    have := heq _ (Pi.single 3 s) (by simp [domain_chart, hs.le]) (by simp [hs])
      (differentiableAt_first _)
    simpa [dirac, fderiv_first, quatUnit_zero, Fin.sum_univ_four] using this.symm
  have h1 := tendsto_normal_axis
    ((ha 0).continuousOn.clm_apply (continuousOn_const (c := (1 : ℍ[ℝ]))))
  have h2 : Tendsto (fun s : ℝ => s • a 0 (Pi.single 3 s) 1) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds).smul h1
  have h3 : Tendsto (fun s : ℝ => s • a 0 (Pi.single 3 s) 1) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (h s hs).symm
  exact zero_ne_one (tendsto_nhds_unique h2 h3)

/-- With the factor `y²` the symbol vanishes on the boundary, so the operator is not elliptic
uniformly degenerate, although it is elliptic in the interior. -/
theorem not_isElliptic_dirac_squared :
    ¬ IsEllipticUniformlyDegenerateOn chart
      (fun (u : Coord → ℍ[ℝ]) z => z 3 • z 3 • dirac u z) := by
  rintro ⟨-, a, b, ha, -, -, heq, hbij⟩
  have h : ∀ s : ℝ, 0 < s → a 0 (Pi.single 3 s) 1 = s • (1 : ℍ[ℝ]) := fun s hs => by
    have := heq _ (Pi.single 3 s) (by simp [domain_chart, hs.le]) (by simp [hs])
      (differentiableAt_first _)
    refine smul_right_injective _ hs.ne' ?_
    simpa [dirac, fderiv_first, quatUnit_zero, Fin.sum_univ_four] using this.symm
  have h1 := tendsto_normal_axis
    ((ha 0).continuousOn.clm_apply (continuousOn_const (c := (1 : ℍ[ℝ]))))
  have h2 : Tendsto (fun s : ℝ => a 0 (Pi.single 3 s) 1) (𝓝[>] 0) (𝓝 0) := by
    refine Tendsto.congr' ?_ (show Tendsto (fun s : ℝ => s • (1 : ℍ[ℝ])) (𝓝[>] 0) (𝓝 0) by
      simpa using
        ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).smul_const (1 : ℍ[ℝ]))
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (h s hs).symm
  have h0 : a 0 (0 : Coord) 1 = 0 := tendsto_nhds_unique h1 h2
  refine one_ne_zero ((hbij 0 (by simp [domain_chart]) (Pi.single 0 1) (by simp)).injective
    (a₁ := (1 : ℍ[ℝ])) (a₂ := 0) ?_)
  simp [h0]

/-- The operator `y ∂_y` alone is not elliptic. -/
theorem not_isElliptic_normal_only :
    ¬ IsEllipticUniformlyDegenerateOn chart
      (fun (u : Coord → ℍ[ℝ]) z => z 3 • fderiv ℝ u z (Pi.single 3 1)) := by
  rintro ⟨-, a, b, -, -, -, heq, hbij⟩
  set z : Coord := Pi.single 3 1 with hz
  have h := heq _ z (by simp [hz, domain_chart]) (by simp [hz]) (differentiableAt_first _)
  refine one_ne_zero ((hbij z (by simp [hz, domain_chart]) (Pi.single 0 1) (by simp)).injective
    (a₁ := (1 : ℍ[ℝ])) (a₂ := 0) ?_)
  simpa [hz, fderiv_first, Fin.sum_univ_four] using h.symm

/-- Followed by the inclusion in a larger space the symbol is injective but not onto, so the
operator is not elliptic. -/
theorem not_isElliptic_overdetermined :
    ¬ IsEllipticUniformlyDegenerateOn chart
      (fun (u : Coord → ℍ[ℝ]) z => z 3 • (dirac u z, (0 : ℝ))) := by
  rintro ⟨-, a, b, -, -, -, heq, hbij⟩
  set z : Coord := Pi.single 3 1 with hz
  obtain ⟨p, hp⟩ := (hbij z (by simp [hz, domain_chart]) (Pi.single 0 1) (by simp)).surjective
    ((0, 1) : ℍ[ℝ] × ℝ)
  obtain ⟨u, hu, hu0, hu1⟩ := exists_function_jet z (0 : ℍ[ℝ]) (Pi.single 0 p)
  have h := heq u z (by simp [hz, domain_chart]) (by simp [hz]) hu
  simp [hz] at hu0 hu1
  simp [hz, dirac, hu0, hu1, Fin.sum_univ_four] at hp h
  rw [hp] at h
  simpa using congrArg Prod.snd h

/-- An operator that also reads `u` at a neighbouring point is no differential operator, although
on affine functions it looks like one. -/
theorem not_isElliptic_difference :
    ¬ IsEllipticUniformlyDegenerateOn chart (fun (u : Coord → ℍ[ℝ]) z =>
      z 3 • dirac u z + (u (z + z 3 • Pi.single 0 1) - u z)) := by
  rintro ⟨-, a, b, -, -, -, heq, -⟩
  set z : Coord := Pi.single 3 1 with hz
  have hd : HasFDerivAt (fun v : Coord => (v 0 * v 0) • (1 : ℍ[ℝ])) (0 : Coord →L[ℝ] ℍ[ℝ]) z := by
    have h := (((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 0 z).mul
      (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 0 z)).smul_const (1 : ℍ[ℝ]))
    simpa [hz] using h
  have h := heq _ z (by simp [hz, domain_chart]) (by simp [hz]) hd.differentiableAt
  simp [dirac, hd.fderiv] at h
  simp [hz] at h

/-- A zero order term `y⁻¹ u`, which `L` has and `y L` must not, is not allowed. -/
theorem not_isElliptic_singular_term :
    ¬ IsEllipticUniformlyDegenerateOn chart
      (fun (u : Coord → ℍ[ℝ]) z => z 3 • dirac u z + (z 3)⁻¹ • u z) := by
  rintro ⟨-, a, b, -, hb, -, heq, -⟩
  have h : ∀ s : ℝ, 0 < s → s • b (Pi.single 3 s) 1 = 1 := fun s hs => by
    have := heq (fun _ => (1 : ℍ[ℝ])) (Pi.single 3 s) (by simp [domain_chart, hs.le]) (by simp [hs])
      (differentiableAt_const _)
    simp [dirac] at this
    rw [← this, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  have h1 := tendsto_normal_axis
    (hb.continuousOn.clm_apply (continuousOn_const (c := (1 : ℍ[ℝ]))))
  have h2 : Tendsto (fun s : ℝ => s • b (Pi.single 3 s) 1) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds).smul h1
  have h3 : Tendsto (fun s : ℝ => s • b (Pi.single 3 s) 1) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (h s hs).symm
  exact zero_ne_one (tendsto_nhds_unique h2 h3)

/-- A function that is `1 + √t` for `t > 0` has no derivative at `t = 0`. -/
theorem not_differentiableWithinAt_sqrt {g : ℝ → ℝ} (h : ∀ t ∈ Ioc (0 : ℝ) 1, g t = 1 + √t) :
    ¬ DifferentiableWithinAt ℝ g (Icc 0 1) 0 := by
  intro hg
  have h0 : g 0 = 1 + √0 := by
    refine tendsto_nhds_unique ((hg.continuousWithinAt.mono Ioc_subset_Icc_self).tendsto.mono_left
      (nhdsWithin_Ioc_eq_nhdsGT zero_lt_one).ge) (Tendsto.congr' ?_
        (((continuous_const.add Real.continuous_sqrt).tendsto (0 : ℝ)).mono_left
          nhdsWithin_le_nhds))
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    exact (h t ht).symm
  have hs : DifferentiableWithinAt ℝ Real.sqrt (Icc 0 1) 0 := by
    refine (hg.sub_const 1).congr (fun t ht => ?_) (by simp [h0])
    rcases ht.1.eq_or_lt with rfl | ht0
    · simp [h0]
    · simp [h t ⟨ht0, ht.2⟩]
  have h1 := hs.hasDerivWithinAt.mul hs.hasDerivWithinAt
  have h2 : HasDerivWithinAt (fun t : ℝ => √t * √t) 1 (Icc 0 1) 0 :=
    (hasDerivWithinAt_id _ _).congr (fun t ht => Real.mul_self_sqrt ht.1)
      (Real.mul_self_sqrt le_rfl)
  simpa using (uniqueDiffOn_Icc zero_lt_one (0 : ℝ) ⟨le_rfl, zero_le_one⟩).eq_deriv _ h1 h2

/-- The real part of a quaternion. -/
def rePart : ℍ[ℝ] →L[ℝ] ℝ :=
  ⟨show ℍ[ℝ] →ₗ[ℝ] ℝ from QuaternionAlgebra.reₗ _ _ _, Quaternion.continuous_re⟩

/-- Its value. -/
theorem rePart_apply (q : ℍ[ℝ]) : rePart q = q.re := rfl

/-- The coefficients of the derivatives must be smooth up to the boundary: a factor `1 + √y` is not
allowed. -/
theorem not_isElliptic_sqrt_leading :
    ¬ IsEllipticUniformlyDegenerateOn chart
      (fun (u : Coord → ℍ[ℝ]) z => z 3 • (1 + √(z 3)) • dirac u z) := by
  rintro ⟨-, a, b, ha, -, -, heq, -⟩
  have h : DifferentiableWithinAt ℝ (a 0) (domain chart) (Pi.single 3 (0 : ℝ)) :=
    (ha 0).differentiableOn (by simp) _ (by simp [domain_chart])
  have hd := (h.comp (0 : ℝ) (ContinuousLinearMap.single ℝ (fun _ : Fin 4 => ℝ)
    3).differentiableAt.differentiableWithinAt fun s (hs : s ∈ Icc (0 : ℝ) 1) => by
      simpa [domain_chart] using hs.1).clm_apply (differentiableWithinAt_const (1 : ℍ[ℝ]))
  refine not_differentiableWithinAt_sqrt (fun s hs => ?_)
    (rePart.differentiableAt.comp_differentiableWithinAt _ hd)
  have e := heq _ (Pi.single 3 s) (by simp [domain_chart, hs.1.le]) (by simp [hs.1])
    (differentiableAt_first _)
  have e' : (1 + √s) • (1 : ℍ[ℝ]) = a 0 (Pi.single 3 s) 1 := by
    refine smul_right_injective _ hs.1.ne' ?_
    simpa [dirac, fderiv_first, quatUnit_zero, Fin.sum_univ_four] using e
  simp [← e', rePart_apply]

/-- A term `√y u` is allowed if the zero order coefficient need only be continuous at the boundary,
and not if it must be differentiable there. -/
theorem isElliptic_sqrt_term_iff {n : ℕ∞ω} :
    IsEllipticUniformlyDegenerateOn chart
      (fun (u : Coord → ℍ[ℝ]) z => z 3 • dirac u z + √(z 3) • u z) n ↔ n = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨-, a, b, -, hb, -, heq, -⟩
    by_contra hn
    have h : DifferentiableWithinAt ℝ b (domain chart) (Pi.single 3 (0 : ℝ)) :=
      hb.differentiableOn hn _ (by simp [domain_chart])
    have hd := (h.comp (0 : ℝ) (ContinuousLinearMap.single ℝ (fun _ : Fin 4 => ℝ)
      3).differentiableAt.differentiableWithinAt fun s (hs : s ∈ Icc (0 : ℝ) 1) => by
        simpa [domain_chart] using hs.1).clm_apply (differentiableWithinAt_const (1 : ℍ[ℝ]))
    refine not_differentiableWithinAt_sqrt (fun s hs => ?_)
      ((rePart.differentiableAt.comp_differentiableWithinAt _ hd).const_add 1)
    have e := heq (fun _ => 1) (Pi.single 3 s) (by simp [domain_chart, hs.1.le]) (by simp [hs.1])
      (differentiableAt_const _)
    simp [dirac] at e
    simp [← e, rePart_apply]
  · rintro rfl
    refine ⟨chart_mem_maximalAtlas, fun μ _ => ContinuousLinearMap.mul ℝ ℍ[ℝ] (quatUnit μ),
      fun z => √(z 3) • ContinuousLinearMap.id ℝ ℍ[ℝ], fun _ => contDiffOn_const,
      contDiffOn_zero.2 ((continuous_apply 3).sqrt.smul continuous_const).continuousOn,
      fun z hz => ((contDiff_apply ℝ ℝ 3).contDiffAt.sqrt (ne_of_gt hz.2)).contDiffWithinAt.smul
        contDiffWithinAt_const, fun u z _ _ _ => ?_, fun z _ ξ hξ => ?_⟩
    · simp [dirac, Finset.smul_sum]
    · simpa using bijective_symbol hξ

/-- If no order is named, continuity at the boundary is enough: a term `√y u` is allowed. -/
theorem isElliptic_sqrt_term :
    IsEllipticUniformlyDegenerateOn chart
      (fun (u : Coord → ℍ[ℝ]) z => z 3 • dirac u z + √(z 3) • u z) :=
  isElliptic_sqrt_term_iff.2 rfl

/-- In the interior it must be smooth: a term `|x⁰| u` is not allowed. -/
theorem not_isElliptic_abs_term :
    ¬ IsEllipticUniformlyDegenerateOn chart
      (fun (u : Coord → ℍ[ℝ]) z => z 3 • dirac u z + |z 0| • u z) := by
  rintro ⟨-, a, b, -, -, hb, heq, -⟩
  have hd : DifferentiableAt ℝ (fun s : ℝ => b (Pi.single 0 s + Pi.single 3 1) 1) 0 := by
    have h : DifferentiableWithinAt ℝ b (domain chart ∩ {z | 0 < z 3})
        (Pi.single 0 (0 : ℝ) + Pi.single 3 1) :=
      hb.differentiableOn (by simp) _ (by simp [domain_chart])
    exact differentiableWithinAt_univ.1 ((h.comp (0 : ℝ) ((ContinuousLinearMap.single ℝ
      (fun _ : Fin 4 => ℝ) 0).differentiableAt.add_const _).differentiableWithinAt
        fun s _ => by simp [domain_chart]).clm_apply (differentiableWithinAt_const _))
  have hre : ∀ s : ℝ, |s| = rePart (b (Pi.single 0 s + Pi.single 3 1) 1) := fun s => by
    have h := heq (fun _ => (1 : ℍ[ℝ])) (Pi.single 0 s + Pi.single 3 1) (by simp [domain_chart])
      (by simp) (differentiableAt_const _)
    simp [dirac] at h
    simp [← h, rePart_apply]
  exact not_differentiableAt_abs_zero ((rePart.differentiableAt.comp _ hd).congr_of_eventuallyEq
    (Eventually.of_forall hre))

/-- The half space in the coordinates `(3 x⁰ + |x⁰|) / 2`, `x¹`, `x²`, `y`, which are continuous but
not smooth at `x⁰ = 0`. -/
def kinkedChart : OpenPartialHomeomorph Half (EuclideanHalfSpace 4) :=
  Homeomorph.toOpenPartialHomeomorph
    { toFun := fun q => ⟨reorder (Function.update (reorder.symm q.1) 0
        ((3 * reorder.symm q.1 0 + |reorder.symm q.1 0|) / 2)), by
          rw [reorder_apply_zero, Function.update_of_ne (by decide),
            ← reorder_apply_zero (reorder.symm q.1), reorder.apply_symm_apply]
          exact q.2⟩
      invFun := fun q => ⟨reorder (Function.update (reorder.symm q.1) 0
        ((3 * reorder.symm q.1 0 - |reorder.symm q.1 0|) / 4)), by
          rw [reorder_apply_zero, Function.update_of_ne (by decide),
            ← reorder_apply_zero (reorder.symm q.1), reorder.apply_symm_apply]
          exact q.2⟩
      left_inv := fun q => Subtype.ext <| by
        simp only [reorder.symm_apply_apply, Function.update_self, Function.update_idem]
        rw [show ∀ t : ℝ, (3 * ((3 * t + |t|) / 2) - |(3 * t + |t|) / 2|) / 4 = t from fun t => by
          rcases le_total 0 t with h | h
          · rw [abs_of_nonneg h, abs_of_nonneg (by linarith)]; ring
          · rw [abs_of_nonpos h, abs_of_nonpos (by linarith)]; ring]
        simp
      right_inv := fun q => Subtype.ext <| by
        simp only [reorder.symm_apply_apply, Function.update_self, Function.update_idem]
        rw [show ∀ t : ℝ, (3 * ((3 * t - |t|) / 4) + |(3 * t - |t|) / 4|) / 2 = t from fun t => by
          rcases le_total 0 t with h | h
          · rw [abs_of_nonneg h, abs_of_nonneg (by linarith)]; ring
          · rw [abs_of_nonpos h, abs_of_nonpos (by linarith)]; ring]
        simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

/-- It is no chart of the smooth structure. -/
theorem kinkedChart_notMem : kinkedChart ∉ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Half := fun h => by
  have hm : ∀ t : ℝ, (Pi.single 0 t : Coord) ∈ domain chart ∩ param chart ⁻¹' kinkedChart.source :=
    fun t => ⟨mem_domain_chart.2 (by simp), trivial⟩
  have hc : ∀ t : ℝ, coords kinkedChart (param chart (Pi.single 0 t)) 0 = (3 * t + |t|) / 2 :=
    fun t => by
      have e := coords_param (hm t).1
      change reorder.symm
        (reorder (Function.update (coords chart (param chart (Pi.single 0 t))) 0 _)) 0 = _
      rw [reorder.symm_apply_apply, Function.update_self]
      change (3 * coords chart (param chart (Pi.single 0 t)) 0 +
        |coords chart (param chart (Pi.single 0 t)) 0|) / 2 = _
      rw [e, Pi.single_eq_same]
  have hs : DifferentiableAt ℝ (fun t : ℝ => (Pi.single 0 t : Coord)) 0 :=
    (ContinuousLinearMap.single ℝ (fun _ : Fin 4 => ℝ) 0).differentiableAt
  have hd : DifferentiableAt ℝ (fun t => coords kinkedChart (param chart (Pi.single 0 t)) 0) 0 :=
    differentiableWithinAt_univ.1 (((contDiffOn_pi.1 (contDiffOn_coords_param
      chart_mem_maximalAtlas h) 0).differentiableOn (by simp) _ (hm 0)).comp 0
        hs.differentiableWithinAt fun t _ => hm t)
  refine not_differentiableAt_abs_zero ((((hd.const_mul 2).sub
    (differentiableAt_id.const_mul 3))).congr_of_eventuallyEq (.of_forall fun t => ?_))
  simp only [Pi.sub_apply, hc, id_eq]
  ring

/-- The chart must be smooth: in the coordinates with `(3 x⁰ + |x⁰|) / 2` in the place of `x⁰` the
operator `y D + k` is none, although it has the same form there. -/
theorem not_isElliptic_kinkedChart :
    ¬ IsEllipticUniformlyDegenerateOn kinkedChart
      (fun (u : Coord → ℍ[ℝ]) z => z 3 • dirac u z + quatUnit 3 * u z) :=
  fun h => kinkedChart_notMem h.1

section General

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
  {L : (Coord → V) → Coord → F}

omit [ChartedSpace (EuclideanHalfSpace 4) W] in
/-- The coefficients of the derivatives are determined by the operator on the interior and at
the boundary points that it accumulates to. -/
theorem coefficient_unique {a a' : Fin 4 → Coord → V →L[ℝ] F} {b b' : Coord → V →L[ℝ] F}
    (ha : ∀ μ, ContinuousOn (a μ) (domain φ)) (ha' : ∀ μ, ContinuousOn (a' μ) (domain φ))
    (h : ∀ u : Coord → V, ∀ z ∈ domain φ, 0 < z 3 → DifferentiableAt ℝ u z →
      L u z = ∑ μ, a μ z (z 3 • fderiv ℝ u z (Pi.single μ 1)) + b z (u z))
    (h' : ∀ u : Coord → V, ∀ z ∈ domain φ, 0 < z 3 → DifferentiableAt ℝ u z →
      L u z = ∑ μ, a' μ z (z 3 • fderiv ℝ u z (Pi.single μ 1)) + b' z (u z))
    {z : Coord} (hz : z ∈ domain φ) (hcl : z ∈ closure (domain φ ∩ {x | 0 < x 3})) (μ : Fin 4)
    (v : V) : a μ z v = a' μ z v := by
  have hint : EqOn (fun x => a μ x v) (fun x => a' μ x v) (domain φ ∩ {x | 0 < x 3}) :=
    fun x hx => by
      obtain ⟨u, hu, hu0, hu1⟩ := exists_function_jet x (0 : V) (Pi.single μ v)
      have e := (h u x hx.1 hx.2 hu).symm.trans (h' u x hx.1 hx.2 hu)
      simp only [hu0, hu1, map_zero, add_zero] at e
      rw [Finset.sum_eq_single μ (fun ν _ hν => by simp [hν]) (by simp),
        Finset.sum_eq_single μ (fun ν _ hν => by simp [hν]) (by simp)] at e
      exact smul_right_injective F (ne_of_gt hx.2) (by simpa using e)
  exact hint.of_subset_closure (t := domain φ ∩ closure (domain φ ∩ {x | 0 < x 3}))
    (((ha μ).clm_apply continuousOn_const).mono inter_subset_left)
    (((ha' μ).clm_apply continuousOn_const).mono inter_subset_left)
    (fun x hx => ⟨hx.1, subset_closure hx⟩) inter_subset_right ⟨hz, hcl⟩

/-- At an interior point the operator is elliptic in the usual sense. -/
theorem eq_zero_of_symbol_eq_zero [IsManifold (𝓡∂ 4) ∞ W]
    (h : IsEllipticUniformlyDegenerateOn φ L) {z : Coord} (hz : z ∈ domain φ) (hy : 0 < z 3)
    {ξ : Fin 4 → ℝ} (hξ : ξ ≠ 0) {p : V} {u : Coord → V} (hu : DifferentiableAt ℝ u z)
    (hu0 : u z = 0) (hu1 : ∀ μ, fderiv ℝ u z (Pi.single μ 1) = ξ μ • p)
    (h0 : L u z = L 0 z) : p = 0 := by
  obtain ⟨-, a, b, -, -, -, heq, hbij⟩ := h
  rw [heq u z hz hy hu, heq 0 z hz hy (differentiableAt_const 0)] at h0
  refine (hbij z hz ξ hξ).injective (smul_right_injective F hy.ne' ?_)
  simpa [hu0, hu1, Finset.smul_sum, smul_comm (z 3)] using h0

end General

section Matrix

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} {N : Type*} [Fintype N] [DecidableEq N]

omit [ChartedSpace (EuclideanHalfSpace 4) W] in
/-- Every coordinate point of a chart is a limit of interior ones. -/
theorem mem_closure_interior {z : Coord} (hz : z ∈ domain φ) :
    z ∈ closure (domain φ ∩ {x | 0 < x 3}) := by
  obtain ⟨U, hU, hUe⟩ := exists_isOpen_domain_eq φ
  rw [hUe] at hz
  have hs : Tendsto (fun s : ℝ => z + Pi.single 3 s) (𝓝[>] 0) (𝓝 z) := by
    have h : Continuous fun s : ℝ => z + (Pi.single 3 s : Coord) :=
      continuous_const.add (ContinuousLinearMap.single ℝ (fun _ : Fin 4 => ℝ) 3).continuous
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hs ?_
  filter_upwards [hs (hU.mem_nhds hz.1), self_mem_nhdsWithin] with s hsU (hpos : 0 < s)
  have hy : 0 < (z + Pi.single 3 s : Coord) 3 := by
    simpa using add_pos_of_nonneg_of_pos (show 0 ≤ z 3 from hz.2) hpos
  exact ⟨hUe ▸ ⟨hsU, hy.le⟩, hy⟩

/-- The operator `∑ A_μ(z) (y ∂_μ u) + B(z) u` of square matrices. -/
def matrixOperator (A : Fin 4 → Coord → Matrix N N ℝ) (B : Coord → Matrix N N ℝ)
    (u : Coord → N → ℝ) (z : Coord) : N → ℝ :=
  ∑ μ, A μ z *ᵥ (z 3 • fderiv ℝ u z (Pi.single μ 1)) + B z *ᵥ u z

omit [ChartedSpace (EuclideanHalfSpace 4) W] [DecidableEq N] in
/-- A smooth family of matrices gives a smooth family of operators. -/
theorem contDiffOn_toLin {s : Set Coord} {M : Coord → Matrix N N ℝ}
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun z => M z i j) s) :
    ContDiffOn ℝ ∞ (fun z => (Matrix.mulVecLin (M z)).toContinuousLinearMap) s := by
  refine contDiffOn_clm_apply.2 fun v => contDiffOn_pi.2 fun i => ?_
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec,
    dotProduct]
  exact ContDiffOn.sum fun j _ => (hM i j).mul contDiffOn_const

/-- **The source's operators.**  For smooth square matrices the notion, with all coefficients
smooth, is that of the nonvanishing of the determinant of `∑ A_μ (-i k_μ)` for all `k ≠ 0`, on the
boundary too. -/
theorem isElliptic_matrixOperator_iff (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    {A : Fin 4 → Coord → Matrix N N ℝ} {B : Coord → Matrix N N ℝ}
    (hA : ∀ μ i j, ContDiffOn ℝ ∞ (fun z => A μ z i j) (domain φ))
    (hB : ∀ i j, ContDiffOn ℝ ∞ (fun z => B z i j) (domain φ)) :
    IsEllipticUniformlyDegenerateOn φ (matrixOperator A B) ∞ ↔
      ∀ z ∈ domain φ, ∀ k : Fin 4 → ℝ, k ≠ 0 →
        (∑ μ, (-Complex.I * k μ) • (A μ z).map Complex.ofReal).det ≠ 0 := by
  set a : Fin 4 → Coord → (N → ℝ) →L[ℝ] (N → ℝ) :=
    fun μ z => (Matrix.mulVecLin (A μ z)).toContinuousLinearMap with ha
  set b : Coord → (N → ℝ) →L[ℝ] (N → ℝ) :=
    fun z => (Matrix.mulVecLin (B z)).toContinuousLinearMap with hb
  have hac : ∀ μ, ContDiffOn ℝ ∞ (a μ) (domain φ) := fun μ => contDiffOn_toLin (hA μ)
  have hbc : ContDiffOn ℝ ∞ b (domain φ) := contDiffOn_toLin hB
  have heq : ∀ u : Coord → N → ℝ, ∀ z ∈ domain φ, 0 < z 3 → DifferentiableAt ℝ u z →
      matrixOperator A B u z =
        ∑ μ, a μ z (z 3 • fderiv ℝ u z (Pi.single μ 1)) + b z (u z) :=
    fun u z _ _ _ => by simp [matrixOperator, ha, hb, Matrix.mulVec_smul]
  have hdet : ∀ (z : Coord) (k : Fin 4 → ℝ),
      Function.Bijective (fun p => ∑ μ, k μ • a μ z p) ↔
        (∑ μ, (-Complex.I * k μ) • (A μ z).map Complex.ofReal).det ≠ 0 := fun z k => by
    have h1 : (fun p => ∑ μ, k μ • a μ z p) = (∑ μ, k μ • A μ z).mulVec := funext fun p => by
      simp [ha, Matrix.sum_mulVec, Matrix.smul_mulVec]
    have h2 : ∑ μ, (-Complex.I * k μ) • (A μ z).map Complex.ofReal =
        (-Complex.I) • (∑ μ, k μ • A μ z).map Complex.ofRealHom := by
      ext i j
      simp [Finset.mul_sum, mul_assoc, Matrix.sum_apply]
    rw [h1, Function.Bijective, Matrix.mulVec_injective_iff_isUnit,
      Matrix.mulVec_surjective_iff_isUnit, and_self, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, h2, Matrix.det_smul, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    simp [Complex.I_ne_zero]
  refine ⟨fun h z hz k hk => (hdet z k).1 ?_, fun h => ⟨hφ, a, b, hac, hbc,
    hbc.mono inter_subset_left, heq, fun z hz k hk => (hdet z k).2 (h z hz k hk)⟩⟩
  obtain ⟨-, a', b', hac', -, -, heq', hbij⟩ := h
  have e : ∀ μ v, a μ z v = a' μ z v := fun μ v =>
    coefficient_unique (fun μ => (hac μ).continuousOn) (fun μ => (hac' μ).continuousOn) heq heq' hz
      (mem_closure_interior hz) μ v
  simpa [e] using hbij z hz k hk

omit [ChartedSpace (EuclideanHalfSpace 4) W] [DecidableEq N] in
/-- The symbol in the usual sense of `∑ A_μ (y ∂_μ) + B` vanishes on the boundary, so is nowhere
invertible there. -/
theorem not_injective_usualSymbol [Nonempty N] (A : Fin 4 → Coord → Matrix N N ℝ) {z : Coord}
    (hy : z 3 = 0) (ξ : Fin 4 → ℝ) :
    ¬ Function.Injective fun p : N → ℝ => ∑ μ, ξ μ • z 3 • (A μ z *ᵥ p) := fun h =>
  one_ne_zero (congrFun (h (a₁ := fun _ => (1 : ℝ)) (a₂ := 0) (by simp [hy]))
    (Classical.arbitrary N))

end Matrix

section Normal

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
  {L : (Coord → V) → Coord → F}

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- The operator with coefficients frozen at a point is again elliptic uniformly degenerate, on
the whole half space, and it commutes with `u ↦ u (c · + w)` for `c > 0` and tangential `w`. -/
theorem exists_normalOperator (h : IsEllipticUniformlyDegenerateOn φ L) {z₀ : Coord}
    (hz₀ : z₀ ∈ domain φ) :
    ∃ (a : Fin 4 → V →L[ℝ] F) (b : V →L[ℝ] F) (N : (Coord → V) → Coord → F),
      (∀ u z, N u z = ∑ μ, a μ (z 3 • fderiv ℝ u z (Pi.single μ 1)) + b (u z)) ∧
      IsEllipticUniformlyDegenerateOn chart N ∧
      ∀ (u : Coord → V) (c : ℝ) (w z : Coord), 0 < c → w 3 = 0 →
        DifferentiableAt ℝ u (c • z + w) → N (fun x => u (c • x + w)) z = N u (c • z + w) := by
  obtain ⟨-, a, b, -, -, -, -, hbij⟩ := h
  refine ⟨fun μ => a μ z₀, b z₀,
    fun u z => ∑ μ, a μ z₀ (z 3 • fderiv ℝ u z (Pi.single μ 1)) + b z₀ (u z), fun u z => rfl,
    ⟨chart_mem_maximalAtlas, fun μ _ => a μ z₀, fun _ => b z₀, fun _ => contDiffOn_const,
      contDiffOn_const, contDiffOn_const, fun u z _ _ _ => rfl, fun z _ ξ hξ => hbij z₀ hz₀ ξ hξ⟩,
    fun u c w z hc hw hu => ?_⟩
  have h1 : HasFDerivAt (fun x : Coord => u (c • x + w))
      ((fderiv ℝ u (c • z + w)).comp (c • ContinuousLinearMap.id ℝ Coord)) z :=
    hu.hasFDerivAt.comp z (((hasFDerivAt_id z).const_smul c).add_const w)
  simp [h1.fderiv, hw, smul_smul, mul_comm c]

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- When `y L` is elliptic uniformly degenerate in a chart at the boundary, `L` is not. -/
theorem not_isElliptic_inv_smul [Nontrivial V] {n : ℕ∞ω} (h : IsEllipticUniformlyDegenerateOn φ L n)
    {z : Coord} (hz : z ∈ domain φ) (hy : z 3 = 0) :
    ¬ IsEllipticUniformlyDegenerateOn φ fun u z => (z 3)⁻¹ • L u z := by
  rintro ⟨-, a', b', ha', -, -, heq', -⟩
  obtain ⟨-, a, b, ha, -, -, heq, hbij⟩ := h
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have e : a 0 z v = z 3 • a' 0 z v :=
    coefficient_unique (a' := fun μ z => z 3 • a' μ z) (b' := fun z => z 3 • b' z)
      (fun μ => (ha μ).continuousOn)
      (fun μ => (continuous_apply 3).continuousOn.smul (ha' μ).continuousOn) heq
      (fun u w hw hpos hu => by
        rw [← smul_inv_smul₀ hpos.ne' (L u w), show (w 3)⁻¹ • L u w = _ from heq' u w hw hpos hu]
        simp [Finset.smul_sum, smul_add]) hz (mem_closure_interior hz) 0 v
  refine hv ((hbij z hz (Pi.single 0 1) (by simp)).injective ?_)
  simpa [Fin.sum_univ_four, hy] using e

/-- **The notion does not depend on the chart.**  An operator that is elliptic uniformly degenerate
in a chart is so in every smooth chart inside it, with coefficients as smooth as before. -/
theorem isElliptic_change {n : ℕ∞ω} (hn : n ≤ ∞) (h : IsEllipticUniformlyDegenerateOn φ L n)
    {ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) (hs : ψ.source ⊆ φ.source) :
    IsEllipticUniformlyDegenerateOn ψ (fun u z =>
      L (fun w => u (coords ψ (param φ w))) (coords φ (param ψ z))) n := by
  obtain ⟨hφ, a, b, ha, hb, hb', heq, hbij⟩ := h
  obtain ⟨q, hq, hqe⟩ := exists_contDiffOn_normal_eq_mul hφ hψ hs
  set T : Coord → Coord := coords φ ∘ param ψ with hT
  set S : Coord → Coord := coords ψ ∘ param φ with hS
  set O := domain φ ∩ param φ ⁻¹' ψ.source with hO
  have hov : domain ψ ∩ param ψ ⁻¹' φ.source = domain ψ :=
    inter_eq_left.2 fun z hz => hs (param_mem_source hz)
  have hTd : ContDiffOn ℝ ∞ T (domain ψ) := hov ▸ contDiffOn_coords_param hψ hφ
  have hSd : ContDiffOn ℝ ∞ S O := contDiffOn_coords_param hφ hψ
  have hu : UniqueDiffOn ℝ O := uniqueDiffOn_overlap hφ ψ
  have hmap : MapsTo T (domain ψ) O := fun z hz => ⟨coords_mem_domain (hs (param_mem_source hz)), by
    rw [mem_preimage, hT, Function.comp_apply, param_coords (hs (param_mem_source hz))]
    exact param_mem_source hz⟩
  have hST : ∀ z ∈ domain ψ, S (T z) = z := fun z hz => by
    rw [hS, hT, Function.comp_apply, Function.comp_apply,
      param_coords (hs (param_mem_source hz)), coords_param hz]
  have hJ : ContDiffOn ℝ ∞ (fun z => fderivWithin ℝ S O (T z)) (domain ψ) :=
    (hSd.fderivWithin hu (by simp)).comp hTd hmap
  refine ⟨hψ, fun ν z => q z • ∑ μ, fderivWithin ℝ S O (T z) (Pi.single μ 1) ν • a μ (T z),
    fun z => b (T z), fun ν => hq.smul (ContDiffOn.sum fun μ _ =>
      (contDiffOn_pi.1 (hJ.clm_apply contDiffOn_const) ν).smul
        ((ha μ).comp hTd fun z hz => (hmap hz).1)),
    hb.comp (hTd.of_le hn) fun z hz => (hmap hz).1,
    hb'.comp (hTd.mono inter_subset_left) fun z hz => ⟨(hmap hz.1).1,
      (coords_param_pos_iff hψ hφ hz.1 (hs (param_mem_source hz.1))).2 hz.2⟩,
    fun u z hz hy hud => ?_, fun z hz ξ hξ => ?_⟩
  · have hTy : 0 < T z 3 := (coords_param_pos_iff hψ hφ hz (hs (param_mem_source hz))).2 hy
    have hOn : O ∈ 𝓝 (T z) := by
      have h1 := overlap_mem_nhdsWithin hφ (hmap hz).1 (hmap hz).2
      rwa [nhdsWithin_eq_nhds.2 (mem_of_superset ((isOpen_domain_inter_pos φ).mem_nhds
        ⟨(hmap hz).1, hTy⟩) inter_subset_left)] at h1
    have hSz : HasFDerivAt S (fderivWithin ℝ S O (T z)) (T z) :=
      ((hSd _ (hmap hz)).differentiableWithinAt (by simp)).hasFDerivWithinAt.hasFDerivAt hOn
    have hv : HasFDerivAt (fun w => u (S w)) ((fderiv ℝ u z).comp (fderivWithin ℝ S O (T z)))
        (T z) := HasFDerivAt.comp (T z) (by rw [hST z hz]; exact hud.hasFDerivAt) hSz
    have hD (μ : Fin 4) : fderiv ℝ (fun w => u (S w)) (T z) (Pi.single μ 1) =
        ∑ ν, fderivWithin ℝ S O (T z) (Pi.single μ 1) ν • fderiv ℝ u z (Pi.single ν 1) := by
      rw [hv.fderiv, ContinuousLinearMap.comp_apply]
      conv_lhs => rw [pi_eq_sum_univ' (fderivWithin ℝ S O (T z) (Pi.single μ 1)), map_sum]
      simp
    refine (heq _ _ (hmap hz).1 hTy hv.differentiableAt).trans (congrArg₂ _ ?_ (by rw [hST z hz]))
    rw [show T z 3 = z 3 * q z from (hqe z hz).1]
    simp only [hD, Finset.smul_sum, map_sum, map_smul, smul_apply, sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => ?_
    module
  · have hTz := (hTd z hz).differentiableWithinAt (by simp)
    have hSz := (hSd _ (hmap hz)).differentiableWithinAt (by simp)
    have hinv : (fderivWithin ℝ S O (T z)).comp (fderivWithin ℝ T (domain ψ) z) =
        ContinuousLinearMap.id ℝ Coord :=
      (uniqueDiffOn_domain ψ z hz).eq (hSz.hasFDerivWithinAt.comp z hTz.hasFDerivWithinAt hmap)
        ((hasFDerivWithinAt_id z _).congr hST (hST z hz))
    have hη : (fun μ => ∑ ν, ξ ν * fderivWithin ℝ S O (T z) (Pi.single μ 1) ν) ≠ 0 := fun h => by
      have h1 : ∀ v : Coord, ∑ ν, ξ ν * fderivWithin ℝ S O (T z) v ν = 0 := fun v => by
        rw [pi_eq_sum_univ' v, map_sum]
        simp only [Finset.sum_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun μ _ => ?_
        have h2 := congrFun h μ
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2 ⊢
        rw [← mul_zero (v μ), ← h2, Finset.mul_sum]
        exact Finset.sum_congr rfl fun ν _ => by ring
      refine hξ (funext fun ν => ?_)
      have h3 := h1 (fderivWithin ℝ T (domain ψ) z (Pi.single ν 1))
      rw [← ContinuousLinearMap.comp_apply, hinv] at h3
      simpa [Pi.single_apply] using h3
    have hfun : (fun p => ∑ ν, ξ ν • (q z • ∑ μ, fderivWithin ℝ S O (T z) (Pi.single μ 1) ν •
        a μ (T z)) p) = (fun w : F => q z • w) ∘ fun p => ∑ μ,
          (∑ ν, ξ ν * fderivWithin ℝ S O (T z) (Pi.single μ 1) ν) • a μ (T z) p := by
      funext p
      simp only [Function.comp_apply, smul_apply, sum_apply, Finset.smul_sum, Finset.sum_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => by module
    rw [hfun]
    have hq0 := (hqe z hz).2.ne'
    exact Function.Bijective.comp ⟨smul_right_injective F hq0, fun w =>
      ⟨(q z)⁻¹ • w, smul_inv_smul₀ hq0 w⟩⟩ (hbij _ (hmap hz).1 _ hη)

end Normal

section Linearisation

open LinearisationSanity
open scoped Matrix.Norms.Frobenius

/-- At the Nahm pole of the half space the value of `y L` on a constant pair is the same at all
heights: the algebraic part of the linearisation at `Φ = ∑ tₐ dxᵃ`. -/
theorem scaledLinearization_pole_value (p : fieldValues group) {w : Coord} (hw : 0 < w 3) :
    scaledLinearization metric poleFields chart PUnit.unit (fun _ => p) w =
      jetLinearization 1 0 0 (Fin.snoc triple 0 : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
        ((p.1.1, 0), (p.1.2, 0)) := by
  simp only [scaledLinearization, if_pos hw, fderiv_fun_const, linearization, poleFields]
  rw [higgsIn_fields hw, connectionIn_fields, gram_chart hw.le, divCoeff_chart hw.le]
  refine (congrArg (fun X => w 3 • X) (jetLinearization_constant_smul_higgs (w 3)⁻¹
    (Fin.snoc triple 0) p.1)).trans ?_
  rw [smul_smul, mul_inv_cancel₀ hw.ne', one_smul]

/-- **The example of the source**: at the Nahm pole of the half space `y L`, where `L` is the
linearisation of the Kapustin-Witten equations, is elliptic uniformly degenerate, and all its
coefficients are smooth up to the boundary. -/
theorem exists_isElliptic_linearization :
    ∃ L : (Coord → fieldValues group) → Coord → equationValues group,
      IsEllipticUniformlyDegenerateOn chart L ∞ ∧
      ∀ u z, 0 < z 3 → DifferentiableAt ℝ u z → (L u z : Target (Matrix (Fin 2) (Fin 2) ℂ)) =
        scaledLinearization metric poleFields chart PUnit.unit u z := by
  obtain ⟨L, ⟨hm, a, b, ha, hb, hb', heq, hbij⟩, hLe⟩ := isEllipticUniformlyDegenerate_poleFields
    chart isOrientedChart_chart PUnit.unit (subset_univ _)
  -- the zero order coefficient is constant
  have hval : ∀ w ∈ domain chart ∩ {w | 0 < w 3}, ∀ p : fieldValues group,
      (b w p : Target (Matrix (Fin 2) (Fin 2) ℂ)) =
        jetLinearization 1 0 0 (Fin.snoc triple 0 : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
          ((p.1.1, 0), (p.1.2, 0)) := fun w ⟨hw, hy⟩ p => by
    have h := heq (fun _ => p) w hw hy (differentiableAt_const p)
    simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, smul_zero, map_zero,
      Finset.sum_const_zero, zero_add] at h
    rw [← h, hLe _ w hw hy (differentiableAt_const p), scaledLinearization_pole_value p hy]
  have hconst : EqOn b (fun _ => b (Pi.single 3 1)) (domain chart) := by
    refine EqOn.of_subset_closure (s := domain chart ∩ {w | 0 < w 3}) (fun w hw => ?_)
      hb.continuousOn continuousOn_const inter_subset_left fun w hw => mem_closure_interior hw
    exact ContinuousLinearMap.ext fun p => Subtype.ext ((hval w hw p).trans
      (hval _ ⟨by simp [domain_chart], by simp⟩ p).symm)
  exact ⟨L, ⟨hm, a, b, ha, contDiffOn_const.congr hconst, hb', heq, hbij⟩,
    fun u z hz hu => hLe u z (mem_domain_chart.2 hz.le) hz hu⟩

/-- The linearisation `L` itself is not. -/
theorem not_isElliptic_linearization :
    ¬ ∃ L : (Coord → fieldValues group) → Coord → equationValues group,
      IsEllipticUniformlyDegenerateOn chart L ∧
      ∀ u z, 0 < z 3 → DifferentiableAt ℝ u z → (L u z : Target (Matrix (Fin 2) (Fin 2) ℂ)) =
        (z 3)⁻¹ • scaledLinearization metric poleFields chart PUnit.unit u z := by
  rintro ⟨L', ⟨hm, a, b, ha, hb, hb', heq, hbij⟩, hL'⟩
  obtain ⟨L, hL, hLe⟩ := exists_isElliptic_linearization
  have : Nontrivial (fieldValues group) := ⟨⟨constantPair, 0, fun h => triple_two_ne_zero (by
    have h1 := congrFun (congrArg (fun v : fieldValues group => v.1.2) h) 0
    rw [← triple_relations.1, show triple 1 = 0 by simpa [constantPair] using h1]
    simp)⟩⟩
  refine not_isElliptic_inv_smul hL (mem_domain_chart.2 (le_refl ((0 : Coord) 3))) rfl
    ⟨hm, a, b, ha, hb, hb', fun u z hz hy hu => ?_, hbij⟩
  rw [← heq u z hz hy hu]
  refine Subtype.ext ?_
  rw [Submodule.coe_smul, hL' u z hy hu, hLe u z hy hu]

end Linearisation

end KapustinWitten.UniformlyDegenerateSanity

end
