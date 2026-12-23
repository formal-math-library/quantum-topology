/-
The complex linear and conjugate linear parts of real-linear maps of the complex plane, and
derivatives of maps of Riemann surfaces.
-/
import Canon.Geometry.Manifold.SymmetricProduct
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.LinearAlgebra.Determinant

/-!
# Real-linear maps of the plane

A real-linear map of `ℂ` is `ζ ↦ dzMap L ζ + dbarMap L conj ζ`, its determinant is
`|dzMap L|² - |dbarMap L|²`.  Two maps with the same ratio of the conjugate linear to the complex
linear part differ by a complex linear map.  The derivative of a chart of a Riemann surface is
complex linear, and a real differentiable map of Riemann surfaces is complex differentiable where
its derivative has no conjugate linear part.

## Main results

* `FloerAnalysis.Beltrami.map_eq_dz_add_dbar`, `FloerAnalysis.Beltrami.det_eq`: the decomposition.
* `FloerAnalysis.Beltrami.dbarMap_eq_zero_of_comp`: maps with the same ratio differ by a complex
  linear one.
* `FloerAnalysis.Beltrami.mfderiv_chartAt_apply`: derivatives of charts.
* `FloerAnalysis.Beltrami.differentiableAt_complex_of_dbarMap`: the complex derivative.
-/

open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FloerAnalysis.Beltrami

/-- The complex linear part of a real-linear map of the plane. -/
def dzMap (L : ℂ →L[ℝ] ℂ) : ℂ := (L 1 - Complex.I * L Complex.I) / 2

/-- The conjugate linear part of a real-linear map of the plane. -/
def dbarMap (L : ℂ →L[ℝ] ℂ) : ℂ := (L 1 + Complex.I * L Complex.I) / 2

/-- A real-linear map is the sum of its two parts. -/
theorem map_eq_dz_add_dbar (L : ℂ →L[ℝ] ℂ) (ζ : ℂ) :
    L ζ = dzMap L * ζ + dbarMap L * conj ζ := by
  conv_lhs => rw [show ζ = ζ.re • (1 : ℂ) + ζ.im • Complex.I by apply Complex.ext <;> simp]
  rw [map_add, map_smul, map_smul, dzMap, dbarMap, Complex.real_smul, Complex.real_smul]
  apply Complex.ext <;> simp <;> ring

/-- The parts of a map given by a formula. -/
theorem dz_dbar_of_eq {L : ℂ →L[ℝ] ℂ} {a b : ℂ} (h : ∀ ζ, L ζ = a * ζ + b * conj ζ) :
    dzMap L = a ∧ dbarMap L = b := by
  constructor
  · rw [dzMap, h, h]
    simp only [map_one, Complex.conj_I]
    linear_combination ((b - a) / 2) * Complex.I_mul_I
  · rw [dbarMap, h, h]
    simp only [map_one, Complex.conj_I]
    linear_combination ((a - b) / 2) * Complex.I_mul_I

/-- A map that is complex linear on the right multiplies the parts by the factor and its
conjugate. -/
theorem dz_dbar_of_comp_right {L M : ℂ →L[ℝ] ℂ} {c : ℂ} (h : ∀ ζ, L ζ = M (c * ζ)) :
    dzMap L = dzMap M * c ∧ dbarMap L = dbarMap M * conj c :=
  dz_dbar_of_eq fun ζ => by rw [h, map_eq_dz_add_dbar M, map_mul]; ring

/-- A map that is complex linear on the left multiplies both parts by the factor. -/
theorem dz_dbar_of_comp_left {L M : ℂ →L[ℝ] ℂ} {c : ℂ} (h : ∀ ζ, L ζ = c * M ζ) :
    dzMap L = c * dzMap M ∧ dbarMap L = c * dbarMap M :=
  dz_dbar_of_eq fun ζ => by rw [h, map_eq_dz_add_dbar M]; ring

/-- The determinant of a real-linear map of the plane. -/
theorem det_eq (L : ℂ →L[ℝ] ℂ) :
    L.det = ‖dzMap L‖ ^ 2 - ‖dbarMap L‖ ^ 2 := by
  rw [show L.det = LinearMap.det (L : ℂ →ₗ[ℝ] ℂ) from rfl,
    ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ContinuousLinearMap.coe_coe, dzMap,
    dbarMap, Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

/-- A map of positive determinant has a conjugate linear part smaller than the complex linear
one. -/
theorem norm_dbarMap_lt {L : ℂ →L[ℝ] ℂ} (h : 0 < L.det) : ‖dbarMap L‖ < ‖dzMap L‖ := by
  rw [det_eq, sub_pos] at h
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h

/-- Two maps with the same ratio of the parts differ by a complex linear map: if `M = N ∘ L` with
`L` injective and `M`, `L` have conjugate linear parts `ν` times the complex linear ones, then `N`
is complex linear. -/
theorem dbarMap_eq_zero_of_comp {L M N : ℂ →L[ℝ] ℂ} {ν : ℂ} (hν : ‖ν‖ < 1)
    (hL : dbarMap L = ν * dzMap L) (hM : dbarMap M = ν * dzMap M) (hLz : dzMap L ≠ 0)
    (h : ∀ ζ, M ζ = N (L ζ)) : dbarMap N = 0 := by
  have hne : (1 - ν * conj ν) ≠ 0 := by
    intro h0
    have h1 := congrArg norm (sub_eq_zero.1 h0)
    rw [norm_one, norm_mul, Complex.norm_conj] at h1
    nlinarith [norm_nonneg ν]
  refine (dz_dbar_of_eq (a := dzMap M / dzMap L) (b := 0) fun ζ => ?_).2
  set η := (ζ / dzMap L - ν * conj (ζ / dzMap L)) / (1 - ν * conj ν) with hη
  have hηeq : η + ν * conj η = ζ / dzMap L := by
    have hcne : (1 - conj ν * ν) ≠ 0 := by rwa [mul_comm]
    simp only [hη, map_div₀, map_sub, map_mul, map_one, Complex.conj_conj]
    field_simp
    ring
  have hLη : L η = ζ := by
    rw [map_eq_dz_add_dbar L, hL, show dzMap L * η + ν * dzMap L * conj η =
      dzMap L * (η + ν * conj η) by ring, hηeq, mul_div_cancel₀ _ hLz]
  calc N ζ = N (L η) := by rw [hLη]
    _ = dzMap M * (η + ν * conj η) := by rw [← h, map_eq_dz_add_dbar M, hM]; ring
    _ = dzMap M / dzMap L * ζ + 0 * conj ζ := by rw [hηeq]; ring

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The derivative of a chart of a Riemann surface, as a real manifold, is multiplication by a
non-zero complex number. -/
theorem mfderiv_chartAt_apply {p₀ p : S} (hp : p ∈ (chartAt ℂ p₀).source) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ p₀) p ∧
      ∃ c : ℂ, c ≠ 0 ∧ ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ p₀) p v = c * v := by
  have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ p₀) p :=
    ((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (n := ∞)).contMDiffAt
      ((chartAt ℂ p₀).open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  refine ⟨hmd, ?_⟩
  set c := deriv (chartAt ℂ p₀ ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) with hc
  have hd := HeegaardFloer.ComplexStructurePath.differentiableAt_chartAt_comp_symm (E := ℂ) hp
  have hform : ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ p₀) p v = c * v := by
    intro v
    rw [hmd.mfderiv]
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
      modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ, modelWithCornersSelf_partialEquiv,
      PartialEquiv.trans_refl, OpenPartialHomeomorph.toFun_eq_coe, OpenPartialHomeomorph.coe_toPartialEquiv_symm,
      chartAt_self_eq, OpenPartialHomeomorph.refl_apply, CompTriple.comp_eq]
    change fderiv ℝ (chartAt ℂ p₀ ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) v = _
    rw [hd.fderiv_restrictScalars ℝ, hc]
    simp [mul_comm]
  refine ⟨c, fun h0 => ?_, hform⟩
  have hinv := isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, ℂ)) (x := p₀) (y := p)
    (by rwa [extChartAt_source])
  obtain ⟨e, he⟩ := hinv
  have h1 : e (show TangentSpace 𝓘(ℝ, ℂ) p from (1 : ℂ)) = 0 := by
    rw [← ContinuousLinearEquiv.coe_coe, he]
    refine (hform 1).trans ?_
    rw [h0, zero_mul]
    rfl
  exact one_ne_zero (α := ℂ) (e.injective (h1.trans (map_zero e).symm))

/-- A real differentiable function of the plane whose derivative has no conjugate linear part is
complex differentiable. -/
theorem differentiableAt_complex_of_dbarMap {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (h : dbarMap (fderiv ℝ f z) = 0) : DifferentiableAt ℂ f z := by
  rw [differentiableAt_iff_restrictScalars ℝ hf]
  refine ⟨dzMap (fderiv ℝ f z) • ContinuousLinearMap.id ℂ ℂ, ?_⟩
  ext v
  rw [map_eq_dz_add_dbar (fderiv ℝ f z), h]
  simp

end FloerAnalysis.Beltrami
