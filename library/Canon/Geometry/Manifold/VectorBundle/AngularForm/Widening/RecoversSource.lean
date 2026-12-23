import Canon.Geometry.Manifold.VectorBundle.AngularForm.Sanity

open Bundle Manifold
open scoped ContDiff
namespace Bundle.AngularForm.Test
open Bundle.AngularForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {N : B → Type*} [TopologicalSpace (TotalSpace F N)] [∀ x, NormedAddCommGroup (N x)]
  [∀ x, InnerProductSpace ℝ (N x)] [FiberBundle F N] [VectorBundle ℝ F N]
  [ContMDiffVectorBundle ∞ F N I]

omit [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace (TotalSpace F N)] [FiberBundle F N] [VectorBundle ℝ F N] in
/-- The value `0` that `s₁` takes as a fallback is met only on the zero section, where the
source does not define `s₁`: `s₁ p = 0` exactly when
`p = (x, 0)`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §2.2, equation (1) (p. 7).
Catalogue: qt-con-the-angular-1-form-eta-on-the-tubular-neighborhood-of-sigma. -/
theorem normalizedTautologicalSection_eq_zero_iff (p : TotalSpace F N) :
    normalizedTautologicalSection p = 0 ↔ p.2 = 0 := by
  simp [normalizedTautologicalSection]

omit [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace (TotalSpace F N)] [FiberBundle F N] [VectorBundle ℝ F N] in
/-- Off the zero section, `s₁` is the printed `s/|s|`: at `p = (x, v)` with `v ≠ 0` it is
`|v|⁻¹ v`, a non-zero vector.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §2.2, equation (1) (p. 7).
Catalogue: qt-con-the-angular-1-form-eta-on-the-tubular-neighborhood-of-sigma. -/
theorem normalizedTautologicalSection_of_ne_zero (p : TotalSpace F N) (hp : p.2 ≠ 0) :
    normalizedTautologicalSection p = ‖p.2‖⁻¹ • p.2 ∧ normalizedTautologicalSection p ≠ 0 :=
  ⟨rfl, fun h => hp ((normalizedTautologicalSection_eq_zero_iff p).1 h)⟩

/-- A value of `s₁` off the zero section. On the trivial bundle `ℝ × ℂ → ℝ` (fibre the
Euclidean plane `ℂ`), at the point `(0, 3 + 4i)` the section `s₁` is `3/5 + (4/5) i`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §2.2, equation (1) (p. 7).
Catalogue: qt-con-the-angular-1-form-eta-on-the-tubular-neighborhood-of-sigma. -/
theorem normalizedTautologicalSection_trivial_three_four :
    normalizedTautologicalSection (F := ℂ) (N := Bundle.Trivial ℝ ℂ)
        (⟨(0 : ℝ), (3 + 4 * Complex.I : ℂ)⟩ : TotalSpace ℂ (Bundle.Trivial ℝ ℂ)) =
      ((3 / 5 : ℝ) + (4 / 5 : ℝ) * Complex.I : ℂ) := by
  have h5 : ‖(3 + 4 * Complex.I : ℂ)‖ = 5 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have h25 : (3 + 4 * Complex.I).re * (3 + 4 * Complex.I).re +
        (3 + 4 * Complex.I).im * (3 + 4 * Complex.I).im = (5 : ℝ) ^ 2 := by
      simp
      norm_num
    rw [h25, Real.sqrt_sq (by norm_num)]
  simp only [normalizedTautologicalSection]
  rw [h5]
  apply Complex.ext <;> simp <;> norm_num

omit [ContMDiffVectorBundle ∞ F N I] in
/-- The predicate `IsGlobalAngularForm` does not see `η` on the zero section, where the source
does not define `η`: two candidates that agree at every
`p = (x, v)` with `v ≠ 0` are global angular forms together or not at all.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §2.2, unnumbered (p. 7).
Catalogue: qt-con-the-angular-1-form-eta-on-the-tubular-neighborhood-of-sigma. -/
theorem isGlobalAngularForm_congr_off_zeroSection [IsContMDiffRiemannianBundle I ∞ F N]
    (cov₀ : CovariantDerivative I F N)
    (η η' : Π p : TotalSpace F N,
      TangentSpace (I.prod 𝓘(ℝ, F)) p →L[ℝ] (N p.proj →L[ℝ] N p.proj))
    (h : ∀ p : TotalSpace F N, p.2 ≠ 0 → η p = η' p) :
    IsGlobalAngularForm cov₀ η ↔ IsGlobalAngularForm cov₀ η' := by
  constructor
  · rintro ⟨hr, cov, hcov, hη⟩
    exact ⟨hr, cov, hcov, fun p hp w => by rw [← h p hp]; exact hη p hp w⟩
  · rintro ⟨hr, cov, hcov, hη⟩
    exact ⟨hr, cov, hcov, fun p hp w => by rw [h p hp]; exact hη p hp w⟩

end Bundle.AngularForm.Test
