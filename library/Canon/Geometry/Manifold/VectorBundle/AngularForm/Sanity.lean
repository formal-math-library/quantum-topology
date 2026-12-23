import Canon.Geometry.Manifold.VectorBundle.AngularForm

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
/-- `s₁ = s/|s|` is a unit vector off the zero section.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §2.2, equation (1) (p. 7).
Catalogue: qt-con-the-angular-1-form-eta-on-the-tubular-neighborhood-of-sigma. -/
theorem norm_normalizedTautologicalSection (p : TotalSpace F N) (hp : p.2 ≠ 0) :
    ‖normalizedTautologicalSection p‖ = 1 := by
  simp [normalizedTautologicalSection, norm_smul, hp]

omit [NormedSpace ℝ F] [∀ x, InnerProductSpace ℝ (N x)] [VectorBundle ℝ F N] in
/-- The additive structure the definition puts on the fibres of `π*N` is, by `rfl`, Mathlib's
additive structure on the fibres of a pull-back bundle.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §2.2, unnumbered (p. 7).
Catalogue: qt-con-the-angular-1-form-eta-on-the-tubular-neighborhood-of-sigma. -/
theorem pullbackAddCommGroup_toAddCommMonoid_eq (p : TotalSpace F N) :
    (pullbackAddCommGroup p).toAddCommMonoid =
      (inferInstance : AddCommMonoid ((⇑(projCM F N) *ᵖ N) p)) :=
  rfl

omit [NormedSpace ℝ F] [VectorBundle ℝ F N] in
/-- The real vector space structure the definition puts on the fibres of `π*N` is, by `rfl`,
Mathlib's module structure on the fibres of a pull-back bundle.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §2.2, unnumbered (p. 7).
Catalogue: qt-con-the-angular-1-form-eta-on-the-tubular-neighborhood-of-sigma. -/
theorem pullbackModule_eq (p : TotalSpace F N) :
    pullbackModule p = (inferInstance : Module ℝ ((⇑(projCM F N) *ᵖ N) p)) :=
  rfl

end Bundle.AngularForm.Test
