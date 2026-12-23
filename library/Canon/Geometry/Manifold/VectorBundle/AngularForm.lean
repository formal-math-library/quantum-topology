import Canon.Geometry.Manifold.VectorBundle.Connection
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Analysis.InnerProductSpace.Adjoint

open Bundle Manifold
open scoped ContDiff

namespace Bundle.AngularForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {N : B → Type*} [TopologicalSpace (TotalSpace F N)] [∀ x, NormedAddCommGroup (N x)]
  [∀ x, InnerProductSpace ℝ (N x)] [FiberBundle F N] [VectorBundle ℝ F N]
  [ContMDiffVectorBundle ∞ F N I]

variable (F N) in
/-- The bundle projection `π : E(N) → B`, as a continuous map.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §2.2, unnumbered (p. 7).
Catalogue: qt-con-the-angular-1-form-eta-on-the-tubular-neighborhood-of-sigma. -/
def projCM : C(TotalSpace F N, B) := ⟨TotalSpace.proj, FiberBundle.continuous_proj F N⟩

/-- The fibres of `π*N` over `E(N)` are those of `N`: their additive group.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §2.2, unnumbered (p. 7).
Catalogue: qt-con-the-angular-1-form-eta-on-the-tubular-neighborhood-of-sigma. -/
local instance pullbackAddCommGroup (p : TotalSpace F N) :
    AddCommGroup ((⇑(projCM F N) *ᵖ N) p) :=
  inferInstanceAs (AddCommGroup (N p.proj))

/-- The fibres of `π*N` over `E(N)` are those of `N`: their real vector space structure.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §2.2, unnumbered (p. 7).
Catalogue: qt-con-the-angular-1-form-eta-on-the-tubular-neighborhood-of-sigma. -/
local instance pullbackModule (p : TotalSpace F N) : Module ℝ ((⇑(projCM F N) *ᵖ N) p) :=
  inferInstanceAs (Module ℝ (N p.proj))

/-- The fibres of `π*N` over `E(N)` are those of `N`: addition is continuous.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §2.2, unnumbered (p. 7).
Catalogue: qt-con-the-angular-1-form-eta-on-the-tubular-neighborhood-of-sigma. -/
local instance pullbackIsTopologicalAddGroup (p : TotalSpace F N) :
    IsTopologicalAddGroup ((⇑(projCM F N) *ᵖ N) p) :=
  inferInstanceAs (IsTopologicalAddGroup (N p.proj))

/-- The fibres of `π*N` over `E(N)` are those of `N`: scalar multiplication is continuous.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §2.2, unnumbered (p. 7).
Catalogue: qt-con-the-angular-1-form-eta-on-the-tubular-neighborhood-of-sigma. -/
local instance pullbackContinuousSMul (p : TotalSpace F N) :
    ContinuousSMul ℝ ((⇑(projCM F N) *ᵖ N) p) :=
  inferInstanceAs (ContinuousSMul ℝ (N p.proj))

/-- The normalised tautological section `s₁ = s/|s|` of `π*N` over `E(N)`: `s₁(x, v) = v/|v|`
(and `0` on the zero section, where it is not used).
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §2.2, equation (1) (p. 7).
Catalogue: qt-con-the-angular-1-form-eta-on-the-tubular-neighborhood-of-sigma. -/
noncomputable def normalizedTautologicalSection (p : TotalSpace F N) : N p.proj :=
  ‖p.2‖⁻¹ • p.2

/-- `cov` on `π*N → E(N)` is the pull-back of the connection `cov₀` on `N → B`: it is a
covariant derivative, and `cov (π*σ) = π*(cov₀ σ)` at every point `p` of `E(N)` for every
section `σ` of `N` that is differentiable at `π p` (`Bundle.pullbackSection`,
`Bundle.pullbackOneForm`). The clause is asked only where `σ` is differentiable, since `cov₀ σ`
is unconstrained elsewhere.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §2.2, unnumbered (p. 7).
Catalogue: qt-con-the-angular-1-form-eta-on-the-tubular-neighborhood-of-sigma. -/
def IsPullbackCovariantDerivative (cov₀ : CovariantDerivative I F N)
    (cov : (Π p : TotalSpace F N, (⇑(projCM F N) *ᵖ N) p) →
      Π p : TotalSpace F N, TangentSpace (I.prod 𝓘(ℝ, F)) p →L[ℝ] (⇑(projCM F N) *ᵖ N) p) :
    Prop :=
  IsCovariantDerivativeOn (V := ⇑(projCM F N) *ᵖ N) F cov Set.univ ∧
    ∀ (σ : Π x : B, N x) (p : TotalSpace F N),
      MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun x => TotalSpace.mk' F x (σ x)) p.proj →
        cov (pullbackSection (projCM F N) σ) p =
          pullbackOneForm I (I.prod 𝓘(ℝ, F)) (projCM F N) (cov₀ σ) p

/-- `η` is the global angular 1-form of the rank-2 bundle `N` for the connection `cov₀`: the
model fibre has rank `2`, and for some pull-back `∇` of `cov₀` to `π*N`, at each `p = (x, v)`
with `v ≠ 0`, `η p` is a 1-form on `E(N)` with values in the skew-adjoint endomorphisms of `N x`,
and `∇s₁ = η s₁`. The fibre metric is assumed smooth (`IsContMDiffRiemannianBundle`).
Declared against the print: this `η` is the printed `iη` (values in the adjoint bundle `𝔰𝔬(N)`,
which the page identifies with `i R_o(Σ)`;
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §2.2, unnumbered (p. 7).
Catalogue: qt-con-the-angular-1-form-eta-on-the-tubular-neighborhood-of-sigma. -/
def IsGlobalAngularForm [IsContMDiffRiemannianBundle I ∞ F N] (cov₀ : CovariantDerivative I F N)
    (η : Π p : TotalSpace F N,
      TangentSpace (I.prod 𝓘(ℝ, F)) p →L[ℝ] (N p.proj →L[ℝ] N p.proj)) :
    Prop :=
  Module.finrank ℝ F = 2 ∧
    ∃ cov, IsPullbackCovariantDerivative cov₀ cov ∧
      ∀ p : TotalSpace F N, p.2 ≠ 0 → ∀ w,
        (∀ u v : N p.proj, inner ℝ (η p w u) v = -inner ℝ u (η p w v)) ∧
        cov normalizedTautologicalSection p w = η p w (normalizedTautologicalSection p)

end Bundle.AngularForm
