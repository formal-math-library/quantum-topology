/-
The Wess–Zumino three-form of a Lie group.
-/
import Canon.AlgebraicTopology.CharacteristicClass.ChernWeil.Universal
import Canon.Manifold.DifferentialForm
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The Wess–Zumino three-form

For an invariant symmetric bilinear form `Tr` on the Lie algebra of a Lie group `G` with left
Maurer–Cartan form `θ` the Wess–Zumino three-form is `(1/48π²) Tr(θ ∧ [θ ∧ θ])`.

## Main definitions

* `LieGroup.pullbackTraceForm`, `LieGroup.unitaryTraceForm`: the trace form of a multiplicative
  map to an algebra, and of a unitary representation.
* `LieGroup.leftMaurerCartan`: the form `θ`.
* `LieGroup.InvariantQuadraticForm.wessZuminoThreeForm`: the three-form.
-/

open scoped Manifold ContDiff Real Matrix.Norms.L2Operator

universe u

noncomputable section

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- The derivative at the identity of a map of `G` to a normed algebra. -/
def algebraDeriv {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] (f : G → R) :
    GroupLieAlgebra I G →L[ℝ] R :=
  mfderiv I 𝓘(ℝ, R) f 1

/-- The derivative at the identity of a smooth multiplicative map to a normed algebra intertwines
the adjoint action with conjugation. -/
theorem algebraDeriv_adjoint {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] (f : G →* R)
    (hf : ContMDiff I 𝓘(ℝ, R) ∞ f) (g : G) (x : GroupLieAlgebra I G) :
    algebraDeriv I f (adjoint I G g x) = f g * algebraDeriv I f x * f g⁻¹ := by
  have hc : MDifferentiableAt I I (fun h : G => g * h * g⁻¹) 1 :=
    (((contMDiff_const (c := g)).mul contMDiff_id).mul
      (contMDiff_const (c := g⁻¹))).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hd : MDifferentiableAt I 𝓘(ℝ, R) f 1 := (hf 1).mdifferentiableAt (by simp)
  let L : R →L[ℝ] R := (ContinuousLinearMap.mul ℝ R (f g)).comp
    ((ContinuousLinearMap.mul ℝ R).flip (f g⁻¹))
  have hfun : (f ∘ fun h : G => g * h * g⁻¹) = L ∘ f := by
    funext h
    simp [L, map_mul, mul_assoc]
  have h1 : g * 1 * g⁻¹ = (1 : G) := by simp
  have hout : mfderiv I 𝓘(ℝ, R) (f ∘ fun h : G => g * h * g⁻¹) 1 =
      (mfderiv I 𝓘(ℝ, R) f (g * 1 * g⁻¹)).comp (mfderiv I I (fun h : G => g * h * g⁻¹) 1) :=
    mfderiv_comp 1 (by rw [h1]; exact hd) hc
  have hL : mfderiv I 𝓘(ℝ, R) (L ∘ f) 1 = L.comp (algebraDeriv I f) :=
    (L.hasFDerivAt.hasMFDerivAt.comp 1 hd.hasMFDerivAt).mfderiv
  have key : ∀ y : G, y = 1 → (mfderiv I 𝓘(ℝ, R) f y : E →L[ℝ] R) = algebraDeriv I f :=
    fun y hy => by subst hy; rfl
  rw [hfun, hL] at hout
  have h2 := congrArg (fun T : E →L[ℝ] R => T x) hout
  refine ((congrArg (fun T : E →L[ℝ] R => T (adjoint I G g x)) (key _ h1)).symm.trans
    h2.symm).trans ?_
  show f g * (algebraDeriv I f x * f g⁻¹) = _
  rw [mul_assoc]

/-- The invariant symmetric bilinear form `(x, y) ↦ τ (df x · df y)` of a smooth multiplicative map
`f` to a normed algebra and a linear functional `τ` with `τ (a b) = τ (b a)`, where `df` is the
derivative of `f` at the identity. -/
def pullbackTraceForm {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] (f : G →* R)
    (hf : ContMDiff I 𝓘(ℝ, R) ∞ f) (τ : R →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a)) :
    InvariantQuadraticForm I G :=
  ⟨{ toFun := fun v => τ (algebraDeriv I f (v 0) * algebraDeriv I f (v 1))
     map_update_add' := fun v i a b => by
       fin_cases i <;> simp [map_add, add_mul, mul_add]
     map_update_smul' := fun v i c a => by
       fin_cases i <;> simp [map_smul] }, by
    refine ⟨fun σ v => ?_, fun g v => ?_⟩
    · show τ _ = τ _
      rcases (by decide : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1) σ with rfl | rfl
      · rfl
      · simpa using hτ _ _
    · show τ (algebraDeriv I f (adjoint I G g (v 0)) * algebraDeriv I f (adjoint I G g (v 1))) =
        τ (algebraDeriv I f (v 0) * algebraDeriv I f (v 1))
      have h : f g⁻¹ * f g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
      rw [algebraDeriv_adjoint I f hf, algebraDeriv_adjoint I f hf,
        show f g * algebraDeriv I f (v 0) * f g⁻¹ * (f g * algebraDeriv I f (v 1) * f g⁻¹) =
          f g * (algebraDeriv I f (v 0) * algebraDeriv I f (v 1) * f g⁻¹) by
            simp only [mul_assoc]; rw [← mul_assoc (f g⁻¹) (f g), h, one_mul],
        hτ, mul_assoc, h, mul_one]⟩

/-- The trace `Re Tr(dρ x · dρ y)` in a smooth unitary representation `ρ`, as an invariant
symmetric bilinear form; the trace of a product of two skew-Hermitian matrices is real. -/
def unitaryTraceForm {N : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin N) ℂ)
    (hρ : ContMDiff I 𝓘(ℝ, Matrix (Fin N) (Fin N) ℂ) ∞
      fun g => (ρ g : Matrix (Fin N) (Fin N) ℂ)) : InvariantQuadraticForm I G :=
  pullbackTraceForm I ((Matrix.unitaryGroup (Fin N) ℂ).subtype.comp ρ) hρ
    (Complex.reCLM ∘L LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin N) ℝ ℂ))
    fun a b => by simp [Matrix.trace_mul_comm a b]

/-- The left Maurer–Cartan form `θ = g⁻¹ dg`: at `g` the derivative of the left translation by
`g⁻¹`, from the tangent space at `g` to the Lie algebra, as a one-form. -/
def leftMaurerCartan (g : G) : TangentSpace I g [⋀^Fin 1]→L[ℝ] E :=
  ContinuousAlternatingMap.ofSubsingleton ℝ E E (0 : Fin 1)
    (mfderiv I I (fun h : G => g⁻¹ * h) g)

variable (G) in
/-- The bracket of the Lie algebra of `G` as a continuous bilinear map. -/
def lieBracketCLM [FiniteDimensional ℝ E] : E →L[ℝ] E →L[ℝ] E :=
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : LieGroup I (minSmoothness ℝ 3) G :=
    LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; norm_cast)
  let B : GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G :=
    LinearMap.mk₂ ℝ (fun a b => ⁅a, b⁆) add_lie smul_lie lie_add lie_smul
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ (B : E →ₗ[ℝ] E →ₗ[ℝ] E))

variable {I}

/-- Replacing the first entry of a pair. -/
theorem update_zero_pair {α : Type*} (a b x : α) : Function.update ![a, b] 0 x = ![x, b] := by
  funext i; fin_cases i <;> simp

/-- Replacing the second entry of a pair. -/
theorem update_one_pair {α : Type*} (a b x : α) : Function.update ![a, b] 1 x = ![a, x] := by
  funext i; fin_cases i <;> simp

/-- An invariant quadratic form as a continuous bilinear map on the model space. -/
def InvariantQuadraticForm.trCLM [FiniteDimensional ℝ E] (P : InvariantQuadraticForm I G) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  let B : GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun a b => P.tr a b)
      (fun a a' b => by simpa [tr, update_zero_pair] using P.1.map_update_add ![a, b] 0 a a')
      (fun c a b => by simpa [tr, update_zero_pair] using P.1.map_update_smul ![a, b] 0 c a)
      (fun a b b' => by simpa [tr, update_one_pair] using P.1.map_update_add ![a, b] 1 b b')
      (fun c a b => by simpa [tr, update_one_pair] using P.1.map_update_smul ![a, b] 1 c b)
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ))

/-- The Wess–Zumino three-form `Φ = (1/48π²) Tr(θ ∧ [θ ∧ θ])` of an invariant symmetric bilinear
form `Tr`, with `θ` the left Maurer–Cartan form; for the trace in a representation it is
`(1/24π²) Tr(θ ∧ θ ∧ θ)`. -/
def InvariantQuadraticForm.wessZuminoThreeForm [FiniteDimensional ℝ E]
    (P : InvariantQuadraticForm I G) : (g : G) → TangentSpace I g [⋀^Fin 3]→L[ℝ] ℝ :=
  (48 * π ^ 2)⁻¹ • Manifold.wedgeOne I P.trCLM (leftMaurerCartan I)
    (Manifold.wedgeOne I (lieBracketCLM I G) (leftMaurerCartan I) (leftMaurerCartan I))

end LieGroup
