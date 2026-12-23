/-
The supertrace of the operators of a real inner product space with a grading.
-/
import Canon.Lemmas.Clifford.DimensionFour.Pairing
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The supertrace on operators

Half the real trace after a grading `ε` anticommuting with skew Clifford generators is a
supertrace.  The bilinear form `(x, y) ↦ str (y x*)` adds up the products `⟪ε (x e), x e⟫` over an
orthonormal basis scaled by `1 / √2`, kills total degree at most three, and takes on the symbols
four times the density.
-/

open Finset
open scoped InnerProductSpace

noncomputable section

namespace CliffordFour

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Half the trace after the grading `ε`. -/
def opSupertrace (ε : W →L[ℝ] W) : (W →L[ℝ] W) →ₗ[ℝ] ℝ :=
  (2⁻¹ : ℝ) • ((LinearMap.trace ℝ W).comp
    ((ContinuousLinearMap.coeLM ℝ).comp (LinearMap.mulLeft ℝ ε)))

omit [FiniteDimensional ℝ W] in
/-- The value of the supertrace. -/
theorem opSupertrace_apply (ε X : W →L[ℝ] W) :
    opSupertrace ε X = 2⁻¹ * LinearMap.trace ℝ W (ε * X).toLinearMap := rfl

/-- The bilinear form of the supertrace on two operators. -/
def opPairing (ε : W →L[ℝ] W) : (W →L[ℝ] W) →L[ℝ] (W →L[ℝ] W) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := W →L[ℝ] W) (F' := ℝ)).toLinearMap.comp
      (LinearMap.mk₂ ℝ (fun x y => opSupertrace ε (y * star x))
        (fun x x' y => by simp [mul_add]) (fun r x y => by simp)
        (fun x y y' => by simp [add_mul]) (fun r x y => by simp)))

/-- The value of the bilinear form. -/
theorem opPairing_apply (ε x y : W →L[ℝ] W) :
    opPairing ε x y = opSupertrace ε (y * star x) := rfl

/-- The bilinear form on one operator, in an orthonormal basis. -/
theorem opPairing_self {n : Type*} [Fintype n] (b : OrthonormalBasis n ℝ W) (ε x : W →L[ℝ] W) :
    opPairing ε x x = 2⁻¹ * ∑ k, ⟪ε (x (b k)), x (b k)⟫_ℝ := by
  rw [opPairing_apply, opSupertrace_apply]
  congr 1
  rw [show (ε * (x * star x)).toLinearMap = (ε * x).toLinearMap * (star x).toLinearMap by
      rw [← mul_assoc]; rfl,
    LinearMap.trace_mul_comm, LinearMap.trace_eq_sum_inner _ b]
  refine sum_congr rfl fun k _ => ?_
  show ⟪b k, star x (ε (x (b k)))⟫_ℝ = _
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    real_inner_comm]

variable {γ : Fin 4 → W →L[ℝ] W} {ε : W →L[ℝ] W} (hε : ∀ a, ε * γ a = -(γ a * ε))
include hε

omit [FiniteDimensional ℝ W] in
/-- Half the trace after a grading is a supertrace. -/
theorem isSupertrace_opSupertrace : IsSupertrace γ (opSupertrace ε) := fun a X => by
  rw [opSupertrace_apply, opSupertrace_apply, ← mul_assoc ε (γ a), hε, neg_mul, mul_assoc]
  have e : LinearMap.trace ℝ W (γ a * (ε * X)).toLinearMap
      = LinearMap.trace ℝ W (ε * X * γ a).toLinearMap :=
    LinearMap.trace_mul_comm ℝ (γ a).toLinearMap (ε * X).toLinearMap
  rw [← mul_assoc ε X, ← e]
  simp

variable (hγ : IsCliffordFamily γ) (hs : ∀ a, star (γ a) = -γ a)
include hγ hs

/-- The bilinear form kills total degree at most three. -/
theorem opPairing_eq_zero {i j : ℕ} (hij : i + j ≤ 3) {x y : W →L[ℝ] W}
    (hx : x ∈ filtration γ i) (hy : y ∈ filtration γ j) : opPairing ε x y = 0 := by
  rw [opPairing_apply]
  exact (isSupertrace_opSupertrace hε).eq_zero_of_mem hγ
    (filtration_mono γ (by omega : j + i ≤ 3) (mul_mem_filtration hy (star_mem_filtration hs hx)))

/-- **The bilinear form on the symbols** is four times the density. -/
theorem opPairing_symbols {F : Fin 4 → Fin 4 → W →L[ℝ] W} (hF : ∀ a b, F a b ∈ coefficients γ)
    (hFs : ∀ a b, star (F a b) = -F a b) (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    {E X : W →L[ℝ] W} (hE : E = twoForm γ F)
    (hX : X = (2⁻¹ : ℝ) • (E * E)
      - (2 / 3 : ℝ) • ∑ i, quadSymbol (spinCurvature γ R) i i) :
    opPairing ε 1 X + opPairing ε X 1 + opPairing ε E E
      = 4 * (2⁻¹ * opSupertrace ε (volume γ * wedge F F)
        + 48⁻¹ * curvatureWedge R * opSupertrace ε (volume γ)) := by
  have h := pairing_symbols hγ (isSupertrace_opSupertrace hε) hs hF hFs R hE hX
  have hEs : star E = E := hE ▸ star_twoForm hγ hs hF hFs
  simp only [opPairing_apply, star_one, mul_one, one_mul, hEs, smul_eq_mul] at h ⊢
  linarith

end CliffordFour
