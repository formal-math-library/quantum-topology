import Canon.Geometry.Manifold.GenericMap.Singularity
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Set Filter
open scoped Manifold ContDiff Topology

namespace GenericMap

/-- For smooth `γ₀, γ₁ : ℝ → ℝ`, the shear `ψ(y) = (y₀ − γ₀(y₂), y₁ − γ₁(y₂), y₂)` is a
flag-compatible chart at every point `b`: it is smooth with invertible derivative, `ψ₂ = y₂`
depends on `y₂` alone, `ψ₁ = y₁ − γ₁(y₂)` on `(y₁, y₂)` alone, and its diagonal partials are
`1, 1, 1`.
Catalogue: qt-def-fold-singularity-thom-boardman-1-0-swept-through-a-path. -/
theorem isFlagChartAt_sub_comp_two {γ₀ γ₁ : ℝ → ℝ} (h₀ : ContDiff ℝ ∞ γ₀)
    (h₁ : ContDiff ℝ ∞ γ₁) (b : Fin 3 → ℝ) :
    IsFlagChartAt (fun y => ![y 0 - γ₀ (y 2), y 1 - γ₁ (y 2), y 2]) b := by
  let p : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ := fun i =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i
  set c₀ := deriv γ₀ (b 2)
  set c₁ := deriv γ₁ (b 2)
  let D : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi ![p 0 - c₀ • p 2, p 1 - c₁ • p 2, p 2]
  let D' : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi ![p 0 + c₀ • p 2, p 1 + c₁ • p 2, p 2]
  have hD : ∀ v, D v = ![v 0 - c₀ * v 2, v 1 - c₁ * v 2, v 2] := fun v => by
    ext i; fin_cases i <;> simp [D, p]
  have hD' : ∀ v, D' v = ![v 0 + c₀ * v 2, v 1 + c₁ * v 2, v 2] := fun v => by
    ext i; fin_cases i <;> simp [D', p]
  have d₀ : HasDerivAt γ₀ c₀ (b 2) := (h₀.differentiable (by simp) _).hasDerivAt
  have d₁ : HasDerivAt γ₁ c₁ (b 2) := (h₁.differentiable (by simp) _).hasDerivAt
  have hψ : HasFDerivAt (fun y : Fin 3 → ℝ => ![y 0 - γ₀ (y 2), y 1 - γ₁ (y 2), y 2]) D b := by
    refine hasFDerivAt_pi'.2 fun i => ?_
    fin_cases i
    · refine (((hasFDerivAt_apply (𝕜 := ℝ) 0 b).sub (d₀.comp_hasFDerivAt b
        (hasFDerivAt_apply (𝕜 := ℝ) 2 b))).congr_fderiv ?_).congr_of_eventuallyEq
        (Eventually.of_forall fun y => ?_)
      · ext v; simp [D, p]
      · simp
    · refine (((hasFDerivAt_apply (𝕜 := ℝ) 1 b).sub (d₁.comp_hasFDerivAt b
        (hasFDerivAt_apply (𝕜 := ℝ) 2 b))).congr_fderiv ?_).congr_of_eventuallyEq
        (Eventually.of_forall fun y => ?_)
      · ext v; simp [D, p]
      · simp
    · refine ((hasFDerivAt_apply (𝕜 := ℝ) 2 b).congr_fderiv ?_).congr_of_eventuallyEq
        (Eventually.of_forall fun y => ?_)
      · ext v; simp [D, p]
      · simp
  refine ⟨⟨univ, univ_mem, ContDiff.contDiffOn (contDiff_pi.2 fun i => ?_)⟩,
    ⟨ContinuousLinearEquiv.equivOfInverse D D' (fun v => ?_) (fun v => ?_),
      hψ.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)⟩,
    fun y y' h => by simp [h], fun y y' h₁ h₂ => by simp [h₁, h₂], fun i => ?_⟩
  · fin_cases i
    · convert (contDiff_apply ℝ ℝ (0 : Fin 3)).sub
        (h₀.comp (contDiff_apply ℝ ℝ (2 : Fin 3))) using 1
      ext y; simp
    · convert (contDiff_apply ℝ ℝ (1 : Fin 3)).sub
        (h₁.comp (contDiff_apply ℝ ℝ (2 : Fin 3))) using 1
      ext y; simp
    · convert contDiff_apply ℝ ℝ (2 : Fin 3) using 1
      ext y; simp
  · ext i; fin_cases i <;> simp [hD, hD']
  · ext i; fin_cases i <;> simp [hD, hD']
  · rw [hψ.fderiv, hD]
    fin_cases i <;> simp

namespace SingularityType

/-- Proposition 1.19's cusp normal form with its terms in `x₂`,
`(x₀³ ± x₀x₁ + γ₀(x₂), x₁ + γ₁(x₂), x₂)` for smooth `γ₀, γ₁ : ℝ → ℝ`, is a cusp of index `ε` at
`0`: the flag chart `ψ(y) = (y₀ − γ₀(y₂), y₁ − γ₁(y₂), y₂)` absorbs the terms, so the index is the
printed sign of `x₀x₁`, and the singular value `(γ₀(0), γ₁(0), 0)` need not be the origin.
Catalogue: qt-def-3-dimensional-cusp-and-2d-morse-singularities. -/
theorem cusp_hasIndexAt_add (ε : ℤˣ) (γ₀ γ₁ : ℝ → ℝ) (h₀ : ContDiff ℝ ∞ γ₀)
    (h₁ : ContDiff ℝ ∞ γ₁) :
    cusp.HasIndexAt (fun x => cusp.normalForm ε x + ![γ₀ (x 2), γ₁ (x 2), 0]) 0 ε := by
  refine ⟨id, fun y => ![y 0 - γ₀ (y 2), y 1 - γ₁ (y 2), y 2], rfl, ?_,
    isFlagChartAt_sub_comp_two h₀ h₁ _, ?_, Eventually.of_forall fun x => ?_⟩
  · simpa using
      (Diffeomorph.refl 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) (∞ : WithTop ℕ∞)).isLocalDiffeomorph 0
  · ext j; fin_cases j <;> simp
  · ext j; fin_cases j <;> simp

/-- Proposition 1.22's 2D Morse normal form with its terms in `x₂`,
`(x₀ + γ₀(x₂), ±x₀² ± x₁² + γ₁(x₂), x₂)` for smooth `γ₀, γ₁ : ℝ → ℝ`, is a 2D Morse singularity
of index `ε` at `0`: the flag chart `ψ(y) = (y₀ − γ₀(y₂), y₁ − γ₁(y₂), y₂)` absorbs the terms, so
the index is the pair of printed signs of `x₀²` and `x₁²`, and the singular value
`(γ₀(0), γ₁(0), 0)` need not be the origin.
Catalogue: qt-def-3-dimensional-cusp-and-2d-morse-singularities. -/
theorem morse2D_hasIndexAt_add (ε : ℤˣ × ℤˣ) (γ₀ γ₁ : ℝ → ℝ) (h₀ : ContDiff ℝ ∞ γ₀)
    (h₁ : ContDiff ℝ ∞ γ₁) :
    morse2D.HasIndexAt (fun x => morse2D.normalForm ε x + ![γ₀ (x 2), γ₁ (x 2), 0]) 0 ε := by
  refine ⟨id, fun y => ![y 0 - γ₀ (y 2), y 1 - γ₁ (y 2), y 2], rfl, ?_,
    isFlagChartAt_sub_comp_two h₀ h₁ _, ?_, Eventually.of_forall fun x => ?_⟩
  · simpa using
      (Diffeomorph.refl 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) (∞ : WithTop ℕ∞)).isLocalDiffeomorph 0
  · ext j; fin_cases j <;> simp
  · ext j; fin_cases j <;> simp

end SingularityType

end GenericMap
