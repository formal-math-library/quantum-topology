/-
Nonlinear Cauchy-Riemann equations with parameters on a surface with boundary.
-/
import Canon.Lemmas.BareCurves.Linear.Dbar

/-!
# Cauchy-Riemann equations with parameters

A curve near a given one, in coordinates along it, is a map `z : S → ℂ ^ n` near zero that solves an
equation `dz + J (p, z) dz j + b (p, z) = 0`.

## Main definitions

* `BareCurves.familyTerm`: the left side of this equation.
* `BareCurves.IsCurveFamily`: smooth families of such equations.
* `BareCurves.linearTerm`: the linearised equation.
-/

open Set SkeinCount
open scoped Manifold ContDiff

noncomputable section

namespace BareCurves

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {n : ℕ}

/-- The left side of the equation `dz + J (p, z) dz j + b (p, z) = 0` for maps `z : S → ℂ ^ n`. -/
def familyTerm (j : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (J : S × (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ))
    (b : TangentBundle (𝓡∂ 2) S × (Fin n → ℂ) → (Fin n → ℂ)) (z : S → Fin n → ℂ) (p : S)
    (v : EuclideanSpace ℝ (Fin 2)) : Fin n → ℂ :=
  let d : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) := mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) z p
  d v + J (p, z p) (d (j p v)) + b (⟨p, v⟩, z p)

variable [IsManifold (𝓡∂ 2) ∞ S] {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- The equations `dz + J (p, z) dz j + b (p, z) = 0`, with a parameter `q`, for maps `z` to `ℂ ^ n`
near zero: `j` is an almost complex structure of the surface, and `J` one of `ℂ ^ n` that depends on
the point of the surface.  For `q = 0` the map `z = 0` is a solution; both are standard there. -/
structure IsCurveFamily (ρ : ℝ)
    (j : Q → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (J : Q → S × (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ))
    (b : Q → TangentBundle (𝓡∂ 2) S × (Fin n → ℂ) → (Fin n → ℂ)) : Prop where
  pos : 0 < ρ
  contMDiffOn_surface : ContMDiffOn (𝓘(ℝ, Q).prod (𝓡∂ 2).tangent) (𝓡∂ 2).tangent ∞
    (fun x : Q × TangentBundle (𝓡∂ 2) S => (⟨x.2.1, j x.1 x.2.1 x.2.2⟩ : TangentBundle (𝓡∂ 2) S))
    (Metric.ball 0 ρ ×ˢ univ)
  contMDiffOn_structure : ContMDiffOn (𝓘(ℝ, Q).prod ((𝓡∂ 2).prod 𝓘(ℝ, Fin n → ℂ)))
    𝓘(ℝ, (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) ∞ (fun x : Q × S × (Fin n → ℂ) => J x.1 x.2)
    (Metric.ball 0 ρ ×ˢ univ ×ˢ Metric.ball 0 ρ)
  contMDiffOn_inhomogeneous : ContMDiffOn
    (𝓘(ℝ, Q).prod ((𝓡∂ 2).tangent.prod 𝓘(ℝ, Fin n → ℂ))) 𝓘(ℝ, Fin n → ℂ) ∞
    (fun x : Q × TangentBundle (𝓡∂ 2) S × (Fin n → ℂ) => b x.1 x.2)
    (Metric.ball 0 ρ ×ˢ univ ×ˢ Metric.ball 0 ρ)
  surface_surface : ∀ q ∈ Metric.ball 0 ρ, ∀ p v, j q p (j q p v) = -v
  structure_structure : ∀ q ∈ Metric.ball 0 ρ, ∀ p, ∀ z ∈ Metric.ball 0 ρ, ∀ w,
    J q (p, z) (J q (p, z) w) = -w
  inhomogeneous_surface : ∀ q ∈ Metric.ball 0 ρ, ∀ p, ∀ z ∈ Metric.ball 0 ρ,
    IsLinearMap ℝ (fun v => b q (⟨p, v⟩, z)) ∧
      ∀ v, b q (⟨p, j q p v⟩, z) = -J q (p, z) (b q (⟨p, v⟩, z))
  zero : ∀ p, j 0 p = turn ∧ (∀ w, J 0 (p, 0) w = Complex.I • w) ∧ ∀ v, b 0 (⟨p, v⟩, 0) = 0

/-- The linearised equation at the parameter `0` and the map `0`. -/
def linearTerm (b : Q → TangentBundle (𝓡∂ 2) S × (Fin n → ℂ) → (Fin n → ℂ)) (q : Q)
    (z : S → Fin n → ℂ) (p : S) (v : EuclideanSpace ℝ (Fin 2)) : Fin n → ℂ :=
  dbar z p v + fderiv ℝ (fun x : Q × (Fin n → ℂ) => b x.1 (⟨p, v⟩, x.2)) 0 (q, z p)

end BareCurves
