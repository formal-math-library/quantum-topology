import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Canon.Geometry.Hyperbolic.IdealTetrahedron

noncomputable section

open scoped MatrixGroups ENNReal RealInnerProductSpace

namespace Matrix.SpecialLinearGroup

def screwMotion (μ : ℂˣ) : SL(2, ℂ) :=
  ⟨!![(μ : ℂ), 0; 0, ((μ⁻¹ : ℂˣ) : ℂ)], by
    simp only [Matrix.det_fin_two_of, mul_zero, sub_zero, Units.mul_inv]⟩

def IsHyperbolic (g : SL(2, ℂ)) : Prop :=
  ∃ (h : SL(2, ℂ)) (μ : ℂˣ), ‖(μ : ℂ)‖ ≠ 1 ∧ g = h * screwMotion μ * h⁻¹

def IsLoxodromic (g : SL(2, ℂ)) : Prop :=
  ∃ (h : SL(2, ℂ)) (μ : ℂˣ), ‖(μ : ℂ)‖ ≠ 1 ∧ (μ : ℂ).im ≠ 0 ∧ g = h * screwMotion μ * h⁻¹

end Matrix.SpecialLinearGroup

namespace UpperHalfSpace

def unitHemisphere : Set UpperHalfSpace :=
  {p | ‖(p : EuclideanSpace ℝ (Fin 3))‖ = 1}

def verticalProjection (p : UpperHalfSpace) : EuclideanSpace ℝ (Fin 2) :=
  !₂[p.1 0, p.1 1]

def kleinModel : Set (EuclideanSpace ℝ (Fin 2)) :=
  verticalProjection '' unitHemisphere

def kleinDist (p q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.arcosh ((1 - ⟪p, q⟫) / √((1 - ‖p‖ ^ 2) * (1 - ‖q‖ ^ 2)))

end UpperHalfSpace

def IsPseudoIsometry {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (g : X → Y) :
    Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ x₁ x₂ : X,
    c₁⁻¹ * dist x₁ x₂ - c₂ ≤ dist (g x₁) (g x₂) ∧ dist (g x₁) (g x₂) ≤ c₁ * dist x₁ x₂

section Eccentricity

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F]

open scoped Classical in
def ContinuousLinearMap.eccentricity (L : E →L[ℝ] F) : ℝ≥0∞ :=
  if Subsingleton E then 1
  else (⨆ u ∈ Metric.sphere (0 : E) 1, ‖L u‖ₑ) / ⨅ u ∈ Metric.sphere (0 : E) 1, ‖L u‖ₑ

def eccentricityAt (f : E → F) (x : E) : ℝ≥0∞ :=
  (fderiv ℝ f x).eccentricity

end Eccentricity
