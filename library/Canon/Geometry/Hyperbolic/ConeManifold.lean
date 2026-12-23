import Canon.Geometry.Hyperbolic.Gluing
import Canon.Geometry.Hyperbolic.CirclePacking
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.VectorMeasure.WithDensity

noncomputable section

open scoped MatrixGroups NNReal Real
open MeasureTheory

def HyperbolicCone.Rel (θ : ℝ) (p q : ℝ≥0 × AddCircle θ) : Prop := p.1 = 0 ∧ q.1 = 0

def HyperbolicCone (θ : ℝ) : Type := Quot (HyperbolicCone.Rel θ)

namespace HyperbolicCone

def dist (θ : ℝ) : HyperbolicCone θ → HyperbolicCone θ → ℝ :=
  Quot.lift₂ (fun p q : ℝ≥0 × AddCircle θ => Real.arcosh (Real.cosh p.1 * Real.cosh q.1 -
      Real.sinh p.1 * Real.sinh q.1 * Real.cos (min ‖p.2 - q.2‖ π)))
    (fun _ _ _ h => by
      simp only [h.1, h.2, NNReal.coe_zero, Real.cosh_zero, mul_one, Real.sinh_zero, mul_zero,
        zero_mul, sub_zero])
    (fun _ _ _ h => by
      simp only [h.1, h.2, NNReal.coe_zero, Real.cosh_zero, one_mul, Real.sinh_zero, zero_mul,
        sub_zero])

end HyperbolicCone

namespace UpperHalfSpace

def coneAngle {Λ : Type*} [AddCommGroup Λ] (H : Λ →+ ℂ) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ ∃ α, H α = t * Complex.I}

end UpperHalfSpace

namespace ConeSurface

def angleDefect (α : ℝ) : ℝ := 2 * π - α

def curvatureMeasure {S ι : Type*} [MeasurableSpace S] [Fintype ι] (area : Measure S) (K : S → ℝ)
    (seam : ι → Measure S) (k₁ k₂ : ι → S → ℝ) (cone : Finset S) (angle : S → ℝ) :
    SignedMeasure S :=
  area.withDensityᵥ K + ∑ j, (seam j).withDensityᵥ (k₁ j - k₂ j) +
    ∑ v ∈ cone, angleDefect (angle v) • (Measure.dirac v).toSignedMeasure

end ConeSurface

namespace CirclePacking

variable {V F : Type*} [Fintype V] [Fintype F]

variable (V F) in
def triangulationEulerChar : ℝ := Fintype.card V - Fintype.card F / 2

variable [DecidableEq V]

def faceAngleSum (κ : SignType) (t : F → V × V × V) (Θ : F → Fin 3 → ℝ) (R : V → ℝ) (v : V) :
    ℝ :=
  ∑ f, ((if (t f).1 = v then triangleAngle κ (Θ f 2) (Θ f 1) (Θ f 0)
        (R (t f).1) (R (t f).2.1) (R (t f).2.2) else 0) +
    (if (t f).2.1 = v then triangleAngle κ (Θ f 0) (Θ f 2) (Θ f 1)
        (R (t f).2.1) (R (t f).2.2) (R (t f).1) else 0) +
    (if (t f).2.2 = v then triangleAngle κ (Θ f 1) (Θ f 0) (Θ f 2)
        (R (t f).2.2) (R (t f).1) (R (t f).2.1) else 0))

def discreteCurvature (t : F → V × V × V) (Θ : F → Fin 3 → ℝ) (R : V → ℝ) (v : V) : ℝ :=
  ConeSurface.angleDefect (faceAngleSum (SignType.sign (triangulationEulerChar V F)) t Θ R v)

variable (V) in
def curvatureLocus : Set (V → ℝ) := {x | ∑ v, x v = 0}

def normalizedDomain (t : F → V × V × V) (Θ : F → Fin 3 → ℝ) : Set (V → ℝ) :=
  {R | (∀ v, 0 < R v) ∧ (triangulationEulerChar V F = 0 → ∑ v, R v = 1) ∧
    (triangulationEulerChar V F < 0 → π * Fintype.card F - ∑ v, faceAngleSum (-1) t Θ R v =
      2 * π * |triangulationEulerChar V F|)}

end CirclePacking
