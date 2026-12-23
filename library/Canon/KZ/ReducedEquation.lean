import Canon.RingTheory.GradedCompletionExp
import Canon.Lemmas.RingTheory.GradedCompletion
import Mathlib.LinearAlgebra.FreeAlgebra
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# The reduced Knizhnik–Zamolodchikov equation and its two normalised solutions

The reduced Knizhnik–Zamolodchikov equation is the differential equation
`dG/dz = (A / z + B / (z - 1)) G` for a function `G` of a complex variable with values in the
algebra `ℂ⟪A, B⟫` of formal power series in two noncommuting variables. It has a singular point
at `0` and one at `1`. Among its solutions on the domain `|z| < 1`, `|z - 1| < 1` two are singled
out by their behaviour at the singular points: the one of the form `f(z) z ^ A` and the one of
the form `g(1 - z) (1 - z) ^ B`, with `f` and `g` analytic near `0` and `f(0) = g(0) = 1`.

The series are elements of the graded completion of the free algebra on two generators; a
function with values in it is differentiated, or called analytic, when each of its coefficients
is.

## Main definitions

* `KZ.IsSolution`: a solution of the reduced equation on the domain.
* `KZ.IsSolutionAtZero`, `KZ.IsSolutionAtOne`: the solutions normalised at `0` and at `1`.
-/

namespace KZ

/-- The variable `A`, for the index `0`, or `B`, for the index `1`, as an element of the algebra
`ℂ⟪A, B⟫` of formal power series in two noncommuting variables: the series whose only term is
this variable, in degree `1`. -/
noncomputable def gen (i : Fin 2) : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2)) :=
  GradedCompletion.ofHomogeneous (FreeAlgebra.gradedPart ℂ (Fin 2)) 1
    ⟨FreeAlgebra.ι ℂ i, by
      rw [FreeAlgebra.gradedPart, pow_one]
      exact Submodule.subset_span ⟨i, rfl⟩⟩

/-- The coefficient of the word `w` in a formal power series in two noncommuting variables:
the coefficient of `w` in the term whose degree is the length of `w`. -/
noncomputable def wordCoeff (w : FreeMonoid (Fin 2))
    (x : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))) : ℂ :=
  (FreeAlgebra.basisFreeMonoid ℂ (Fin 2)).repr
    (GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) w.length x) w

/-- The domain `{z | |z| < 1, |z - 1| < 1}` of the complex plane, between the singular points
`0` and `1` of the reduced Knizhnik–Zamolodchikov equation. -/
def lens : Set ℂ :=
  {z | ‖z‖ < 1 ∧ ‖z - 1‖ < 1}

/-- The function `G` with values in `ℂ⟪A, B⟫` is a solution of the reduced
Knizhnik–Zamolodchikov equation `dG/dz = (A / z + B / (z - 1)) G` on the domain `lens`: at each
point `z` of the domain every coefficient of `G` has a complex derivative, and this is the
coefficient of the same word in `(A / z + B / (z - 1)) G(z)`. -/
def IsSolution (G : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))) : Prop :=
  ∀ z ∈ lens, ∀ w : FreeMonoid (Fin 2),
    HasDerivAt (fun t => wordCoeff w (G t))
      (wordCoeff w ((z⁻¹ • gen 0 + (z - 1)⁻¹ • gen 1) * G z)) z

/-- The function `f` with values in `ℂ⟪A, B⟫` is analytic in a neighbourhood of `0`: there is
a disc around `0` on which every coefficient of `f` is an analytic function. -/
def IsAnalyticNearZero (f : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))) : Prop :=
  ∃ r > 0, ∀ w : FreeMonoid (Fin 2), AnalyticOnNhd ℂ (fun z => wordCoeff w (f z)) (Metric.ball 0 r)

/-- `G` is a solution of the reduced Knizhnik–Zamolodchikov equation
`dG/dz = (A / z + B / (z - 1)) G` on the domain `|z| < 1`, `|z - 1| < 1` with the asymptotic
behaviour `G(z) ∼ z ^ A` as `z → 0`: it is `G(z) = f(z) * z ^ A` on the domain, for a function
`f` analytic in a neighbourhood of `0` with `f(0) = 1`, where `z ^ A = exp (log z • A)` is a
formal power series.

See more: cdm-vassiliev-book p.281
Convention: `A` and `B` are the two free variables, so the equation has no factor `1 / (2 π i)` (the source puts `A = u₁₂ / (2 π i)`, `B = u₂₃ / (2 π i)`); `log` is the principal branch; a function with values in `ℂ⟪A, B⟫` is differentiated, or analytic, coefficient by coefficient. -/
def IsSolutionAtZero (G : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))) : Prop :=
  IsSolution G ∧ ∃ f : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2)),
    IsAnalyticNearZero f ∧ f 0 = 1 ∧
      ∀ z ∈ lens, G z = f z * GradedCompletion.exp (Complex.log z • gen 0)

/-- `G` is a solution of the reduced Knizhnik–Zamolodchikov equation
`dG/dz = (A / z + B / (z - 1)) G` on the domain `|z| < 1`, `|z - 1| < 1` with the asymptotic
behaviour `G(z) ∼ (1 - z) ^ B` as `z → 1`: it is `G(z) = g(1 - z) * (1 - z) ^ B` on the domain,
for a function `g` analytic in a neighbourhood of `0` with `g(0) = 1`, where
`(1 - z) ^ B = exp (log (1 - z) • B)` is a formal power series.

See more: cdm-vassiliev-book p.281
Convention: `A` and `B` are the two free variables, so the equation has no factor `1 / (2 π i)` (the source puts `A = u₁₂ / (2 π i)`, `B = u₂₃ / (2 π i)`); `log` is the principal branch; a function with values in `ℂ⟪A, B⟫` is differentiated, or analytic, coefficient by coefficient. -/
def IsSolutionAtOne (G : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))) : Prop :=
  IsSolution G ∧ ∃ g : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2)),
    IsAnalyticNearZero g ∧ g 0 = 1 ∧
      ∀ z ∈ lens, G z = g (1 - z) * GradedCompletion.exp (Complex.log (1 - z) • gen 1)

end KZ
