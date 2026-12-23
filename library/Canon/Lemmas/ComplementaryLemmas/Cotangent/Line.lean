/-
The cotangent bundle of the line.
-/
import Canon.Lemmas.ComplementaryLemmas.Cotangent.Flat

/-!
# The cotangent bundle of the line

A covector of the line is `u dx` at a point `x`. The graph of `n/x dx = d log xⁿ` over the half-line
`x > 0` is the standard Lagrangian of the half-line and the defining function `xⁿ`.
-/

open Manifold
open MicrolocalSheaf (ofPair toPair)
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.CotangentLine

/-- The covector `u dx` at the point `x`. -/
def covector (x u : ℝ) : CotangentBundle 𝓘(ℝ, ℝ) ℝ := ⟨x, u • ContinuousLinearMap.id ℝ ℝ⟩

/-- The coefficient `u` of a covector `u dx`. -/
def coeff (p : CotangentBundle 𝓘(ℝ, ℝ) ℝ) : ℝ := (toPair p).2 1

@[simp] theorem proj_covector (x u : ℝ) : (covector x u).proj = x := rfl

@[simp] theorem coeff_covector (x u : ℝ) : coeff (covector x u) = u := mul_one u

/-- Covectors with the same base point and coefficient are equal. -/
theorem ext_coeff {p q : CotangentBundle 𝓘(ℝ, ℝ) ℝ} (h1 : p.proj = q.proj)
    (h2 : coeff p = coeff q) : p = q :=
  congrArg ofPair (Prod.ext h1 (ContinuousLinearMap.ext_ring h2) : toPair p = toPair q)

/-- The vector of a covector `u dx` is `u`. -/
theorem toDual_symm_eq (ξ : ℝ →L[ℝ] ℝ) : (InnerProductSpace.toDual ℝ ℝ).symm ξ = ξ 1 := by
  have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (y := ξ) (x := (1 : ℝ))
  simpa using h

theorem norm_eq_abs_coeff (p : CotangentBundle 𝓘(ℝ, ℝ) ℝ) : ‖(toPair p).2‖ = |coeff p| := by
  rw [← LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ ℝ).symm, toDual_symm_eq]
  rfl

/-- The length of `u dx` is `|u|`. -/
theorem covectorNorm_eq_abs_coeff (p : CotangentBundle 𝓘(ℝ, ℝ) ℝ) :
    CotangentSpace.covectorNorm (flatMetric p.proj) p.2 = |coeff p| :=
  (covectorNorm_flatMetric p.proj (toPair p).2).trans (norm_eq_abs_coeff p)

/-- The geodesic flow moves the base point of `u dx` with the speed `u / |u|`. -/
@[simp] theorem proj_flatGeodesicFlow (t : ℝ) (p : CotangentBundle 𝓘(ℝ, ℝ) ℝ) :
    (flatGeodesicFlow t p).proj = p.proj + t * (|coeff p|⁻¹ * coeff p) := by
  change p.proj + t * (‖(toPair p).2‖⁻¹ * (InnerProductSpace.toDual ℝ ℝ).symm (toPair p).2) = _
  rw [norm_eq_abs_coeff, toDual_symm_eq]
  rfl

@[simp] theorem coeff_flatGeodesicFlow (t : ℝ) (p : CotangentBundle 𝓘(ℝ, ℝ) ℝ) :
    coeff (flatGeodesicFlow t p) = coeff p := rfl

/-- The graph of `n/x dx` over the half-line `x > 0`. -/
def halfLineGraph (n : ℝ) : Set (CotangentBundle 𝓘(ℝ, ℝ) ℝ) :=
  {p | 0 < p.proj ∧ coeff p = n / p.proj}

end ComplementaryLemmas.CotangentLine
