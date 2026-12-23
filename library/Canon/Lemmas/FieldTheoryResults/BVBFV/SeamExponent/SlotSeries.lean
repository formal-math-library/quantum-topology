/-
Functions of fields on a seam in which one field meets a form alone.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.SlotTerm
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeamPairing.Linear

/-!
# Fields on a seam that meet a form alone

In a sum over graphs on fields `𝔹` on a seam, one of them may only be integrated against a form, the
representative of a residual field.  Here are the functions of fields that come from these graphs.

## Main definitions

* `BVBFV.slotFunction`: a function of fields in which one field meets a form alone.
* `BVBFV.slotSeries`: their sum over the places of that field, with series as values.

## Main results

* `BVBFV.fieldCoeff_slotSeries`: the coefficients of the series.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV
open QuantisationTheory.BVBFV (signParity laterParity coeff_constantCoefficient_mul_stateRing)

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {M₁ M₂ M : PolarisedManifold n} {G : BoundaryGluing M₂ M₁ M} {k p : ℕ} {ι : Type}

/-- The integral of the field at `r` with the form `χ`, with the sign of its place. -/
def slotNumber (r : Fin (k + 1)) (χ : (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin p]→L[ℝ] ℝ)
    (q : Fin (k + 1) → Fin (n + 1)) (β : ∀ s, sideForms n M₂.N M₂.aPartᶜ (q s)) : ℂ :=
  signParity ((1 - (p : ℤ)) * n + n + (1 - (p : ℤ)) * laterParity r q) * Complex.I *
    ((Manifold.integral (𝓡 n) G.seamOrientation (Manifold.wedgeForms
      (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₁ (β r).1) χ) : ℝ) : ℂ)

/-- The functions of `k + 1` fields `𝔹` on the seam in which the field at `r` meets the form `χ`
alone. -/
def slotFunction (r : Fin (k + 1)) (χ : (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin p]→L[ℝ] ℝ)
    (v : ∀ q : Fin k → Fin (n + 1), FieldFunction M₂ false q) (q : Fin (k + 1) → Fin (n + 1)) :
    FieldFunction M₂ false q := fun β =>
  slotNumber r χ q β * v (fun j => q (r.succAbove j)) fun j => β (r.succAbove j)

variable [DecidableEq ι]

/-- The functions of fields `𝔹` on the seam in which one field of the component `i₀` meets the form
`χ` alone. -/
def slotSeries (i₀ : ι) (χ : (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin p]→L[ℝ] ℝ)
    (v : FieldSeries M₂ ι false) : FieldSeries M₂ ι false
  | 0, _, _, _ => 0
  | k + 1, i, q, β => ∑ r, if i r = i₀ then constantCoefficient (slotNumber r χ q β) (-1) *
      v k (fun j => i (r.succAbove j)) (fun j => q (r.succAbove j)) fun j =>
        β (r.succAbove j) else 0

/-- **The coefficients of the series.** -/
theorem fieldCoeff_slotSeries (i₀ : ι) (χ : (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin p]→L[ℝ] ℝ)
    (v : FieldSeries M₂ ι false) (i : Fin (k + 1) → ι) (K : ℕ) (e : ℤ)
    (q : Fin (k + 1) → Fin (n + 1)) (β : ∀ s, sideForms n M₂.N M₂.aPartᶜ (q s)) :
    fieldCoeff (slotSeries i₀ χ v) i K e q β = ∑ r, if i r = i₀ then
      slotFunction r χ (fieldCoeff v (fun j => i (r.succAbove j)) K (e + 1)) q β else 0 := by
  rw [fieldCoeff, slotSeries, map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs
  · rw [coeff_constantCoefficient_mul_stateRing, sub_neg_eq_add]
    rfl
  · rfl

end BVBFV
