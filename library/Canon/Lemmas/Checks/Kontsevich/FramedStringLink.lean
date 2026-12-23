/-
The preliminary framed Kontsevich integral of a string link is multiplicative and group-like.
-/
import Canon.Lemmas.FurtherTheory.StringLinkIntegral.GroupLike
import Canon.Lemmas.FurtherTheory.StringLinkIntegral.ProductTerm
import Canon.Lemmas.FurtherTheory.StringLinkIntegral.StrandAction
import Canon.Lemmas.Kontsevich.FramedSplitting

/-!
# The preliminary framed integral of a string link

Before the correction at the maxima the framed Kontsevich integral of a product of string links is
the product of the integrals, where the framing numbers add up, and the integral is group-like.

## Main results

* `Checks.Kontsevich.framedTerm_of_isProduct`: the integral of a product.
* `Checks.Kontsevich.splitTensor_framedTerm`: the integral is group-like.
-/

open scoped TensorProduct

noncomputable section

namespace Checks.Kontsevich

open Finset Jacobi Jacobi.Strands _root_.Kontsevich _root_.Kontsevich.stringLinkIntegral
open FurtherTheory.StringLinkIntegral

variable {m : ℕ} {p : Fin m → ℝ} {T T₁ T₂ : TangleB m 0}

/-- **The framed integral of a product.** The preliminary framed integral of a product of framed
string links in Morse position is the product of their integrals; the framing numbers add up. -/
theorem framedTerm_of_isProduct (h₁ : T₁.IsStringLink p) (h₂ : T₂.IsStringLink p)
    (hT : T.IsStringLink p) (hM₁ : T₁.IsMorse) (hM₂ : T₂.IsMorse) (h : TangleB.IsProduct T₁ T₂ T)
    (w₁ w₂ : Fin m → ℤ) (d : ℕ) :
    framedTerm T (w₁ + w₂) d =
      ∑ q ∈ antidiagonal d, framedTerm T₁ w₁ q.1 * framedTerm T₂ w₂ q.2 := by
  have h3 : PowerSeries.mk (unframedTerm T) =
      PowerSeries.mk (unframedTerm T₁) * PowerSeries.mk (unframedTerm T₂) := by
    ext d
    simp only [PowerSeries.coeff_mul, PowerSeries.coeff_mk]
    exact unframedTerm_of_isProduct h₁ h₂ hT hM₁ hM₂ h d
  have h4 := mk_foldr_joinAt_mul (List.finRange m)
    (fun i => framedIntegral.expTheta ((w₁ i : ℂ) / 2))
    (fun i => framedIntegral.expTheta ((w₂ i : ℂ) / 2)) h3
  simp only [← framedIntegral.expTheta_add, ← add_div, ← Int.cast_add] at h4
  have h5 := congrArg (PowerSeries.coeff d) h4
  simp only [PowerSeries.coeff_mul, PowerSeries.coeff_mk] at h5
  exact h5

/-- **The framed integral is group-like.** Splitting a term of the preliminary framed integral of a
string link in Morse position gives the pairs of terms whose degrees add up to its degree. -/
theorem splitTensor_framedTerm (hT : T.IsStringLink p) (hM : T.IsMorse) (w : Fin m → ℤ) (d : ℕ) :
    splitTensor ℂ (Fin m) (framedTerm T w d) =
      ∑ q ∈ antidiagonal d, framedTerm T w q.1 ⊗ₜ framedTerm T w q.2 := by
  unfold framedTerm
  induction List.finRange m generalizing d with
  | nil => exact splitMap_unframedTerm hT hM _ d
  | cons i l ih => exact splitTensor_joinAt i (isComulSquare_expTheta (w i)) ih d

end Checks.Kontsevich

end
